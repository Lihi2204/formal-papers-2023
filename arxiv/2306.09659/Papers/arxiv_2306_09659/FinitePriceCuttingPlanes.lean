module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xinyi Guan and Velibor V. Mišić, "Randomized Robust Price Optimization", arXiv:2306.09659 (v2),
https://arxiv.org/abs/2306.09659v2. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.Minimax.SionMinimax
public import Papers.arxiv_2306_09659.Defs

import PaperLib.Probability.Control.MeanFieldGame.Entropic

/-!
# Finite-Price Cutting Planes, Linearization, and Linear-Demand MILP for RRPO

This module formalizes the general cutting-plane framework, binary and simplex-bivariate
linearizations, and linear-demand mixed-integer linear programming (MILP) separation problem for
randomized robust price optimization (RRPO) over finite price sets and convex uncertainty sets:

1. **Finite price sets, Sion minimax reformulation, and cutting planes**:
   `cartesianPriceSet`, the minimax equality equating finite-price RRPO-D over a convex
   uncertainty set with $\inf_{u \in U} \max_{p \in P} R(p, u)$ when each revenue slice is
   convex (or simplex mixtures are quasiconvex), epigraph characterization, delayed constraint
   generation optimality and strict enlargement certificates, and a sharpness witness
   demonstrating why Section 5.1 assumes convexity rather than mere slicewise quasiconvexity
   (unlike Theorem 2).
2. **McCormick and bivariate linearization**: exact characterizations of
   `LinearSelectionFeasible` (showing nonnegativity `0 ≤ y` already forces
   $y_{i,j,t_1,t_2} = x_{i,t_1} x_{j,t_2}$) and `SimplexLinearizationFeasible` (proving
   $w_{s,j,t} = \mu_s x_{j,t}$ and implying the four McCormick envelope inequalities).
3. **Linear-demand nominal separation MILP**: exact MILP reformulation for linear demand
   (`linearNominal_eq_milp`) matching `prob:linear_MILP`, together with a concrete two-product
   non-degenerate witness (`linearNominal_eq_milp_witness`).

## Main declarations

- `cartesianPriceSet`, `cartesianPriceSet_def`, `mem_cartesianPriceSet_iff`,
  `cartesianPriceSet_nonempty_iff`, `pos_of_mem_cartesianPriceSet`,
  `sSup_sum_mul_simplex_eq_sup'`, `sInf_sum_mul_simplex_eq_inf'`,
  `rrpoDiscreteValue_eq_inf_sup_of_quasiconvexOn`,
  `rrpoDiscreteValue_eq_inf_sup_of_convexOn`,
  `rrpoDiscreteValue_eq_inf_sup_of_convexOn_isCompact`, `IsEpigraphFeasible`,
  `epigraph_inf_eq_inf_sup`, `cuttingPlane_optimal_iff_separation_le`,
  `cuttingPlane_cut_not_mem`, `quasiconvex_sum_minimax_counterexample`,
  `not_minimax_of_slicewise_quasiconvex`.
- `priceIndicator`, `pairIndicator`, `simplexLinVar`,
  `LinearSelectionFeasible`, `linearSelectionFeasible_of_mem`,
  `LinearSelectionRelaxedFeasible`, `linearSelectionRelaxedFeasible_def`,
  `linearSelectionRelaxedFeasible_iff`,
  `linearSelectionRelaxedFeasible_of_linearSelectionFeasible`,
  `linearSelectionRelaxedFeasible_witness`,
  `existsUnique_mem_of_linearSelection_nonneg`,
  `existsUnique_mem_of_linearSelectionFeasible`, `SimplexLinearizationFeasible`,
  `simplexLinearizationFeasible_of_mem`, `w_eq_mul_of_simplexLinearizationFeasible`,
  `mccormick_of_simplexLinearizationFeasible`,
  `mccormick_simplexLinearization_witness`.
- `linearMILPObj`, `linearMILPObj_def`, `linearMILPObj_of_mem`,
  `linearMILPObj_eq_linearRevenue_of_feasible`, `linearNominal_eq_milp`,
  `linearNominal_eq_milp_witness`.

## Source correspondence

Formalizes Section 5 (`sec:finitePcal_convexUcal`), Section 5.1
(`subsec:finitePcal_convexUcal_algorithm`, `prob:finiteP_convexU_epigraph`,
`assumption:Pcal_Cartesian_product`), and Section 5.2 (`subsec:finitePcal_convexUcal_linear`,
`prob:linear_MILP`) of `arXiv:2306.09659v2`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_09659

/-! ### Private helpers -/

section PrivateHelpers

private noncomputable def extendWeight {E : Type*} (P : Finset E)
    (π : {p : E // p ∈ P} → ℝ) (p : E) : ℝ := by
  classical
  exact if hp : p ∈ P then π ⟨p, hp⟩ else 0

private lemma isSimplex_extendWeight {E : Type*} {P : Finset E}
    {π : {p : E // p ∈ P} → ℝ}
    (hπ : π ∈ PaperLib.ProbabilityTheory.discreteSimplex {p : E // p ∈ P}) :
    P.IsSimplexWeightOn (extendWeight P π) := by
  classical
  rw [PaperLib.ProbabilityTheory.mem_discreteSimplex_iff] at hπ
  refine ⟨fun p hp ↦ by simp [extendWeight, hp, hπ.1 ⟨p, hp⟩], ?_⟩
  rw [← Finset.sum_attach P (extendWeight P π), ← Finset.univ_eq_attach]
  exact (Finset.sum_congr rfl fun x _ ↦ by simp [extendWeight, x.2]).trans hπ.2

private lemma sum_extendWeight {E : Type*} (P : Finset E) (f : E → ℝ)
    (π : {p : E // p ∈ P} → ℝ) :
    ∑ p ∈ P, f p * extendWeight P π p = ∑ x : {p : E // p ∈ P}, f x.1 * π x := by
  classical
  rw [← Finset.sum_attach P (fun p ↦ f p * extendWeight P π p), ← Finset.univ_eq_attach]
  exact Finset.sum_congr rfl fun x _ ↦ by simp [extendWeight, x.2]

private lemma restrict_mem_simplex {E : Type*} {P : Finset E} {π : E → ℝ}
    (hπ : P.IsSimplexWeightOn π) :
    (fun x : {p : E // p ∈ P} ↦ π x.1) ∈
      PaperLib.ProbabilityTheory.discreteSimplex {p : E // p ∈ P} := by
  rw [PaperLib.ProbabilityTheory.mem_discreteSimplex_iff]
  refine ⟨fun x ↦ hπ.1 x.1 x.2, ?_⟩
  rw [Finset.univ_eq_attach]
  exact (Finset.sum_attach P π).trans hπ.2

private lemma sum_restrictSimplex {E : Type*} (P : Finset E) (f : E → ℝ) (π : E → ℝ) :
    ∑ x : {p : E // p ∈ P}, f x.1 * π x.1 = ∑ p ∈ P, f p * π p := by
  rw [Finset.univ_eq_attach]; exact Finset.sum_attach P (fun p ↦ f p * π p)

private lemma sum_mul_eq_of_eq_ite {α : Type*} (s : Finset α) {a : α} (ha : a ∈ s) (c : ℝ)
    (f : α → ℝ) {w : α → ℝ}
    (hw : ∀ t ∈ s, w t = @ite ℝ (t = a) (Classical.propDecidable _) c 0) :
    ∑ t ∈ s, f t * w t = c * f a := by
  classical
  have hsingle : ∑ t ∈ s, f t * w t = f a * w a :=
    Finset.sum_eq_single a (fun t ht hne ↦ by
      have hw0 : w t = 0 := by simp [hw t ht, hne]
      rw [hw0, mul_zero]) (fun habs ↦ False.elim (habs ha))
  have hwa : w a = c := by simp [hw a ha]
  rw [hsingle, hwa, mul_comm]

private lemma convexOn_finset_sum_smul {ι Θ : Type*} [AddCommMonoid Θ] [Module ℝ Θ]
    (s : Finset ι) {U : Set Θ} (hU : Convex ℝ U)
    {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) {f : ι → Θ → ℝ}
    (hf : ∀ i ∈ s, ConvexOn ℝ U (f i)) :
    ConvexOn ℝ U (fun u ↦ ∑ i ∈ s, w i * f i u) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using convexOn_const (0 : ℝ) hU
  | insert a t ha ih =>
    have hhead : ConvexOn ℝ U (fun u ↦ w a * f a u) :=
      (hf a (Finset.mem_insert_self a t)).smul (hw a (Finset.mem_insert_self a t))
    have htail : ConvexOn ℝ U (fun u ↦ ∑ i ∈ t, w i * f i u) :=
      ih (fun i hi ↦ hw i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    exact (hhead.add htail).congr fun u _ ↦ by simp [Finset.sum_insert ha]

private lemma quasiconvexOn_congr {Θ : Type*} [AddCommMonoid Θ] [SMul ℝ Θ]
    {U : Set Θ} {f g : Θ → ℝ} (hf : QuasiconvexOn ℝ U f) (hfg : ∀ u ∈ U, g u = f u) :
    QuasiconvexOn ℝ U g := by
  intro r
  have hset : {u ∈ U | g u ≤ r} = {u ∈ U | f u ≤ r} := by
    ext u
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun ⟨hu, hgu⟩ ↦ ⟨hu, (hfg u hu) ▸ hgu⟩, fun ⟨hu, hfu⟩ ↦ ⟨hu, (hfg u hu).symm ▸ hfu⟩⟩
  rw [hset]
  exact hf r

end PrivateHelpers

/-! ### Section 5.1: Cartesian price sets, Sion minimax reformulation, and cutting planes -/

section FinitePriceConvexU

/-- Cartesian product $\mathcal{P} = \prod_{i=1}^I \mathcal{P}_i$ of finite per-product price
sets $\mathcal{P}_i \subseteq \mathbb{R}$, formalized via `Fintype.piFinset`. -/
def cartesianPriceSet {I : ℕ} (P : Fin I → Finset ℝ) : Finset (Fin I → ℝ) :=
  Fintype.piFinset P

/-- Definitional expansion of `cartesianPriceSet`. -/
lemma cartesianPriceSet_def {I : ℕ} (P : Fin I → Finset ℝ) :
    cartesianPriceSet P = Fintype.piFinset P := rfl

/-- Membership characterization for `cartesianPriceSet`. -/
@[simp, grind =]
lemma mem_cartesianPriceSet_iff {I : ℕ} {P : Fin I → Finset ℝ} {p : Fin I → ℝ} :
    p ∈ cartesianPriceSet P ↔ ∀ i, p i ∈ P i :=
  Fintype.mem_piFinset

/-- `cartesianPriceSet P` is nonempty if and only if each product price set `P i` is nonempty. -/
@[simp]
lemma cartesianPriceSet_nonempty_iff {I : ℕ} {P : Fin I → Finset ℝ} :
    (cartesianPriceSet P).Nonempty ↔ ∀ i, (P i).Nonempty :=
  Fintype.piFinset_nonempty

/-- Positivity of every component price `p i` for `p ∈ cartesianPriceSet P` when each per-product
price set `P i` consists of strictly positive prices. -/
theorem pos_of_mem_cartesianPriceSet {I : ℕ} {P : Fin I → Finset ℝ}
    (hPpos : ∀ i, ∀ t ∈ P i, 0 < t) {p : Fin I → ℝ} (hp : p ∈ cartesianPriceSet P) :
    ∀ i, 0 < p i :=
  fun i ↦ hPpos i (p i) (mem_cartesianPriceSet_iff.mp hp i)

/-- On a nonempty finite set `P`, maximizing $\sum_{p \in P} f(p)\pi_p$ over all simplex weights
$\pi \in \Delta_P$ recovers `P.sup' hP f`. -/
theorem sSup_sum_mul_simplex_eq_sup' {E : Type*} {P : Finset E} (hP : P.Nonempty) (f : E → ℝ) :
    sSup ((fun π : E → ℝ ↦ ∑ p ∈ P, f p * π p) '' {π | P.IsSimplexWeightOn π}) =
      P.sup' hP f := by
  classical
  obtain ⟨p₀, hp₀, hmax⟩ := P.exists_mem_eq_sup' hP f
  let π₀ : E → ℝ := fun q ↦ if q = p₀ then 1 else 0
  have hπ₀ : P.IsSimplexWeightOn π₀ :=
    ⟨fun q _ ↦ by dsimp [π₀]; split_ifs <;> norm_num, by simp [π₀, hp₀]⟩
  have hle : ∀ π, P.IsSimplexWeightOn π → ∑ p ∈ P, f p * π p ≤ P.sup' hP f := fun π hπ ↦
    calc ∑ p ∈ P, f p * π p
        ≤ ∑ p ∈ P, P.sup' hP f * π p := Finset.sum_le_sum fun p hp ↦
            mul_le_mul_of_nonneg_right (Finset.le_sup' f hp) (hπ.1 p hp)
      _ = P.sup' hP f := by rw [← Finset.mul_sum, hπ.2, mul_one]
  refine le_antisymm
    (csSup_le ⟨_, π₀, hπ₀, rfl⟩ fun _ ⟨π, hπ, h⟩ ↦ h ▸ hle π hπ) ?_
  have hval : ∑ p ∈ P, f p * π₀ p = P.sup' hP f := by simp [π₀, hp₀, hmax]
  exact hval ▸ le_csSup ⟨P.sup' hP f, fun _ ⟨π, hπ, h⟩ ↦ h ▸ hle π hπ⟩ ⟨π₀, hπ₀, rfl⟩

/-- On a nonempty finite set `P`, minimizing $\sum_{p \in P} f(p)\pi_p$ over all simplex weights
$\pi \in \Delta_P$ recovers `P.inf' hP f`. -/
theorem sInf_sum_mul_simplex_eq_inf' {E : Type*} {P : Finset E} (hP : P.Nonempty) (f : E → ℝ) :
    sInf ((fun π : E → ℝ ↦ ∑ p ∈ P, f p * π p) '' {π | P.IsSimplexWeightOn π}) =
      P.inf' hP f := by
  classical
  obtain ⟨p₀, hp₀, hmin⟩ := P.exists_mem_eq_inf' hP f
  let π₀ : E → ℝ := fun q ↦ if q = p₀ then 1 else 0
  have hπ₀ : P.IsSimplexWeightOn π₀ :=
    ⟨fun q _ ↦ by dsimp [π₀]; split_ifs <;> norm_num, by simp [π₀, hp₀]⟩
  have hge : ∀ π, P.IsSimplexWeightOn π → P.inf' hP f ≤ ∑ p ∈ P, f p * π p := fun π hπ ↦
    calc P.inf' hP f = ∑ p ∈ P, P.inf' hP f * π p := by rw [← Finset.mul_sum, hπ.2, mul_one]
      _ ≤ ∑ p ∈ P, f p * π p := Finset.sum_le_sum fun p hp ↦
          mul_le_mul_of_nonneg_right (Finset.inf'_le f hp) (hπ.1 p hp)
  refine le_antisymm ?_
    (le_csInf ⟨_, π₀, hπ₀, rfl⟩ fun _ ⟨π, hπ, h⟩ ↦ h ▸ hge π hπ)
  have hval : ∑ p ∈ P, f p * π₀ p = P.inf' hP f := by simp [π₀, hp₀, hmin]
  exact hval ▸ csInf_le ⟨P.inf' hP f, fun _ ⟨π, hπ, h⟩ ↦ h ▸ hge π hπ⟩ ⟨π₀, hπ₀, rfl⟩

/-- **General finite-price, convex-uncertainty Sion minimax reformulation**: when `P` is a nonempty
finite price set, `U` is a nonempty subset of a real topological vector space `Θ`, every slice `R p`
is continuous and bounded below on `U`, and every simplex mixture `u ↦ ∑ p ∈ P, R p u * π p` is
quasiconvex on `U`, the RRPO-D optimal value equals $\inf_{u \in U} \max_{p \in P} R(p, u)$. -/
theorem rrpoDiscreteValue_eq_inf_sup_of_quasiconvexOn {E Θ : Type*}
    [TopologicalSpace Θ] [AddCommGroup Θ] [Module ℝ Θ] [IsTopologicalAddGroup Θ]
    [ContinuousSMul ℝ Θ] {P : Finset E} (hP : P.Nonempty) {U : Set Θ} (hU : U.Nonempty)
    {R : E → Θ → ℝ} (hcont : ∀ p ∈ P, ContinuousOn (R p) U)
    (hbdd : ∀ p ∈ P, BddBelow ((fun u ↦ R p u) '' U))
    (hqconv : ∀ π, P.IsSimplexWeightOn π → QuasiconvexOn ℝ U (fun u ↦ ∑ p ∈ P, R p u * π p)) :
    rrpoDiscreteValue P U R = sInf ((fun u ↦ P.sup' hP (fun p ↦ R p u)) '' U) := by
  let PSub := {p : E // p ∈ P}
  have hPSub_ne : Nonempty PSub := ⟨⟨hP.choose, hP.choose_spec⟩⟩
  let Y : Set (PSub → ℝ) := PaperLib.ProbabilityTheory.discreteSimplex PSub
  let L : Θ → (PSub → ℝ) → ℝ := fun u π ↦ ∑ x : PSub, R x.1 u * π x
  have hbdd_below : ∀ π ∈ Y, BddBelow ((fun u ↦ L u π) '' U) := by
    intro π hπ
    rw [PaperLib.ProbabilityTheory.mem_discreteSimplex_iff] at hπ
    choose b hb using fun x : PSub ↦ hbdd x.1 x.2
    refine ⟨∑ x : PSub, b x * π x, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact Finset.sum_le_sum fun x _ ↦
      mul_le_mul_of_nonneg_right (hb x ⟨u, hu, rfl⟩) (hπ.1 x)
  have hlsc : ∀ π ∈ Y, LowerSemicontinuousOn (fun u ↦ L u π) U := fun π _ ↦
    (continuousOn_finsetSum Finset.univ fun x _ ↦
      (hcont x.1 x.2).mul continuousOn_const).lowerSemicontinuousOn
  have hqconv_L : ∀ π ∈ Y, QuasiconvexOn ℝ U (fun u ↦ L u π) := fun π hπ ↦
    quasiconvexOn_congr (hqconv (extendWeight P π) (isSimplex_extendWeight hπ))
      fun u _ ↦ (sum_extendWeight P (fun p ↦ R p u) π).symm
  have husc : ∀ u ∈ U, UpperSemicontinuousOn (fun π ↦ L u π) Y := fun u _ ↦
    (continuous_finsetSum Finset.univ fun x _ ↦
      continuous_const.mul (continuous_apply x)).continuousOn.upperSemicontinuousOn
  have hqconc : ∀ u ∈ U, QuasiconcaveOn ℝ Y (fun π ↦ L u π) := fun u _ ↦ by
    have hconc : ConcaveOn ℝ Y (fun π ↦ L u π) :=
      ⟨PaperLib.ProbabilityTheory.convex_discreteSimplex, fun π₁ _ π₂ _ a b _ _ _ ↦ by
        simp only [L, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, ← mul_assoc,
          Finset.sum_add_distrib]
        refine le_of_eq (congrArg₂ (· + ·) ?_ ?_) <;>
          · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ by ring⟩
    exact hconc.quasiconcaveOn
  have hminmax := Optimization.maximinValue_eq_minimaxValue_of_quasiconvexOn hU
    PaperLib.ProbabilityTheory.nonempty_discreteSimplex
    PaperLib.ProbabilityTheory.isCompact_discreteSimplex
    hbdd_below hlsc hqconv_L husc hqconc
  have hmaximin : rrpoDiscreteValue P U R = GameTheory.maximinValue U Y L := by
    rw [rrpoDiscreteValue_def, GameTheory.maximinValue_def]
    refine congrArg sSup (Set.ext fun z ↦ ?_)
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨π, hπ, rfl⟩
      refine ⟨fun x : PSub ↦ π x.1, restrict_mem_simplex hπ, congrArg sInf (Set.ext fun r ↦ ?_)⟩
      simp only [Set.mem_image, L]
      exact exists_congr fun u ↦ and_congr_right fun _ ↦ by
        rw [sum_restrictSimplex P (fun p ↦ R p u) π]
    · rintro ⟨π, hπ, rfl⟩
      refine ⟨extendWeight P π, isSimplex_extendWeight hπ, congrArg sInf (Set.ext fun r ↦ ?_)⟩
      simp only [Set.mem_image, L]
      exact exists_congr fun u ↦ and_congr_right fun _ ↦ by
        rw [sum_extendWeight P (fun p ↦ R p u) π]
  have hminimax :
      GameTheory.minimaxValue U Y L = sInf ((fun u ↦ P.sup' hP (fun p ↦ R p u)) '' U) := by
    rw [GameTheory.minimaxValue_def]
    refine congrArg sInf (Set.ext fun z ↦ ?_)
    simp only [Set.mem_image]
    have hinner : ∀ u, sSup ((fun π ↦ L u π) '' Y) = P.sup' hP (fun p ↦ R p u) := fun u ↦ by
      rw [← sSup_sum_mul_simplex_eq_sup' hP (fun p ↦ R p u)]
      refine congrArg sSup (Set.ext fun r ↦ ?_)
      simp only [Set.mem_image, Set.mem_ofPred_eq, L]
      exact ⟨fun ⟨π, hπ, h⟩ ↦ ⟨extendWeight P π, isSimplex_extendWeight hπ,
        (sum_extendWeight P (fun p ↦ R p u) π).symm ▸ h⟩,
        fun ⟨π, hπ, h⟩ ↦ ⟨fun x : PSub ↦ π x.1, restrict_mem_simplex hπ,
          (sum_restrictSimplex P (fun p ↦ R p u) π).symm ▸ h⟩⟩
    exact ⟨fun ⟨u, hu, hz⟩ ↦ ⟨u, hu, (hinner u).symm.trans hz⟩,
      fun ⟨u, hu, hz⟩ ↦ ⟨u, hu, (hinner u).trans hz⟩⟩
  exact hmaximin.trans (hminmax.trans hminimax)

/-- Convex specialization of `rrpoDiscreteValue_eq_inf_sup_of_quasiconvexOn`: when every revenue
slice `R p` is convex, continuous, and bounded below on `U`, the minimax reformulation holds. -/
theorem rrpoDiscreteValue_eq_inf_sup_of_convexOn {E Θ : Type*}
    [TopologicalSpace Θ] [AddCommGroup Θ] [Module ℝ Θ] [IsTopologicalAddGroup Θ]
    [ContinuousSMul ℝ Θ] {P : Finset E} (hP : P.Nonempty) {U : Set Θ} (hU : U.Nonempty)
    {R : E → Θ → ℝ} (hcont : ∀ p ∈ P, ContinuousOn (R p) U)
    (hbdd : ∀ p ∈ P, BddBelow ((fun u ↦ R p u) '' U))
    (hconv : ∀ p ∈ P, ConvexOn ℝ U (R p)) :
    rrpoDiscreteValue P U R = sInf ((fun u ↦ P.sup' hP (fun p ↦ R p u)) '' U) := by
  refine rrpoDiscreteValue_eq_inf_sup_of_quasiconvexOn hP hU hcont hbdd fun π hπ ↦ ?_
  exact ((convexOn_finset_sum_smul P (hconv hP.choose hP.choose_spec).1
    (fun p hp ↦ hπ.1 p hp) hconv).congr
    fun u _ ↦ Finset.sum_congr rfl fun p _ ↦ mul_comm _ _).quasiconvexOn

/-- Compact-uncertainty specialization of `rrpoDiscreteValue_eq_inf_sup_of_convexOn` discharging
lower boundedness automatically. -/
theorem rrpoDiscreteValue_eq_inf_sup_of_convexOn_isCompact {E Θ : Type*}
    [TopologicalSpace Θ] [AddCommGroup Θ] [Module ℝ Θ] [IsTopologicalAddGroup Θ]
    [ContinuousSMul ℝ Θ] {P : Finset E} (hP : P.Nonempty) {U : Set Θ} (hU : U.Nonempty)
    (hUc : IsCompact U) {R : E → Θ → ℝ} (hcont : ∀ p ∈ P, ContinuousOn (R p) U)
    (hconv : ∀ p ∈ P, ConvexOn ℝ U (R p)) :
    rrpoDiscreteValue P U R = sInf ((fun u ↦ P.sup' hP (fun p ↦ R p u)) '' U) :=
  rrpoDiscreteValue_eq_inf_sup_of_convexOn hP hU hcont
    (fun p hp ↦ (hUc.image_of_continuousOn (hcont p hp)).bddBelow) hconv

/-- Feasibility for the epigraph minimax formulation over `P` and `U`:
`u ∈ U` and `∀ p ∈ P, R p u ≤ t`. -/
def IsEpigraphFeasible {E Θ : Type*} (P : Finset E) (U : Set Θ) (R : E → Θ → ℝ)
    (u : Θ) (t : ℝ) : Prop :=
  u ∈ U ∧ ∀ p ∈ P, R p u ≤ t

/-- Definitional expansion of `IsEpigraphFeasible`. -/
lemma isEpigraphFeasible_def {E Θ : Type*} (P : Finset E) (U : Set Θ) (R : E → Θ → ℝ)
    (u : Θ) (t : ℝ) :
    IsEpigraphFeasible P U R u t = (u ∈ U ∧ ∀ p ∈ P, R p u ≤ t) := rfl

@[simp, grind =]
lemma isEpigraphFeasible_iff {E Θ : Type*} {P : Finset E} {U : Set Θ} {R : E → Θ → ℝ}
    {u : Θ} {t : ℝ} :
    IsEpigraphFeasible P U R u t ↔ u ∈ U ∧ ∀ p ∈ P, R p u ≤ t := Iff.rfl

/-- Exact epigraph reformulation of the minimax value $\inf_{u \in U} \max_{p \in P} R(p, u)$. -/
theorem epigraph_inf_eq_inf_sup {E Θ : Type*} {P : Finset E} (hP : P.Nonempty)
    {U : Set Θ} (hU : U.Nonempty) {R : E → Θ → ℝ}
    (hbdd : ∀ p ∈ P, BddBelow ((fun u ↦ R p u) '' U)) :
    sInf {t : ℝ | ∃ u, IsEpigraphFeasible P U R u t} =
      sInf ((fun u ↦ P.sup' hP (fun p ↦ R p u)) '' U) := by
  let p₀ := hP.choose
  have hp₀ : p₀ ∈ P := hP.choose_spec
  obtain ⟨b₀, hb₀⟩ := hbdd p₀ hp₀
  have hbdd_sup : BddBelow ((fun u ↦ P.sup' hP (fun p ↦ R p u)) '' U) :=
    ⟨b₀, by
      rintro _ ⟨u, hu, rfl⟩
      exact (hb₀ ⟨u, hu, rfl⟩).trans (Finset.le_sup' (fun p ↦ R p u) hp₀)⟩
  have hbdd_epi : BddBelow {t : ℝ | ∃ u, IsEpigraphFeasible P U R u t} :=
    ⟨b₀, fun t ⟨u, hu, hle⟩ ↦ (hb₀ ⟨u, hu, rfl⟩).trans (hle p₀ hp₀)⟩
  let u₀ := hU.choose
  have hu₀ : u₀ ∈ U := hU.choose_spec
  have hne_epi : ({t : ℝ | ∃ u, IsEpigraphFeasible P U R u t}).Nonempty :=
    ⟨P.sup' hP (fun p ↦ R p u₀), u₀, hu₀, fun p hp ↦ Finset.le_sup' (fun q ↦ R q u₀) hp⟩
  refine le_antisymm
    (le_csInf (hU.image _) ?_)
    (le_csInf hne_epi fun t ⟨u, hu, hle⟩ ↦
      (csInf_le hbdd_sup ⟨u, hu, rfl⟩).trans (Finset.sup'_le hP _ hle))
  rintro _ ⟨u, hu, rfl⟩
  exact csInf_le hbdd_epi ⟨u, hu, fun p hp ↦ Finset.le_sup' (fun q ↦ R q u) hp⟩

/-- Delayed constraint generation optimality certificate: if `(uStar, tStar)` is optimal for the
restricted epigraph problem on `Phat ⊆ P`, then `tStar` is optimal for the full epigraph problem
over `P` if and only if the separation check `∀ p ∈ P, R p uStar ≤ tStar` holds. -/
theorem cuttingPlane_optimal_iff_separation_le {E Θ : Type*} {Phat P : Finset E}
    (hPhat : Phat.Nonempty) (hsub : Phat ⊆ P) {U : Set Θ} {R : E → Θ → ℝ}
    {uStar : Θ} {tStar : ℝ} (hfeas : IsEpigraphFeasible Phat U R uStar tStar)
    (hopt : ∀ u t, IsEpigraphFeasible Phat U R u t → tStar ≤ t)
    (hbdd : ∀ p ∈ P, BddBelow ((fun u ↦ R p u) '' U)) :
    (∀ p ∈ P, R p uStar ≤ tStar) ↔
      IsEpigraphFeasible P U R uStar tStar ∧
        tStar =
          sInf ((fun u ↦ P.sup' ⟨hPhat.choose, hsub hPhat.choose_spec⟩ (fun p ↦ R p u)) '' U) := by
  have hP : P.Nonempty := ⟨hPhat.choose, hsub hPhat.choose_spec⟩
  refine ⟨fun hsep ↦ ?_, fun ⟨hfeas_full, _⟩ ↦ hfeas_full.2⟩
  have hfeas_full : IsEpigraphFeasible P U R uStar tStar := ⟨hfeas.1, hsep⟩
  have hepi : sInf {t : ℝ | ∃ u, IsEpigraphFeasible P U R u t} = tStar := by
    obtain ⟨p₀, hp₀⟩ := hP
    obtain ⟨b₀, hb₀⟩ := hbdd p₀ hp₀
    have hbdd_epi : BddBelow {t : ℝ | ∃ u, IsEpigraphFeasible P U R u t} :=
      ⟨b₀, fun _ ⟨u, hu, hle⟩ ↦ (hb₀ ⟨u, hu, rfl⟩).trans (hle p₀ hp₀)⟩
    exact le_antisymm (csInf_le hbdd_epi ⟨uStar, hfeas_full⟩)
      (le_csInf ⟨tStar, uStar, hfeas_full⟩
        fun t ⟨u, hu, hle⟩ ↦ hopt u t ⟨hu, fun p hp ↦ hle p (hsub hp)⟩)
  exact ⟨hfeas_full, by rw [← epigraph_inf_eq_inf_sup hP ⟨uStar, hfeas.1⟩ hbdd, hepi]⟩

/-- Delayed constraint generation progress certificate: any violated price `pNew ∈ P` with
`tStar < R pNew uStar` is absent from `Phat`, so inserting `pNew` strictly enlarges `Phat`. -/
theorem cuttingPlane_cut_not_mem {E Θ : Type*} [DecidableEq E] {Phat : Finset E} {U : Set Θ}
    {R : E → Θ → ℝ} {uStar : Θ} {tStar : ℝ} (hfeas : IsEpigraphFeasible Phat U R uStar tStar)
    {pNew : E} (hviol : tStar < R pNew uStar) :
    pNew ∉ Phat ∧ Phat.card < (insert pNew Phat).card := by
  have hnot : pNew ∉ Phat := fun hmem ↦ not_le_of_gt hviol (hfeas.2 pNew hmem)
  exact ⟨hnot, by rw [Finset.card_insert_of_notMem hnot]; omega⟩

/-- Sharpness witness for Section 5.1's convexity hypothesis
(`rrpoDiscreteValue_eq_inf_sup_of_convexOn`), showing why `arXiv:2306.09659v2` Section 5.1
assumes convexity of `R p` in `u` rather than mere slicewise quasiconvexity (unlike Theorem 2):
on the compact convex uncertainty set `U = [0, 1]` and positive Cartesian price set `P = {1, 2}`,
the jointly continuous strictly positive single-product demand family `d` yields monotone/antitone
(hence quasiconvex) positive revenue slices `R p₁ u = 1 + min (3 u) (1 + u)` and
`R p₂ u = 1 + min (3 (1 - u)) (2 - u)` with `rrpoDiscreteValue P U R = 2 < 5 / 2 =
inf_{u ∈ U} max_{p ∈ P} R p u`. -/
theorem quasiconvex_sum_minimax_counterexample :
    let Pgrid : Fin 1 → Finset ℝ := fun _ ↦ {1, 2}
    let P : Finset (Fin 1 → ℝ) := cartesianPriceSet Pgrid
    let hP : P.Nonempty :=
      cartesianPriceSet_nonempty_iff.mpr fun _ ↦ ⟨1, by simp [Pgrid]⟩
    let U : Set ℝ := Set.Icc 0 1
    let d : ℝ → (Fin 1 → ℝ) → Fin 1 → ℝ := fun u p _ ↦
      (2 - p 0) * (1 + min (3 * u) (1 + u)) +
        ((p 0 - 1) / 2) * (1 + min (3 * (1 - u)) (2 - u))
    let R : (Fin 1 → ℝ) → ℝ → ℝ := fun p u ↦ revenue (d u) p
    (∀ p ∈ P, ∀ i, 0 < p i) ∧
      U.Nonempty ∧ IsCompact U ∧ Convex ℝ U ∧
      Continuous (fun x : ℝ × (Fin 1 → ℝ) ↦ d x.1 x.2) ∧
      (∀ p ∈ P, ∀ u ∈ U, ∀ i, 0 < d u p i) ∧
      (∀ p ∈ P, ∀ u ∈ U, 0 < R p u) ∧
      (∀ p ∈ P, ContinuousOn (R p) U) ∧
      (∀ p ∈ P, QuasiconvexOn ℝ U (R p)) ∧
      rrpoDiscreteValue P U R = 2 ∧
      sInf ((fun u ↦ P.sup' hP (fun p ↦ R p u)) '' U) = 5 / 2 := by
  classical
  intro Pgrid P hP U d R
  let p₁ : Fin 1 → ℝ := fun _ ↦ 1
  let p₂ : Fin 1 → ℝ := fun _ ↦ 2
  have hp12 : p₁ ≠ p₂ := fun h ↦ by have := congrFun h 0; norm_num [p₁, p₂] at this
  have hP_eq : P = {p₁, p₂} := by
    ext p
    simp only [P, mem_cartesianPriceSet_iff, Pgrid, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
    · rcases hp 0 with h1 | h2
      · left; ext i; fin_cases i; exact h1
      · right; ext i; fin_cases i; exact h2
    · rcases hp with rfl | rfl <;> intro i <;> fin_cases i <;> simp [p₁, p₂]
  have hP_pos : ∀ p ∈ P, ∀ i, 0 < p i :=
    fun p hp ↦ pos_of_mem_cartesianPriceSet (fun i t ht ↦ by
      fin_cases i; simp only [Pgrid, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;> norm_num) hp
  have hU_ne : U.Nonempty := ⟨0, by norm_num [U]⟩
  have hd_cont : Continuous (fun x : ℝ × (Fin 1 → ℝ) ↦ d x.1 x.2) := by
    refine continuous_pi fun _ ↦ ?_
    have hu : Continuous (fun x : ℝ × (Fin 1 → ℝ) ↦ x.1) := continuous_fst
    have hp0 : Continuous (fun x : ℝ × (Fin 1 → ℝ) ↦ x.2 0) :=
      (continuous_apply 0).comp continuous_snd
    exact ((continuous_const.sub hp0).mul
      (continuous_const.add ((continuous_const.mul hu).min (continuous_const.add hu)))).add
      (((hp0.sub continuous_const).div_const 2).mul (continuous_const.add
        ((continuous_const.mul (continuous_const.sub hu)).min (continuous_const.sub hu))))
  have hR1 : ∀ u, R p₁ u = 1 + min (3 * u) (1 + u) := fun u ↦ by
    simp only [R, revenue_def, Fin.sum_univ_one, Fin.isValue, p₁, d]; ring
  have hR2 : ∀ u, R p₂ u = 1 + min (3 * (1 - u)) (2 - u) := fun u ↦ by
    simp only [R, revenue_def, Fin.sum_univ_one, Fin.isValue, p₂, d]; ring
  have hd_pos : ∀ p ∈ P, ∀ u ∈ U, ∀ i, 0 < d u p i := fun p hp u hu i ↦ by
    fin_cases i; rw [hP_eq] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    have hm1 : 0 ≤ min (3 * u) (1 + u) := le_min (by linarith only [hu.1]) (by linarith only [hu.1])
    have hm2 : 0 ≤ min (3 * (1 - u)) (2 - u) :=
      le_min (by linarith only [hu.2]) (by linarith only [hu.2])
    rcases hp with rfl | rfl <;> dsimp [d, p₁, p₂] <;> linarith only [hm1, hm2]
  have hR_pos : ∀ p ∈ P, ∀ u ∈ U, 0 < R p u := fun p hp u hu ↦ by
    simp only [R, revenue_def, Fin.sum_univ_one]
    exact mul_pos (hP_pos p hp 0) (hd_pos p hp u hu 0)
  have hcont : ∀ p ∈ P, ContinuousOn (R p) U := fun p _ ↦ by
    have hc : Continuous (fun u ↦ p 0 * d u p 0) :=
      continuous_const.mul ((continuous_apply 0).comp (hd_cont.comp
        (continuous_id.prodMk continuous_const)))
    exact (hc.congr fun u ↦ by simp [R, revenue_def]).continuousOn
  have hqconv : ∀ p ∈ P, QuasiconvexOn ℝ U (R p) := fun p hp ↦ by
    rw [hP_eq] at hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · have hm1 : MonotoneOn (R p₁) U := fun a _ b _ hab ↦ by
        change R p₁ a ≤ R p₁ b
        rw [hR1, hR1]
        exact add_le_add_right
          (min_le_min (mul_le_mul_of_nonneg_left hab (by norm_num : (0 : ℝ) ≤ 3))
            (add_le_add_right hab 1)) 1
      exact hm1.quasiconvexOn (convex_Icc 0 1)
    · have hm2 : AntitoneOn (R p₂) U := fun a _ b _ hab ↦ by
        change R p₂ b ≤ R p₂ a
        rw [hR2, hR2]
        exact add_le_add_right
          (min_le_min
            (mul_le_mul_of_nonneg_left (sub_le_sub_left hab 1) (by norm_num : (0 : ℝ) ≤ 3))
            (sub_le_sub_left hab 2)) 1
      exact hm2.quasiconvexOn (convex_Icc 0 1)
  have hrrpo : rrpoDiscreteValue P U R = 2 := by
    rw [rrpoDiscreteValue_def]
    let πStar : (Fin 1 → ℝ) → ℝ := fun p ↦ if p = p₁ then 1 / 2 else if p = p₂ then 1 / 2 else 0
    have hπStar : P.IsSimplexWeightOn πStar := by
      refine ⟨fun p _ ↦ by dsimp [πStar]; split_ifs <;> norm_num, ?_⟩
      rw [hP_eq, Finset.sum_pair hp12]
      simp [πStar, hp12.symm]; norm_num
    have hge2 : ∀ u ∈ U, 2 ≤ ∑ p ∈ P, R p u * πStar p := fun u hu ↦ by
      rw [hP_eq, Finset.sum_pair hp12, hR1, hR2]
      simp only [πStar, ↓reduceIte, hp12.symm]
      have h1 : min (3 * u) (1 + u) = 3 * u ∨ min (3 * u) (1 + u) = 1 + u := min_choice _ _
      have h2 : min (3 * (1 - u)) (2 - u) = 3 * (1 - u) ∨
          min (3 * (1 - u)) (2 - u) = 2 - u := min_choice _ _
      rcases h1 with e1 | e1 <;> rcases h2 with e2 | e2 <;> rw [e1, e2] <;>
        linarith only [hu.1, hu.2]
    have hStar_val : sInf ((fun u ↦ ∑ p ∈ P, R p u * πStar p) '' U) = 2 :=
      le_antisymm
        (csInf_le ⟨2, fun _ ⟨u, hu, h⟩ ↦ h ▸ hge2 u hu⟩
          ⟨0, ⟨le_rfl, by norm_num⟩, by
            dsimp only; rw [hP_eq, Finset.sum_pair hp12, hR1, hR2]
            simp [πStar, hp12.symm]; norm_num⟩)
        (le_csInf (hU_ne.image _) fun _ ⟨u, hu, h⟩ ↦ h ▸ hge2 u hu)
    refine le_antisymm
      (csSup_le ⟨_, πStar, hπStar, rfl⟩ fun _ ⟨π, hπ, h⟩ ↦ ?_)
      (le_csSup (bddAbove_rrpoDiscreteValue P U R) ⟨πStar, hπStar, hStar_val⟩)
    rw [← h]
    have hbddπ : BddBelow ((fun u ↦ ∑ p ∈ P, R p u * π p) '' U) :=
      ⟨0, fun _ ⟨u, hu, h'⟩ ↦ h' ▸ Finset.sum_nonneg fun p hp ↦
        mul_nonneg (hR_pos p hp u hu).le (hπ.1 p hp)⟩
    have hle0 := csInf_le hbddπ ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩
    have hle1 := csInf_le hbddπ ⟨1, ⟨by norm_num, le_rfl⟩, rfl⟩
    have hsum0 : ∑ p ∈ P, R p 0 * π p = π p₁ + 3 * π p₂ := by
      rw [hP_eq, Finset.sum_pair hp12, hR1, hR2]; norm_num
    have hsum1 : ∑ p ∈ P, R p 1 * π p = 3 * π p₁ + π p₂ := by
      rw [hP_eq, Finset.sum_pair hp12, hR1, hR2]; norm_num
    have hsumπ : π p₁ + π p₂ = 1 := by simpa [hP_eq, Finset.sum_pair hp12] using hπ.2
    dsimp only at hle0 hle1
    linarith only [hle0, hle1, hsum0, hsum1, hsumπ]
  have hsup_ge : ∀ u ∈ U, (5 : ℝ) / 2 ≤ P.sup' hP (fun p ↦ R p u) := fun u hu ↦ by
    have hp1_mem : p₁ ∈ P := by rw [hP_eq]; simp
    have hp2_mem : p₂ ∈ P := by rw [hP_eq]; simp
    by_cases hu_half : u ≤ 1 / 2
    · have hle : (5 : ℝ) / 2 ≤ R p₂ u := by
        rw [hR2]
        have hm : (3 : ℝ) / 2 ≤ min (3 * (1 - u)) (2 - u) :=
          le_min (by linarith only [hu_half]) (by linarith only [hu_half])
        linarith only [hm]
      exact hle.trans (Finset.le_sup' (fun p ↦ R p u) hp2_mem)
    · push Not at hu_half
      have hle : (5 : ℝ) / 2 ≤ R p₁ u := by
        rw [hR1]
        have hm : (3 : ℝ) / 2 ≤ min (3 * u) (1 + u) :=
          le_min (by linarith only [hu_half]) (by linarith only [hu_half])
        linarith only [hm]
      exact hle.trans (Finset.le_sup' (fun p ↦ R p u) hp1_mem)
  have hinf_sup : sInf ((fun u ↦ P.sup' hP (fun p ↦ R p u)) '' U) = 5 / 2 := by
    have hhalf : P.sup' hP (fun p ↦ R p (1 / 2)) = 5 / 2 := by
      have hp1_mem : p₁ ∈ P := by rw [hP_eq]; simp
      refine le_antisymm (Finset.sup'_le hP _ fun p hp ↦ ?_)
        ((by rw [hR1]; norm_num : (5 : ℝ) / 2 ≤ R p₁ (1 / 2)).trans
          (Finset.le_sup' (fun p ↦ R p (1 / 2)) hp1_mem))
      rw [hP_eq] at hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · rw [hR1]; norm_num
      · rw [hR2]; norm_num
    exact le_antisymm
      (hhalf ▸ csInf_le ⟨5 / 2, fun _ ⟨u, hu, h⟩ ↦ h ▸ hsup_ge u hu⟩
        ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩)
      (le_csInf (hU_ne.image _) fun _ ⟨u, hu, h⟩ ↦ h ▸ hsup_ge u hu)
  exact ⟨hP_pos, hU_ne, isCompact_Icc, convex_Icc 0 1, hd_cont, hd_pos, hR_pos, hcont, hqconv,
    hrrpo, hinf_sup⟩

/-- **Sharpness of Section 5.1's convexity hypothesis (negated universal refutation under
slicewise quasiconvexity)**: slicewise quasiconvexity `∀ p ∈ P, QuasiconvexOn ℝ U (R p)` on a
nonempty compact convex uncertainty set `U` does not imply `rrpoDiscreteValue P U R = sInf ((fun
u ↦ P.sup' hP (fun p ↦ R p u)) '' U)`, showing why `arXiv:2306.09659v2` Section 5.1
(`rrpoDiscreteValue_eq_inf_sup_of_convexOn`) relies on convexity in `u` rather than mere
slicewise quasiconvexity (unlike Theorem 2). -/
theorem not_minimax_of_slicewise_quasiconvex :
    ¬ (∀ (E Θ : Type) [TopologicalSpace Θ] [AddCommGroup Θ] [Module ℝ Θ]
        [IsTopologicalAddGroup Θ] [ContinuousSMul ℝ Θ]
        (P : Finset E) (hP : P.Nonempty) (U : Set Θ) (R : E → Θ → ℝ),
        U.Nonempty → IsCompact U → Convex ℝ U →
        (∀ p ∈ P, ContinuousOn (R p) U) →
        (∀ p ∈ P, QuasiconvexOn ℝ U (R p)) →
        rrpoDiscreteValue P U R = sInf ((fun u ↦ P.sup' hP (fun p ↦ R p u)) '' U)) := by
  intro hall
  obtain ⟨-, hU, hUc, hU_conv, -, -, -, hcont, hqconv, hrrpo, hinf_sup⟩ :=
    quasiconvex_sum_minimax_counterexample
  have hP : (cartesianPriceSet (fun _ : Fin 1 ↦ ({1, 2} : Finset ℝ))).Nonempty :=
    cartesianPriceSet_nonempty_iff.mpr fun _ ↦ ⟨1, by simp⟩
  have heq := hall _ _ _ hP _ _ hU hUc hU_conv hcont hqconv
  linarith

end FinitePriceConvexU

/-! ### McCormick and bivariate binary-simplex linearization -/

section Linearization

/-- Binary price-selection indicator $\mathbf{1}_{t = p_i}$. -/
noncomputable def priceIndicator {I : ℕ} (p : Fin I → ℝ) (i : Fin I) (t : ℝ) : ℝ := by
  classical
  exact if t = p i then 1 else 0

/-- Definitional expansion of `priceIndicator`. -/
lemma priceIndicator_def {I : ℕ} (p : Fin I → ℝ) (i : Fin I) (t : ℝ) :
    priceIndicator p i t = @ite ℝ (t = p i) (Classical.propDecidable _) 1 0 := rfl

@[simp]
lemma priceIndicator_self {I : ℕ} (p : Fin I → ℝ) (i : Fin I) :
    priceIndicator p i (p i) = 1 := by classical simp [priceIndicator]

@[simp]
lemma priceIndicator_of_ne {I : ℕ} (p : Fin I → ℝ) (i : Fin I) {t : ℝ} (ht : t ≠ p i) :
    priceIndicator p i t = 0 := by classical simp [priceIndicator, ht]

/-- Product price-selection indicator `priceIndicator p i t₁ * priceIndicator p j t₂`. -/
noncomputable def pairIndicator {I : ℕ} (p : Fin I → ℝ) (i j : Fin I) (t₁ t₂ : ℝ) : ℝ :=
  priceIndicator p i t₁ * priceIndicator p j t₂

/-- Definitional expansion of `pairIndicator`. -/
lemma pairIndicator_def {I : ℕ} (p : Fin I → ℝ) (i j : Fin I) (t₁ t₂ : ℝ) :
    pairIndicator p i j t₁ t₂ = priceIndicator p i t₁ * priceIndicator p j t₂ := rfl

/-- Linearization variable $w_{s, j, t} = \mathbf{1}_{t = p_j} \mu_s$ coupling a simplex weight
$\mu$ with a price vector $p$. -/
noncomputable def simplexLinVar {ι : Type*} {I : ℕ} (μ : ι → ℝ) (p : Fin I → ℝ) (s : ι)
    (j : Fin I) (t : ℝ) : ℝ := by
  classical
  exact if t = p j then μ s else 0

/-- Definitional expansion of `simplexLinVar`. -/
lemma simplexLinVar_def {ι : Type*} {I : ℕ} (μ : ι → ℝ) (p : Fin I → ℝ) (s : ι) (j : Fin I)
    (t : ℝ) :
    simplexLinVar μ p s j t = @ite ℝ (t = p j) (Classical.propDecidable _) (μ s) 0 := rfl

@[simp]
lemma simplexLinVar_self {ι : Type*} {I : ℕ} (μ : ι → ℝ) (p : Fin I → ℝ) (s : ι) (j : Fin I) :
    simplexLinVar μ p s j (p j) = μ s := by classical simp [simplexLinVar]

@[simp]
lemma simplexLinVar_of_ne {ι : Type*} {I : ℕ} (μ : ι → ℝ) (p : Fin I → ℝ) (s : ι) (j : Fin I)
    {t : ℝ} (ht : t ≠ p j) :
    simplexLinVar μ p s j t = 0 := by classical simp [simplexLinVar, ht]

/-- Weighted sum over `P j` against a vector agreeing with `simplexLinVar μ p s j` on `P j`. -/
lemma sum_mul_eq_of_eq_simplexLinVar {ι : Type*} {I : ℕ} {P : Fin I → Finset ℝ}
    {p : Fin I → ℝ} (hp : p ∈ cartesianPriceSet P) (μ : ι → ℝ) (s : ι) (j : Fin I)
    (f : ℝ → ℝ) {w : ℝ → ℝ} (hw : ∀ t ∈ P j, w t = simplexLinVar μ p s j t) :
    ∑ t ∈ P j, f t * w t = μ s * f (p j) := by
  have hmem := mem_cartesianPriceSet_iff.mp hp j
  exact sum_mul_eq_of_eq_ite (P j) hmem (μ s) f fun t ht ↦ by
    rw [hw t ht, simplexLinVar_def]

private lemma existsUnique_price_of_binary_sum_eq_one {I : ℕ} (P : Fin I → Finset ℝ)
    {x : Fin I → ℝ → ℝ} (hx_bin : ∀ i, ∀ t ∈ P i, x i t = 0 ∨ x i t = 1)
    (hx_sum : ∀ i, ∑ t ∈ P i, x i t = 1) :
    ∃! p, p ∈ cartesianPriceSet P ∧ ∀ i, ∀ t ∈ P i, x i t = priceIndicator p i t := by
  classical
  have hx_nn : ∀ i, ∀ t ∈ P i, 0 ≤ x i t := fun i t ht ↦ by
    rcases hx_bin i t ht with h0 | h1 <;> linarith
  have hex : ∀ i : Fin I, ∃ t₀ ∈ P i, x i t₀ = 1 := fun i ↦ by
    by_contra! hno
    have hsum0 : ∑ t ∈ P i, x i t = 0 :=
      Finset.sum_eq_zero fun t ht ↦ (hx_bin i t ht).resolve_right (hno t ht)
    linarith [hx_sum i]
  choose p hp_mem hp_one using hex
  have hx_ind : ∀ i, ∀ t ∈ P i, x i t = priceIndicator p i t := fun i t ht ↦ by
    by_cases htp : t = p i
    · subst htp; simp [hp_one i]
    · have hsub : ({p i, t} : Finset ℝ) ⊆ P i := fun s hs ↦ by
        rcases Finset.mem_insert.mp hs with rfl | hs'
        · exact hp_mem i
        · exact Finset.mem_singleton.mp hs' ▸ ht
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun s hs _ ↦ hx_nn i s hs
      rw [Finset.sum_pair (Ne.symm htp)] at hle
      have hx0 : x i t = 0 := le_antisymm (by linarith [hp_one i, hx_sum i]) (hx_nn i t ht)
      simp [hx0, htp]
  refine ⟨p, ⟨mem_cartesianPriceSet_iff.mpr hp_mem, hx_ind⟩, fun q ⟨hq_mem, hq_ind⟩ ↦ ?_⟩
  ext i
  have h1 := hx_ind i (q i) (mem_cartesianPriceSet_iff.mp hq_mem i)
  have h2 := hq_ind i (q i) (mem_cartesianPriceSet_iff.mp hq_mem i)
  by_contra hne
  have hpi : priceIndicator p i (q i) = 0 := priceIndicator_of_ne p i hne
  have hqi : priceIndicator q i (q i) = 1 := priceIndicator_self q i
  linarith

/-- Feasible region for the binary selection and pairwise-product linearization `(x, y)` on a
Cartesian price set `cartesianPriceSet P`, enforcing binary `x`, unit price selection per product,
row marginalization to `x i t₁`, column marginalization to `x j t₂`, and binary `y`. -/
def LinearSelectionFeasible {I : ℕ} (P : Fin I → Finset ℝ) (x : Fin I → ℝ → ℝ)
    (y : Fin I → Fin I → ℝ → ℝ → ℝ) : Prop :=
  (∀ i, ∀ t ∈ P i, x i t = 0 ∨ x i t = 1) ∧
  (∀ i, ∑ t ∈ P i, x i t = 1) ∧
  (∀ i j, i ≠ j → ∀ t₁ ∈ P i, ∑ t₂ ∈ P j, y i j t₁ t₂ = x i t₁) ∧
  (∀ i j, i ≠ j → ∀ t₂ ∈ P j, ∑ t₁ ∈ P i, y i j t₁ t₂ = x j t₂) ∧
  (∀ i j, i ≠ j → ∀ t₁ ∈ P i, ∀ t₂ ∈ P j, y i j t₁ t₂ = 0 ∨ y i j t₁ t₂ = 1)

/-- Definitional expansion of `LinearSelectionFeasible`. -/
lemma linearSelectionFeasible_def {I : ℕ} (P : Fin I → Finset ℝ) (x : Fin I → ℝ → ℝ)
    (y : Fin I → Fin I → ℝ → ℝ → ℝ) :
    LinearSelectionFeasible P x y =
      ((∀ i, ∀ t ∈ P i, x i t = 0 ∨ x i t = 1) ∧
      (∀ i, ∑ t ∈ P i, x i t = 1) ∧
      (∀ i j, i ≠ j → ∀ t₁ ∈ P i, ∑ t₂ ∈ P j, y i j t₁ t₂ = x i t₁) ∧
      (∀ i j, i ≠ j → ∀ t₂ ∈ P j, ∑ t₁ ∈ P i, y i j t₁ t₂ = x j t₂) ∧
      (∀ i j, i ≠ j → ∀ t₁ ∈ P i, ∀ t₂ ∈ P j, y i j t₁ t₂ = 0 ∨ y i j t₁ t₂ = 1)) := rfl

@[simp, grind =]
lemma linearSelectionFeasible_iff {I : ℕ} {P : Fin I → Finset ℝ} {x : Fin I → ℝ → ℝ}
    {y : Fin I → Fin I → ℝ → ℝ → ℝ} :
    LinearSelectionFeasible P x y ↔
      (∀ i, ∀ t ∈ P i, x i t = 0 ∨ x i t = 1) ∧
      (∀ i, ∑ t ∈ P i, x i t = 1) ∧
      (∀ i j, i ≠ j → ∀ t₁ ∈ P i, ∑ t₂ ∈ P j, y i j t₁ t₂ = x i t₁) ∧
      (∀ i j, i ≠ j → ∀ t₂ ∈ P j, ∑ t₁ ∈ P i, y i j t₁ t₂ = x j t₂) ∧
      (∀ i j, i ≠ j → ∀ t₁ ∈ P i, ∀ t₂ ∈ P j, y i j t₁ t₂ = 0 ∨ y i j t₁ t₂ = 1) := Iff.rfl

/-- Any Cartesian price vector `p ∈ cartesianPriceSet P` induces a feasible binary linearization
`(priceIndicator p, pairIndicator p)`. -/
theorem linearSelectionFeasible_of_mem {I : ℕ} {P : Fin I → Finset ℝ} {p : Fin I → ℝ}
    (hp : p ∈ cartesianPriceSet P) :
    LinearSelectionFeasible P (priceIndicator p) (pairIndicator p) := by
  classical
  have hmem := mem_cartesianPriceSet_iff.mp hp
  refine ⟨fun i t _ ↦ by by_cases h : t = p i <;> [right; left] <;> simp [h],
    fun i ↦ by simp [priceIndicator, hmem i],
    fun i j _ t₁ _ ↦ by simp [pairIndicator, priceIndicator, hmem j],
    fun i j _ t₂ _ ↦ by simp [pairIndicator, priceIndicator, hmem i],
    fun i j _ t₁ _ t₂ _ ↦ by
      by_cases h1 : t₁ = p i <;> by_cases h2 : t₂ = p j <;> simp [pairIndicator, h1, h2]⟩

/-- Relaxed feasible region for binary price selection and pairwise linearization `(x, y)` on a
Cartesian price set `cartesianPriceSet P`, replacing binary integrality of `y` with
nonnegativity `0 ≤ y i j t₁ t₂`. -/
def LinearSelectionRelaxedFeasible {I : ℕ} (P : Fin I → Finset ℝ) (x : Fin I → ℝ → ℝ)
    (y : Fin I → Fin I → ℝ → ℝ → ℝ) : Prop :=
  (∀ i, ∀ t ∈ P i, x i t = 0 ∨ x i t = 1) ∧
  (∀ i, ∑ t ∈ P i, x i t = 1) ∧
  (∀ i j, i ≠ j → ∀ t₁ ∈ P i, ∑ t₂ ∈ P j, y i j t₁ t₂ = x i t₁) ∧
  (∀ i j, i ≠ j → ∀ t₂ ∈ P j, ∑ t₁ ∈ P i, y i j t₁ t₂ = x j t₂) ∧
  (∀ i j, i ≠ j → ∀ t₁ ∈ P i, ∀ t₂ ∈ P j, 0 ≤ y i j t₁ t₂)

/-- Definitional expansion of `LinearSelectionRelaxedFeasible`. -/
lemma linearSelectionRelaxedFeasible_def {I : ℕ} (P : Fin I → Finset ℝ) (x : Fin I → ℝ → ℝ)
    (y : Fin I → Fin I → ℝ → ℝ → ℝ) :
    LinearSelectionRelaxedFeasible P x y =
      ((∀ i, ∀ t ∈ P i, x i t = 0 ∨ x i t = 1) ∧
      (∀ i, ∑ t ∈ P i, x i t = 1) ∧
      (∀ i j, i ≠ j → ∀ t₁ ∈ P i, ∑ t₂ ∈ P j, y i j t₁ t₂ = x i t₁) ∧
      (∀ i j, i ≠ j → ∀ t₂ ∈ P j, ∑ t₁ ∈ P i, y i j t₁ t₂ = x j t₂) ∧
      (∀ i j, i ≠ j → ∀ t₁ ∈ P i, ∀ t₂ ∈ P j, 0 ≤ y i j t₁ t₂)) := rfl

@[simp, grind =]
lemma linearSelectionRelaxedFeasible_iff {I : ℕ} {P : Fin I → Finset ℝ} {x : Fin I → ℝ → ℝ}
    {y : Fin I → Fin I → ℝ → ℝ → ℝ} :
    LinearSelectionRelaxedFeasible P x y ↔
      (∀ i, ∀ t ∈ P i, x i t = 0 ∨ x i t = 1) ∧
      (∀ i, ∑ t ∈ P i, x i t = 1) ∧
      (∀ i j, i ≠ j → ∀ t₁ ∈ P i, ∑ t₂ ∈ P j, y i j t₁ t₂ = x i t₁) ∧
      (∀ i j, i ≠ j → ∀ t₂ ∈ P j, ∑ t₁ ∈ P i, y i j t₁ t₂ = x j t₂) ∧
      (∀ i j, i ≠ j → ∀ t₁ ∈ P i, ∀ t₂ ∈ P j, 0 ≤ y i j t₁ t₂) := Iff.rfl

/-- Every binary-feasible point `(x, y)` of `LinearSelectionFeasible P` satisfies the relaxed
constraints `LinearSelectionRelaxedFeasible P x y`. -/
theorem linearSelectionRelaxedFeasible_of_linearSelectionFeasible {I : ℕ} {P : Fin I → Finset ℝ}
    {x : Fin I → ℝ → ℝ} {y : Fin I → Fin I → ℝ → ℝ → ℝ}
    (hfeas : LinearSelectionFeasible P x y) :
    LinearSelectionRelaxedFeasible P x y :=
  ⟨hfeas.1, hfeas.2.1, hfeas.2.2.1, hfeas.2.2.2.1, fun i j hij t₁ ht₁ t₂ ht₂ ↦ by
    rcases hfeas.2.2.2.2 i j hij t₁ ht₁ t₂ ht₂ with h0 | h1 <;> linarith⟩

/-- Concrete non-degenerate two-product witness inhabiting `LinearSelectionRelaxedFeasible` on
`P = {1, 2} × {1, 2}` at `p = (1, 2)`. -/
theorem linearSelectionRelaxedFeasible_witness :
    ∃ x y, LinearSelectionRelaxedFeasible (fun _ : Fin 2 ↦ ({1, 2} : Finset ℝ)) x y :=
  ⟨priceIndicator ![1, 2], pairIndicator ![1, 2],
    linearSelectionRelaxedFeasible_of_linearSelectionFeasible
      (linearSelectionFeasible_of_mem (mem_cartesianPriceSet_iff.mpr fun i ↦ by
        fin_cases i <;> simp))⟩

/-- Even when binary integrality of `y` is relaxed to nonnegativity `0 ≤ y`, the marginalization
constraints already force `x` to select a unique `p ∈ cartesianPriceSet P` and force
`y i j t₁ t₂ = x i t₁ * x j t₂`. -/
theorem existsUnique_mem_of_linearSelection_nonneg {I : ℕ} {P : Fin I → Finset ℝ}
    {x : Fin I → ℝ → ℝ} {y : Fin I → Fin I → ℝ → ℝ → ℝ}
    (hfeas : LinearSelectionRelaxedFeasible P x y) :
    ∃! p, p ∈ cartesianPriceSet P ∧
      (∀ i, ∀ t ∈ P i, x i t = priceIndicator p i t) ∧
      (∀ i j, i ≠ j → ∀ t₁ ∈ P i, ∀ t₂ ∈ P j, y i j t₁ t₂ = x i t₁ * x j t₂) := by
  classical
  obtain ⟨hx_bin, hx_sum, hy_row, hy_col, hy_nn⟩ := hfeas
  obtain ⟨p, ⟨hp_mem, hx_eq⟩, hp_uniq⟩ := existsUnique_price_of_binary_sum_eq_one P hx_bin hx_sum
  have hy_eq : ∀ i j, i ≠ j → ∀ t₁ ∈ P i, ∀ t₂ ∈ P j, y i j t₁ t₂ = x i t₁ * x j t₂ := by
    intro i j hij t₁ ht₁ t₂ ht₂
    by_cases h1 : t₁ = p i
    · by_cases h2 : t₂ = p j
      · have hzero : ∀ s₂ ∈ P j, s₂ ≠ p j → y i j t₁ s₂ = 0 := fun s₂ hs₂ hne₂ ↦
          (Finset.sum_eq_zero_iff_of_nonneg fun s₁ hs₁ ↦ hy_nn i j hij s₁ hs₁ s₂ hs₂).mp
            (by rw [hy_col i j hij s₂ hs₂, hx_eq j s₂ hs₂, priceIndicator_of_ne p j hne₂]) t₁ ht₁
        have hpj : p j ∈ P j := mem_cartesianPriceSet_iff.mp hp_mem j
        have hsum_single : ∑ s₂ ∈ P j, y i j t₁ s₂ = y i j t₁ (p j) :=
          Finset.sum_eq_single (p j) hzero (fun ha ↦ False.elim (ha hpj))
        have hyt : y i j t₁ t₂ = 1 := by
          rw [h2, ← hsum_single, hy_row i j hij t₁ ht₁, hx_eq i t₁ ht₁, h1, priceIndicator_self]
        rw [hyt, hx_eq i t₁ ht₁, hx_eq j t₂ ht₂, h1, h2, priceIndicator_self,
          priceIndicator_self, mul_one]
      · have hy0 : y i j t₁ t₂ = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun s₁ hs₁ ↦
          hy_nn i j hij s₁ hs₁ t₂ ht₂).mp
            (by rw [hy_col i j hij t₂ ht₂, hx_eq j t₂ ht₂, priceIndicator_of_ne p j h2]) t₁ ht₁
        rw [hy0, hx_eq j t₂ ht₂, priceIndicator_of_ne p j h2, mul_zero]
    · have hy0 : y i j t₁ t₂ = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun s₂ hs₂ ↦
        hy_nn i j hij t₁ ht₁ s₂ hs₂).mp
          (by rw [hy_row i j hij t₁ ht₁, hx_eq i t₁ ht₁, priceIndicator_of_ne p i h1]) t₂ ht₂
      rw [hy0, hx_eq i t₁ ht₁, priceIndicator_of_ne p i h1, zero_mul]
  exact ⟨p, ⟨hp_mem, hx_eq, hy_eq⟩, fun q ⟨hq_mem, hq_eq, _⟩ ↦ hp_uniq q ⟨hq_mem, hq_eq⟩⟩

/-- Any feasible point `(x, y)` of `LinearSelectionFeasible P` corresponds to a unique price
vector `p ∈ cartesianPriceSet P` with `x = priceIndicator p` and `y = pairIndicator p` on `P`. -/
theorem existsUnique_mem_of_linearSelectionFeasible {I : ℕ} {P : Fin I → Finset ℝ}
    {x : Fin I → ℝ → ℝ} {y : Fin I → Fin I → ℝ → ℝ → ℝ}
    (hfeas : LinearSelectionFeasible P x y) :
    ∃! p, p ∈ cartesianPriceSet P ∧
      (∀ i, ∀ t ∈ P i, x i t = priceIndicator p i t) ∧
      (∀ i j, i ≠ j → ∀ t₁ ∈ P i, ∀ t₂ ∈ P j, y i j t₁ t₂ = pairIndicator p i j t₁ t₂) := by
  obtain ⟨p, ⟨hp_mem, hx_eq, hy_eq⟩, _⟩ :=
    existsUnique_mem_of_linearSelection_nonneg
      (linearSelectionRelaxedFeasible_of_linearSelectionFeasible hfeas)
  refine ⟨p, ⟨hp_mem, hx_eq, fun i j hij t₁ ht₁ t₂ ht₂ ↦ ?_⟩, fun q ⟨hq_mem, hq_eq, _⟩ ↦ ?_⟩
  · rw [hy_eq i j hij t₁ ht₁ t₂ ht₂, pairIndicator_def, hx_eq i t₁ ht₁, hx_eq j t₂ ht₂]
  · ext i
    by_contra hne
    have hq_mem_i := mem_cartesianPriceSet_iff.mp hq_mem i
    have h1 := hx_eq i (q i) hq_mem_i
    have h2 := hq_eq i (q i) hq_mem_i
    rw [priceIndicator_of_ne p i hne] at h1
    rw [priceIndicator_self] at h2
    linarith

/-- Feasible region coupling a simplex weight vector `μ` on `S`, binary price indicators `x`, and
bivariate linearization variables `w` on a Cartesian price set `P`. -/
def SimplexLinearizationFeasible {ι : Type*} {I : ℕ} (S : Finset ι) (P : Fin I → Finset ℝ)
    (μ : ι → ℝ) (x : Fin I → ℝ → ℝ) (w : ι → Fin I → ℝ → ℝ) : Prop :=
  S.IsSimplexWeightOn μ ∧
  (∀ j, ∀ t ∈ P j, x j t = 0 ∨ x j t = 1) ∧
  (∀ j, ∑ t ∈ P j, x j t = 1) ∧
  (∀ s ∈ S, ∀ j, ∑ t ∈ P j, w s j t = μ s) ∧
  (∀ j, ∀ t ∈ P j, ∑ s ∈ S, w s j t = x j t) ∧
  (∀ s ∈ S, ∀ j, ∀ t ∈ P j, 0 ≤ w s j t)

/-- Definitional expansion of `SimplexLinearizationFeasible`. -/
lemma simplexLinearizationFeasible_def {ι : Type*} {I : ℕ} (S : Finset ι)
    (P : Fin I → Finset ℝ) (μ : ι → ℝ) (x : Fin I → ℝ → ℝ) (w : ι → Fin I → ℝ → ℝ) :
    SimplexLinearizationFeasible S P μ x w =
      (S.IsSimplexWeightOn μ ∧
      (∀ j, ∀ t ∈ P j, x j t = 0 ∨ x j t = 1) ∧
      (∀ j, ∑ t ∈ P j, x j t = 1) ∧
      (∀ s ∈ S, ∀ j, ∑ t ∈ P j, w s j t = μ s) ∧
      (∀ j, ∀ t ∈ P j, ∑ s ∈ S, w s j t = x j t) ∧
      (∀ s ∈ S, ∀ j, ∀ t ∈ P j, 0 ≤ w s j t)) := rfl

@[simp, grind =]
lemma simplexLinearizationFeasible_iff {ι : Type*} {I : ℕ} {S : Finset ι}
    {P : Fin I → Finset ℝ} {μ : ι → ℝ} {x : Fin I → ℝ → ℝ} {w : ι → Fin I → ℝ → ℝ} :
    SimplexLinearizationFeasible S P μ x w ↔
      S.IsSimplexWeightOn μ ∧
      (∀ j, ∀ t ∈ P j, x j t = 0 ∨ x j t = 1) ∧
      (∀ j, ∑ t ∈ P j, x j t = 1) ∧
      (∀ s ∈ S, ∀ j, ∑ t ∈ P j, w s j t = μ s) ∧
      (∀ j, ∀ t ∈ P j, ∑ s ∈ S, w s j t = x j t) ∧
      (∀ s ∈ S, ∀ j, ∀ t ∈ P j, 0 ≤ w s j t) := Iff.rfl

/-- Any simplex weight `μ` on `S` paired with `p ∈ cartesianPriceSet P` induces a feasible point
of `SimplexLinearizationFeasible S P`. -/
theorem simplexLinearizationFeasible_of_mem {ι : Type*} {I : ℕ} {S : Finset ι}
    {P : Fin I → Finset ℝ} {μ : ι → ℝ} (hμ : S.IsSimplexWeightOn μ)
    {p : Fin I → ℝ} (hp : p ∈ cartesianPriceSet P) :
    SimplexLinearizationFeasible S P μ (priceIndicator p) (simplexLinVar μ p) := by
  classical
  have hmem := mem_cartesianPriceSet_iff.mp hp
  refine ⟨hμ, fun j t _ ↦ by by_cases h : t = p j <;> [right; left] <;> simp [h],
    fun j ↦ by simp [priceIndicator, hmem j],
    fun s _ j ↦ by simp [simplexLinVar, hmem j],
    fun j t _ ↦ by by_cases h : t = p j <;> simp [simplexLinVar, h, hμ.2],
    fun s hs j t _ ↦ by by_cases h : t = p j <;> simp [simplexLinVar, h, hμ.1 s hs]⟩

/-- Exact McCormick linearization identity: every feasible tuple `(μ, x, w)` of
`SimplexLinearizationFeasible S P` selects a unique `p ∈ cartesianPriceSet P` and satisfies
`w s j t = μ s * x j t = simplexLinVar μ p s j t` for all `s ∈ S`, `j`, and `t ∈ P j`. -/
theorem w_eq_mul_of_simplexLinearizationFeasible {ι : Type*} {I : ℕ} {S : Finset ι}
    {P : Fin I → Finset ℝ} {μ : ι → ℝ} {x : Fin I → ℝ → ℝ} {w : ι → Fin I → ℝ → ℝ}
    (hfeas : SimplexLinearizationFeasible S P μ x w) :
    ∃! p, p ∈ cartesianPriceSet P ∧
      (∀ j, ∀ t ∈ P j, x j t = priceIndicator p j t) ∧
      (∀ s ∈ S, ∀ j, ∀ t ∈ P j, w s j t = μ s * x j t ∧ w s j t = simplexLinVar μ p s j t) := by
  classical
  obtain ⟨hμ, hx_bin, hx_sum, hw_mu, hw_x, hw_nn⟩ := hfeas
  obtain ⟨p, ⟨hp_mem, hx_eq⟩, hp_uniq⟩ := existsUnique_price_of_binary_sum_eq_one P hx_bin hx_sum
  have hw_eq : ∀ s ∈ S, ∀ j, ∀ t ∈ P j,
      w s j t = μ s * x j t ∧ w s j t = simplexLinVar μ p s j t := by
    intro s hs j t ht
    by_cases htp : t = p j
    · have hzero : ∀ t' ∈ P j, t' ≠ p j → w s j t' = 0 := fun t' ht' hne ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun s' hs' ↦ hw_nn s' hs' j t' ht').mp
          (by rw [hw_x j t' ht', hx_eq j t' ht', priceIndicator_of_ne p j hne]) s hs
      have hpj : p j ∈ P j := mem_cartesianPriceSet_iff.mp hp_mem j
      have hsum_single : ∑ t' ∈ P j, w s j t' = w s j (p j) :=
        Finset.sum_eq_single (p j) hzero (fun ha ↦ False.elim (ha hpj))
      have hval : w s j t = μ s := by rw [htp, ← hsum_single, hw_mu s hs j]
      rw [hval, hx_eq j t ht, htp, priceIndicator_self, simplexLinVar_self, mul_one]
      exact ⟨rfl, rfl⟩
    · have hw0 : w s j t = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun s' hs' ↦
        hw_nn s' hs' j t ht).mp
          (by rw [hw_x j t ht, hx_eq j t ht, priceIndicator_of_ne p j htp]) s hs
      have hne : simplexLinVar μ p s j t = 0 := simplexLinVar_of_ne μ p s j htp
      rw [hw0, hx_eq j t ht, priceIndicator_of_ne p j htp, hne, mul_zero]
      exact ⟨rfl, rfl⟩
  exact ⟨p, ⟨hp_mem, hx_eq, hw_eq⟩, fun q ⟨hq_mem, hq_eq, _⟩ ↦ hp_uniq q ⟨hq_mem, hq_eq⟩⟩

/-- The four McCormick envelope inequalities (`0 ≤ w`, `w ≤ x`, `w ≤ μ`, `x + μ - 1 ≤ w`) are
implied by `SimplexLinearizationFeasible`. -/
theorem mccormick_of_simplexLinearizationFeasible {ι : Type*} {I : ℕ} {S : Finset ι}
    {P : Fin I → Finset ℝ} {μ : ι → ℝ} {x : Fin I → ℝ → ℝ} {w : ι → Fin I → ℝ → ℝ}
    (hfeas : SimplexLinearizationFeasible S P μ x w)
    {s : ι} (hs : s ∈ S) (j : Fin I) {t : ℝ} (ht : t ∈ P j) :
    0 ≤ w s j t ∧ w s j t ≤ x j t ∧ w s j t ≤ μ s ∧ x j t + μ s - 1 ≤ w s j t := by
  obtain ⟨_, _, _, hw_eq⟩ := (w_eq_mul_of_simplexLinearizationFeasible hfeas).exists
  have hmul := (hw_eq s hs j t ht).1
  have hμ0 : 0 ≤ μ s := hfeas.1.1 s hs
  have hμ1 : μ s ≤ 1 := hfeas.1.2 ▸ Finset.single_le_sum (fun s' hs' ↦ hfeas.1.1 s' hs') hs
  have hx01 : 0 ≤ x j t ∧ x j t ≤ 1 := by
    rcases hfeas.2.1 j t ht with h0 | h1 <;> constructor <;> linarith
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- Concrete non-degenerate two-product witness (`I = 2`, `|S| = 2`, `P = {1, 2} × {1, 2}`)
inhabiting `SimplexLinearizationFeasible`, verifying `w s j t = μ s * x j t` and the four
McCormick envelope inequalities with strictly positive weights `μ = (1/3, 2/3)` at `p = (1, 2)`. -/
theorem mccormick_simplexLinearization_witness :
    ∃ (S : Finset (Fin 2)) (P : Fin 2 → Finset ℝ) (μ : Fin 2 → ℝ)
      (x : Fin 2 → ℝ → ℝ) (w : Fin 2 → Fin 2 → ℝ → ℝ),
      S.Nonempty ∧ (∀ i, (P i).Nonempty) ∧ (∀ s ∈ S, 0 < μ s) ∧
      SimplexLinearizationFeasible S P μ x w ∧
      w 0 0 1 = 1 / 3 ∧ w 1 1 2 = 2 / 3 ∧
      ∀ s ∈ S, ∀ j, ∀ t ∈ P j,
        w s j t = μ s * x j t ∧
        0 ≤ w s j t ∧ w s j t ≤ x j t ∧ w s j t ≤ μ s ∧ x j t + μ s - 1 ≤ w s j t := by
  let S : Finset (Fin 2) := Finset.univ
  let P : Fin 2 → Finset ℝ := fun _ ↦ {1, 2}
  let μ : Fin 2 → ℝ := ![1 / 3, 2 / 3]
  let p : Fin 2 → ℝ := ![1, 2]
  have hμ : S.IsSimplexWeightOn μ :=
    ⟨fun s _ ↦ by fin_cases s <;> norm_num [μ], by simp [S, μ]; norm_num⟩
  have hp : p ∈ cartesianPriceSet P :=
    mem_cartesianPriceSet_iff.mpr fun i ↦ by fin_cases i <;> simp [P, p]
  have hfeas := simplexLinearizationFeasible_of_mem hμ hp
  obtain ⟨_, ⟨_, _, hw_eq⟩, _⟩ := w_eq_mul_of_simplexLinearizationFeasible hfeas
  refine ⟨S, P, μ, priceIndicator p, simplexLinVar μ p,
    ⟨0, Finset.mem_univ 0⟩, fun _ ↦ ⟨1, by simp [P]⟩,
    fun s _ ↦ by fin_cases s <;> norm_num [μ],
    hfeas, by simp [simplexLinVar, p, μ], by simp [simplexLinVar, p, μ],
    fun s hs j t ht ↦ ⟨(hw_eq s hs j t ht).1,
      mccormick_of_simplexLinearizationFeasible hfeas hs j ht⟩⟩

end Linearization

/-! ### Section 5.2: Linear demand nominal MILP -/

section LinearMILP

/-- Mixed-integer linear objective for the linear-demand nominal pricing separation problem
(`prob:linear_MILP`) on `cartesianPriceSet P`. -/
def linearMILPObj {I : ℕ} (u : DemandParams I) (P : Fin I → Finset ℝ)
    (x : Fin I → ℝ → ℝ) (y : Fin I → Fin I → ℝ → ℝ → ℝ) : ℝ :=
  ∑ i : Fin I, ∑ t ∈ P i, u.alpha i * t * x i t -
    ∑ i : Fin I, ∑ t ∈ P i, t ^ 2 * u.beta i * x i t +
    ∑ i : Fin I, ∑ j ∈ Finset.univ.erase i, ∑ t₁ ∈ P i, ∑ t₂ ∈ P j,
      u.gamma i j * t₁ * t₂ * y i j t₁ t₂

/-- Definitional expansion of `linearMILPObj`. -/
lemma linearMILPObj_def {I : ℕ} (u : DemandParams I) (P : Fin I → Finset ℝ)
    (x : Fin I → ℝ → ℝ) (y : Fin I → Fin I → ℝ → ℝ → ℝ) :
    linearMILPObj u P x y =
      ∑ i : Fin I, ∑ t ∈ P i, u.alpha i * t * x i t -
        ∑ i : Fin I, ∑ t ∈ P i, t ^ 2 * u.beta i * x i t +
        ∑ i : Fin I, ∑ j ∈ Finset.univ.erase i, ∑ t₁ ∈ P i, ∑ t₂ ∈ P j,
          u.gamma i j * t₁ * t₂ * y i j t₁ t₂ := rfl

private lemma linearMILPObj_of_indicators {I : ℕ} (u : DemandParams I) (P : Fin I → Finset ℝ)
    {p : Fin I → ℝ} (hp : p ∈ cartesianPriceSet P) {x : Fin I → ℝ → ℝ}
    {y : Fin I → Fin I → ℝ → ℝ → ℝ}
    (hx : ∀ i, ∀ t ∈ P i, x i t = priceIndicator p i t)
    (hy : ∀ i j, i ≠ j → ∀ t₁ ∈ P i, ∀ t₂ ∈ P j, y i j t₁ t₂ = pairIndicator p i j t₁ t₂) :
    linearMILPObj u P x y = linearRevenue u p := by
  classical
  have hmem := mem_cartesianPriceSet_iff.mp hp
  have hx_ite : ∀ i, ∀ t ∈ P i,
      x i t = @ite ℝ (t = p i) (Classical.propDecidable _) 1 0 := fun i t ht ↦ by
    rw [hx i t ht, priceIndicator_def]
  have h1 : ∑ i : Fin I, ∑ t ∈ P i, u.alpha i * t * x i t = ∑ i : Fin I, u.alpha i * p i :=
    Finset.sum_congr rfl fun i _ ↦ by
      have hs := sum_mul_eq_of_eq_ite (P i) (hmem i) 1 (fun t ↦ u.alpha i * t) (hx_ite i)
      simpa [mul_assoc] using hs
  have h2 : ∑ i : Fin I, ∑ t ∈ P i, t ^ 2 * u.beta i * x i t =
      ∑ i : Fin I, p i ^ 2 * u.beta i :=
    Finset.sum_congr rfl fun i _ ↦ by
      have hs := sum_mul_eq_of_eq_ite (P i) (hmem i) 1 (fun t ↦ t ^ 2 * u.beta i) (hx_ite i)
      simpa using hs
  have h3 :
      ∑ i : Fin I, ∑ j ∈ Finset.univ.erase i, ∑ t₁ ∈ P i, ∑ t₂ ∈ P j,
        u.gamma i j * t₁ * t₂ * y i j t₁ t₂ =
      ∑ i : Fin I, ∑ j ∈ Finset.univ.erase i, u.gamma i j * p i * p j := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    rw [Finset.sum_eq_single (p i) (fun t₁ ht₁ hne₁ ↦ Finset.sum_eq_zero fun t₂ ht₂ ↦ by
        rw [hy i j hij t₁ ht₁ t₂ ht₂, pairIndicator_def, priceIndicator_of_ne p i hne₁, zero_mul,
          mul_zero]) (fun ha ↦ False.elim (ha (hmem i)))]
    have hw : ∀ t₂ ∈ P j,
        y i j (p i) t₂ = @ite ℝ (t₂ = p j) (Classical.propDecidable _) 1 0 := fun t₂ ht₂ ↦ by
      rw [hy i j hij (p i) (hmem i) t₂ ht₂, pairIndicator_def, priceIndicator_self, one_mul,
        priceIndicator_def]
    have hs := sum_mul_eq_of_eq_ite (P j) (hmem j) 1 (fun t₂ ↦ u.gamma i j * p i * t₂) hw
    simpa [mul_assoc] using hs
  rw [linearMILPObj_def, h1, h2, h3, linearRevenue_eq_sum]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  · congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Evaluating `linearMILPObj` at `(priceIndicator p, pairIndicator p)` recovers `linearRevenue u p`
for every `p ∈ cartesianPriceSet P`. -/
theorem linearMILPObj_of_mem {I : ℕ} (u : DemandParams I) {P : Fin I → Finset ℝ}
    {p : Fin I → ℝ} (hp : p ∈ cartesianPriceSet P) :
    linearMILPObj u P (priceIndicator p) (pairIndicator p) = linearRevenue u p :=
  linearMILPObj_of_indicators u P hp (fun _ _ _ ↦ rfl) (fun _ _ _ _ _ _ _ ↦ rfl)

/-- Any feasible `(x, y)` of `LinearSelectionFeasible P` matches `linearRevenue u p` at its
unique associated price vector `p ∈ cartesianPriceSet P`. -/
theorem linearMILPObj_eq_linearRevenue_of_feasible {I : ℕ} (u : DemandParams I)
    {P : Fin I → Finset ℝ} {x : Fin I → ℝ → ℝ} {y : Fin I → Fin I → ℝ → ℝ → ℝ}
    (hfeas : LinearSelectionFeasible P x y) :
    ∃! p, p ∈ cartesianPriceSet P ∧ linearMILPObj u P x y = linearRevenue u p ∧
      (∀ i, ∀ t ∈ P i, x i t = priceIndicator p i t) := by
  obtain ⟨p, ⟨hp_mem, hx_eq, hy_eq⟩, huniq⟩ := existsUnique_mem_of_linearSelectionFeasible hfeas
  refine ⟨p, ⟨hp_mem, linearMILPObj_of_indicators u P hp_mem hx_eq hy_eq, hx_eq⟩, ?_⟩
  rintro q ⟨hq_mem, _, hq_eq⟩
  ext i
  by_contra hne
  have hq_mem_i := mem_cartesianPriceSet_iff.mp hq_mem i
  have h1 := hx_eq i (q i) hq_mem_i
  have h2 := hq_eq i (q i) hq_mem_i
  rw [priceIndicator_of_ne p i hne] at h1
  rw [priceIndicator_self] at h2
  linarith

/-- Exact equivalence between nominal linear-demand revenue maximization on `cartesianPriceSet P`
and the linear MILP over `LinearSelectionFeasible P`. -/
theorem linearNominal_eq_milp {I : ℕ} (u : DemandParams I) {P : Fin I → Finset ℝ}
    (hP : ∀ i, (P i).Nonempty) :
    sSup ((fun p ↦ linearRevenue u p) '' (cartesianPriceSet P : Set (Fin I → ℝ))) =
      sSup {z : ℝ | ∃ x y, LinearSelectionFeasible P x y ∧ z = linearMILPObj u P x y} := by
  have hC_ne : (cartesianPriceSet P).Nonempty := cartesianPriceSet_nonempty_iff.mpr hP
  obtain ⟨pStar, hpStar, hmax⟩ := (cartesianPriceSet P).exists_mem_eq_sup' hC_ne (linearRevenue u)
  have hbdd : BddAbove ((fun p ↦ linearRevenue u p) '' (cartesianPriceSet P : Set (Fin I → ℝ))) :=
    ((cartesianPriceSet P).finite_toSet.image (linearRevenue u)).bddAbove
  have hsup_lhs :
      sSup ((fun p ↦ linearRevenue u p) '' (cartesianPriceSet P : Set (Fin I → ℝ))) =
        linearRevenue u pStar :=
    le_antisymm
      (csSup_le ((Finset.coe_nonempty.mpr hC_ne).image _)
        fun _ ⟨p, hp, h⟩ ↦ h ▸ hmax ▸ Finset.le_sup' (linearRevenue u) hp)
      (le_csSup hbdd ⟨pStar, hpStar, rfl⟩)
  have hne_rhs :
      ({z : ℝ | ∃ x y, LinearSelectionFeasible P x y ∧ z = linearMILPObj u P x y}).Nonempty :=
    ⟨linearRevenue u pStar, priceIndicator pStar, pairIndicator pStar,
      linearSelectionFeasible_of_mem hpStar, (linearMILPObj_of_mem u hpStar).symm⟩
  have hsup_rhs :
      sSup {z : ℝ | ∃ x y, LinearSelectionFeasible P x y ∧ z = linearMILPObj u P x y} =
        linearRevenue u pStar := by
    refine le_antisymm
      (csSup_le hne_rhs fun z ⟨x, y, hfeas, hz⟩ ↦ ?_)
      (le_csSup ⟨linearRevenue u pStar, fun z ⟨x, y, hfeas, hz⟩ ↦ ?_⟩
        ⟨priceIndicator pStar, pairIndicator pStar, linearSelectionFeasible_of_mem hpStar,
          (linearMILPObj_of_mem u hpStar).symm⟩)
    · obtain ⟨p, ⟨hp, hrev, _⟩, _⟩ := linearMILPObj_eq_linearRevenue_of_feasible u hfeas
      exact hz ▸ hrev ▸ hmax ▸ Finset.le_sup' (linearRevenue u) hp
    · obtain ⟨p, ⟨hp, hrev, _⟩, _⟩ := linearMILPObj_eq_linearRevenue_of_feasible u hfeas
      exact hz ▸ hrev ▸ hmax ▸ Finset.le_sup' (linearRevenue u) hp
  exact hsup_lhs.trans hsup_rhs.symm

/-- Concrete non-degenerate two-product (`I = 2`) positive witness for `linearNominal_eq_milp`:
on `P = {1, 2} × {1, 2}` and `u = (![7, 5], ![1, 1], !![0, 1/2; 1/2, 0])`, every price is strictly
positive, every linear demand is strictly positive on `cartesianPriceSet P`, and both the nominal
revenue maximum and the MILP supremum equal `20`. -/
theorem linearNominal_eq_milp_witness :
    let P : Fin 2 → Finset ℝ := fun _ ↦ {1, 2}
    let u : DemandParams 2 := ⟨![7, 5], ![1, 1], !![0, 1 / 2; 1 / 2, 0]⟩
    (∀ i, (P i).Nonempty) ∧
      (∀ i, ∀ t ∈ P i, 0 < t) ∧
      (∀ p ∈ cartesianPriceSet P, ∀ i, 0 < linearDemand u p i) ∧
      sSup ((fun p ↦ linearRevenue u p) '' (cartesianPriceSet P : Set (Fin 2 → ℝ))) = 20 ∧
      sSup {z : ℝ | ∃ x y, LinearSelectionFeasible P x y ∧ z = linearMILPObj u P x y} = 20 := by
  intro P u
  have herase0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have herase1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  have hP_ne : ∀ i, (P i).Nonempty := fun _ ↦ ⟨1, by simp [P]⟩
  have hP_pos : ∀ i, ∀ t ∈ P i, 0 < t := fun i t ht ↦ by
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> norm_num
  have hp_cases : ∀ p ∈ cartesianPriceSet P,
      (p 0 = 1 ∨ p 0 = 2) ∧ (p 1 = 1 ∨ p 1 = 2) := fun p hp ↦ by
    have h0 := mem_cartesianPriceSet_iff.mp hp 0
    have h1 := mem_cartesianPriceSet_iff.mp hp 1
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at h0 h1
    exact ⟨h0, h1⟩
  have hdem : ∀ p ∈ cartesianPriceSet P, ∀ i, 0 < linearDemand u p i := fun p hp i ↦ by
    obtain ⟨h0, h1⟩ := hp_cases p hp
    fin_cases i
    · change 0 < linearDemand u p 0
      simp only [linearDemand_def, herase0, Finset.sum_singleton, Fin.isValue, u]
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rw [h0, h1] <;> norm_num
    · change 0 < linearDemand u p 1
      simp only [linearDemand_def, herase1, Finset.sum_singleton, Fin.isValue, u]
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rw [h0, h1] <;> norm_num
  have hrev_le : ∀ p ∈ cartesianPriceSet P, linearRevenue u p ≤ 20 := fun p hp ↦ by
    obtain ⟨h0, h1⟩ := hp_cases p hp
    simp only [linearRevenue_def, revenue_def, Fin.sum_univ_two, linearDemand_def,
      herase0, herase1, Finset.sum_singleton, Fin.isValue, u]
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rw [h0, h1] <;> norm_num
  have hp22 : (![2, 2] : Fin 2 → ℝ) ∈ cartesianPriceSet P :=
    mem_cartesianPriceSet_iff.mpr fun i ↦ by fin_cases i <;> simp [P]
  have hrev22 : linearRevenue u ![2, 2] = 20 := by
    simp only [linearRevenue_def, revenue_def, Fin.sum_univ_two, linearDemand_def,
      herase0, herase1, Finset.sum_singleton, Fin.isValue, u, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  have hbdd :
      BddAbove ((fun p ↦ linearRevenue u p) '' (cartesianPriceSet P : Set (Fin 2 → ℝ))) :=
    ((cartesianPriceSet P).finite_toSet.image (linearRevenue u)).bddAbove
  have hsup :
      sSup ((fun p ↦ linearRevenue u p) '' (cartesianPriceSet P : Set (Fin 2 → ℝ))) = 20 :=
    le_antisymm
      (csSup_le ((Finset.coe_nonempty.mpr (cartesianPriceSet_nonempty_iff.mpr hP_ne)).image _)
        fun _ ⟨p, hp, h⟩ ↦ h ▸ hrev_le p hp)
      (hrev22 ▸ le_csSup hbdd ⟨![2, 2], hp22, rfl⟩)
  exact ⟨hP_ne, hP_pos, hdem, hsup, (linearNominal_eq_milp u hP_ne).symm.trans hsup⟩

end LinearMILP

end Papers.arxiv_2306_09659
