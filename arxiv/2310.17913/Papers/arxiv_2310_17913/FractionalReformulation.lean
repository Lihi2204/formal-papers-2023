module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md Isfakul Anam, Tuyen Vu, "An Advanced
   Fuel Efficiency Optimization Model with Fractional Programming", arXiv:2310.17913,
   https://arxiv.org/abs/2310.17913. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Fractional.HyperbolicCut
public import Papers.arxiv_2310_17913.NetworkModel
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Konno–Kuno–Yajima Fractional Programming Reformulation of Fuel Consumption

Formalizes Section 2.2 (Equations (16)–(21)) of Md Isfakul
Anam and Tuyen Vu, *An Advanced Fuel Efficiency Optimization Model with Fractional Programming*
(`arXiv:2310.17913`).

## Main declarations

- `Papers.arxiv_2310_17913.sumOfRatiosObj`: general sum-of-ratios objective
  $H(x) = \sum_i A_i(x) / B_i(x)$ (Equation (17)).
- `Papers.arxiv_2310_17913.IsHyperbolicMultiplier`: strict positivity and hyperbolic constraint
  $\zeta_i > 0$, $\beta_i > 0$, $\zeta_i \beta_i \ge 1$ (Equations (20)–(21)).
- `Papers.arxiv_2310_17913.ratioAuxObjective`: Konno–Kuno–Yajima quadratic auxiliary objective
  $\frac{1}{2} \sum_i (\zeta_i A_i(x)^2 + \beta_i (1 / B_i(x))^2)$ (repaired Equation (18)).
- `Papers.arxiv_2310_17913.sumOfRatiosObj_le_ratioAuxObjective`: majorization
  $H(x) \le F(x, \zeta, \beta)$ for all hyperbolic-feasible $(\zeta, \beta)$.
- `Papers.arxiv_2310_17913.ratioAuxObjective_optRatio_eq`: exactness of `ratioAuxObjective` at
  the closed-form multipliers $\zeta_i = 1 / (A_i(x) B_i(x))$ and $\beta_i = A_i(x) B_i(x)$.
- `Papers.arxiv_2310_17913.isMinOn_sumOfRatiosObj_of_isMinOn_ratioAuxObjective` and
  `Papers.arxiv_2310_17913.isMinOn_ratioAuxObjective_of_isMinOn_sumOfRatiosObj`: global
  optimality equivalence between `ratioAuxObjective` and `sumOfRatiosObj` over $A_i(x) \ge 0$
  (requiring strict positivity only at $x^*$ for the original-to-auxiliary transfer).
- `Papers.arxiv_2310_17913.sInf_ratioAuxObjective_eq_sumOfRatiosObj`: infimal equivalence over
  $\zeta_i \beta_i \ge 1, (\zeta, \beta) > 0$ when $A_i(x) \ge 0$ (accommodating $A_i(x) = 0$
  via $\varepsilon$-perturbation as $\varepsilon \to 0^+$).
- `Papers.arxiv_2310_17913.fuelAuxObjective`: multi-period fuel consumption auxiliary objective
  (repaired Equation (19)).
- `Papers.arxiv_2310_17913.fuelConsumption_le_fuelAuxObjective`,
  `Papers.arxiv_2310_17913.fuelAuxObjective_optRatio_eq`,
  `Papers.arxiv_2310_17913.isMinOn_fuelConsumption_of_isMinOn_fuelAuxObjective`, and
  `Papers.arxiv_2310_17913.isMinOn_fuelAuxObjective_of_isMinOn_fuelConsumption`: majorization,
  exactness, and global optimality equivalence for the AC-OPF + ESS fuel objective.
- `Papers.arxiv_2310_17913.convexOn_fuelAuxObjective_genActive`: convexity of `fuelAuxObjective`
  with respect to generator real power $P_{i,g}^t \ge 0$ (on $\{\eta_{i,g}(P_{i,g}^t) > 0\}$) for
  fixed nonnegative multipliers when $a_i \le 0$.

## Source correspondence

Corresponds to `main.tex` Section 2.2, Equations (16)–(21).

## Formalization Notes

In Equation (18), the denominator term is written as
$\beta_i (B_i(x))^2$ instead of $\beta_i (1 / B_i(x))^2$ required by substituting
$g_i(x) = 1 / B_i(x)$ into Equation (16); similarly, Equation (19) writes
$\beta_i \eta_{i,g}^2$ instead of $\beta_i (1 / \eta_{i,g})^2$ and omits the overall fuel density
factor $1 / \alpha$ present in Equation (1). `ratioAuxObjective` and `fuelAuxObjective` use the
reciprocal denominators $(1 / B_i(x))^2$ and $(1 / \eta_{i,g})^2$ and include $1 / \alpha$ so that
majorization and global optimality equivalence hold.
-/

public section

namespace Papers.arxiv_2310_17913

open PaperLib

/-! ### 1. General sum-of-ratios and Konno–Kuno–Yajima auxiliary reformulation -/

/-- General sum-of-ratios objective $H(x) = \sum_{i} A_i(x) / B_i(x)$. -/
@[expose] noncomputable def sumOfRatiosObj {α ι : Type*} [Fintype ι]
    (A B : α → ι → ℝ) (x : α) : ℝ :=
  ∑ i, A x i / B x i

lemma sumOfRatiosObj_def {α ι : Type*} [Fintype ι] (A B : α → ι → ℝ) :
    sumOfRatiosObj A B = fun x ↦ ∑ i, A x i / B x i := rfl

@[simp, grind =]
lemma sumOfRatiosObj_apply {α ι : Type*} [Fintype ι] (A B : α → ι → ℝ) (x : α) :
    sumOfRatiosObj A B x = ∑ i, A x i / B x i := rfl

/-- Nonnegativity of `sumOfRatiosObj` when every numerator is nonnegative and every denominator is
positive. -/
theorem sumOfRatiosObj_nonneg {α ι : Type*} [Fintype ι] (A B : α → ι → ℝ) (x : α)
    (hA : ∀ i, 0 ≤ A x i) (hB : ∀ i, 0 < B x i) : 0 ≤ sumOfRatiosObj A B x := by
  rw [sumOfRatiosObj_apply]
  exact Finset.sum_nonneg fun i _ ↦ div_nonneg (hA i) (hB i).le

/-- Hyperbolic multiplier feasibility predicate requiring `0 < ζ i`, `0 < β i`, and
`1 ≤ ζ i * β i` for every component `i`. -/
@[expose] def IsHyperbolicMultiplier {ι : Type*} (ζ β : ι → ℝ) : Prop :=
  ∀ i, 0 < ζ i ∧ 0 < β i ∧ 1 ≤ ζ i * β i

lemma isHyperbolicMultiplier_def {ι : Type*} (ζ β : ι → ℝ) :
    IsHyperbolicMultiplier ζ β = (∀ i, 0 < ζ i ∧ 0 < β i ∧ 1 ≤ ζ i * β i) := rfl

@[simp, grind =]
lemma isHyperbolicMultiplier_iff {ι : Type*} {ζ β : ι → ℝ} :
    IsHyperbolicMultiplier ζ β ↔ ∀ i, 0 < ζ i ∧ 0 < β i ∧ 1 ≤ ζ i * β i := .rfl

lemma IsHyperbolicMultiplier.zeta_pos {ι : Type*} {ζ β : ι → ℝ}
    (h : IsHyperbolicMultiplier ζ β) (i : ι) : 0 < ζ i := (h i).1

lemma IsHyperbolicMultiplier.beta_pos {ι : Type*} {ζ β : ι → ℝ}
    (h : IsHyperbolicMultiplier ζ β) (i : ι) : 0 < β i := (h i).2.1

lemma IsHyperbolicMultiplier.one_le_mul {ι : Type*} {ζ β : ι → ℝ}
    (h : IsHyperbolicMultiplier ζ β) (i : ι) : 1 ≤ ζ i * β i := (h i).2.2

/-- Closed-form ratio multipliers `(optRatioZeta (a i) (b i), optRatioBeta (a i) (b i))` satisfy
`IsHyperbolicMultiplier` whenever `0 < a i` and `0 < b i` for all `i`. -/
theorem isHyperbolicMultiplier_optRatio {ι : Type*} {a b : ι → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    IsHyperbolicMultiplier (fun i ↦ Optimization.optRatioZeta (a i) (b i))
      (fun i ↦ Optimization.optRatioBeta (a i) (b i)) := fun i ↦
  ⟨Optimization.optRatioZeta_pos (ha i) (hb i),
    Optimization.optRatioBeta_pos (ha i) (hb i),
    (Optimization.optRatioZeta_mul_optRatioBeta (ha i).ne' (hb i).ne').ge⟩

/-- Konno–Kuno–Yajima quadratic auxiliary objective
`F(x, ζ, β) = (1 / 2) * ∑ i, (ζ i * (A x i) ^ 2 + β i * (1 / B x i) ^ 2)` for the sum-of-ratios
problem `∑ i, A x i / B x i`. -/
@[expose] noncomputable def ratioAuxObjective {α ι : Type*} [Fintype ι]
    (A B : α → ι → ℝ) (x : α) (ζ β : ι → ℝ) : ℝ :=
  Optimization.hyperbolicAuxObj (A x) (fun i ↦ 1 / B x i) ζ β

lemma ratioAuxObjective_def {α ι : Type*} [Fintype ι] (A B : α → ι → ℝ) :
    ratioAuxObjective A B = fun x ζ β ↦
      Optimization.hyperbolicAuxObj (A x) (fun i ↦ 1 / B x i) ζ β := rfl

@[simp, grind =]
lemma ratioAuxObjective_apply {α ι : Type*} [Fintype ι]
    (A B : α → ι → ℝ) (x : α) (ζ β : ι → ℝ) :
    ratioAuxObjective A B x ζ β =
      Optimization.hyperbolicAuxObj (A x) (fun i ↦ 1 / B x i) ζ β := rfl

/-- Nonnegativity of `ratioAuxObjective` when all multipliers are nonnegative. -/
theorem ratioAuxObjective_nonneg {α ι : Type*} [Fintype ι]
    (A B : α → ι → ℝ) (x : α) {ζ β : ι → ℝ} (hζ : ∀ i, 0 ≤ ζ i) (hβ : ∀ i, 0 ≤ β i) :
    0 ≤ ratioAuxObjective A B x ζ β :=
  Optimization.hyperbolicAuxObj_nonneg (A x) (fun i ↦ 1 / B x i) hζ hβ

/-- **Global majorization**: for any hyperbolic-feasible multipliers `(ζ, β)`, `ratioAuxObjective`
upper-bounds `sumOfRatiosObj`. -/
theorem sumOfRatiosObj_le_ratioAuxObjective {α ι : Type*} [Fintype ι]
    (A B : α → ι → ℝ) (x : α) {ζ β : ι → ℝ} (hmult : IsHyperbolicMultiplier ζ β) :
    sumOfRatiosObj A B x ≤ ratioAuxObjective A B x ζ β := by
  rw [sumOfRatiosObj_apply, ratioAuxObjective_apply, Optimization.hyperbolicAuxObj_apply]
  exact Finset.sum_le_sum fun i _ ↦
    Optimization.div_le_hyperbolicAuxTerm_one_div (A x i) (B x i)
      (hmult.zeta_pos i).le (hmult.beta_pos i).le (hmult.one_le_mul i)

/-- **Exactness at closed-form ratio multipliers**: when `0 < A x i` and `0 < B x i` for all `i`,
evaluating `ratioAuxObjective` at `(optRatioZeta, optRatioBeta)` yields a hyperbolic-feasible
multiplier pair whose auxiliary objective equals `sumOfRatiosObj A B x`. -/
theorem ratioAuxObjective_optRatio_eq {α ι : Type*} [Fintype ι]
    (A B : α → ι → ℝ) (x : α) (hA : ∀ i, 0 < A x i) (hB : ∀ i, 0 < B x i) :
    IsHyperbolicMultiplier (fun i ↦ Optimization.optRatioZeta (A x i) (B x i))
        (fun i ↦ Optimization.optRatioBeta (A x i) (B x i)) ∧
      ratioAuxObjective A B x (fun i ↦ Optimization.optRatioZeta (A x i) (B x i))
        (fun i ↦ Optimization.optRatioBeta (A x i) (B x i)) = sumOfRatiosObj A B x :=
  ⟨isHyperbolicMultiplier_optRatio hA hB,
    Optimization.hyperbolicAuxObj_optRatio_self
      (fun i ↦ (hA i).ne') (fun i ↦ (hB i).ne')⟩

/-- Scalar $\varepsilon$-perturbation bound for `Optimization.hyperbolicAuxTerm` when `0 ≤ a`,
`0 < b`, and `0 < ε`. -/
private lemma hyperbolicAuxTerm_eps_le {a b ε : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hε : 0 < ε) :
    Optimization.hyperbolicAuxTerm a (1 / b) (1 / ((a + ε) * b)) ((a + ε) * b) ≤
      a / b + ε * (1 / (2 * b)) := by
  have hden : 0 < a + ε := add_pos_of_nonneg_of_pos ha hε
  have hid :
      Optimization.hyperbolicAuxTerm a (1 / b) (1 / ((a + ε) * b)) ((a + ε) * b) - a / b =
        ε ^ 2 / (2 * (a + ε) * b) := by
    rw [Optimization.hyperbolicAuxTerm_apply]
    field_simp [hb.ne', hden.ne']
    ring
  have hdiv_le : ε ^ 2 / (2 * (a + ε) * b) ≤ ε ^ 2 / (2 * ε * b) :=
    div_le_div_of_nonneg_left (sq_nonneg ε) (by positivity) (by nlinarith)
  have hsimp : ε ^ 2 / (2 * ε * b) = ε * (1 / (2 * b)) := by
    field_simp [hε.ne', hb.ne']
  linarith

/-- **Infimal equivalence allowing zero numerators**: when `0 ≤ A x i` and `0 < B x i` for all
`i` (allowing $A_i(x) = 0$ where the exact minimizer degenerates to $\zeta_i = 0$), the infimum of
`ratioAuxObjective A B x ζ β` over all `IsHyperbolicMultiplier ζ β` equals `sumOfRatiosObj A B x`,
witnessed by $\zeta_{\varepsilon, i} = 1 / ((A_i(x) + \varepsilon) B_i(x))$ and
$\beta_{\varepsilon, i} = (A_i(x) + \varepsilon) B_i(x)$ as $\varepsilon \to 0^+$. -/
theorem sInf_ratioAuxObjective_eq_sumOfRatiosObj {α ι : Type*} [Fintype ι]
    (A B : α → ι → ℝ) (x : α) (hA : ∀ i, 0 ≤ A x i) (hB : ∀ i, 0 < B x i) :
    sInf ((fun p : (ι → ℝ) × (ι → ℝ) ↦ ratioAuxObjective A B x p.1 p.2) ''
      {p | IsHyperbolicMultiplier p.1 p.2}) = sumOfRatiosObj A B x := by
  let S : Set ℝ :=
    (fun p : (ι → ℝ) × (ι → ℝ) ↦ ratioAuxObjective A B x p.1 p.2) ''
      {p | IsHyperbolicMultiplier p.1 p.2}
  have hne : S.Nonempty :=
    ⟨ratioAuxObjective A B x (fun _ ↦ 1) (fun _ ↦ 1),
      ⟨((fun _ ↦ 1), (fun _ ↦ 1)), fun _ ↦ ⟨zero_lt_one, zero_lt_one, (mul_one (1 : ℝ)).ge⟩, rfl⟩⟩
  have hlb : sumOfRatiosObj A B x ≤ sInf S := by
    refine le_csInf hne ?_
    rintro _ ⟨p, hp, rfl⟩
    exact sumOfRatiosObj_le_ratioAuxObjective A B x hp
  have hbdd : BddBelow S := ⟨sumOfRatiosObj A B x, by
    rintro _ ⟨p, hp, rfl⟩
    exact sumOfRatiosObj_le_ratioAuxObjective A B x hp⟩
  have hub : sInf S ≤ sumOfRatiosObj A B x := by
    by_contra hlt
    push Not at hlt
    let δ : ℝ := (sInf S - sumOfRatiosObj A B x) / 2
    have hδ_def : δ = (sInf S - sumOfRatiosObj A B x) / 2 := rfl
    have hδ : 0 < δ := by linarith
    let C : ℝ := ∑ i : ι, 1 / (2 * B x i)
    have hC : 0 ≤ C := Finset.sum_nonneg fun i _ ↦ one_div_nonneg.mpr (by linarith [hB i])
    let ε : ℝ := min 1 (δ / (C + 1))
    have hε : 0 < ε := lt_min zero_lt_one (div_pos hδ (by linarith))
    have hε_le : ε ≤ δ / (C + 1) := min_le_right _ _
    have hεC_le : ε * C ≤ δ := by
      have h1 : ε * (C + 1) ≤ δ := (le_div_iff₀ (by linarith)).mp hε_le
      nlinarith
    let ζε : ι → ℝ := fun i ↦ 1 / ((A x i + ε) * B x i)
    let βε : ι → ℝ := fun i ↦ (A x i + ε) * B x i
    have hmultε : IsHyperbolicMultiplier ζε βε := by
      intro i
      have hpos : 0 < (A x i + ε) * B x i :=
        mul_pos (add_pos_of_nonneg_of_pos (hA i) hε) (hB i)
      refine ⟨one_div_pos.mpr hpos, hpos, ?_⟩
      dsimp only [ζε, βε]
      rw [one_div_mul_cancel hpos.ne']
    have hval_le : ratioAuxObjective A B x ζε βε ≤ sumOfRatiosObj A B x + δ := by
      rw [ratioAuxObjective_apply, Optimization.hyperbolicAuxObj_apply, sumOfRatiosObj_apply]
      have hsum :
          ∑ i : ι, Optimization.hyperbolicAuxTerm (A x i) (1 / B x i) (ζε i) (βε i) ≤
            ∑ i : ι, (A x i / B x i + ε * (1 / (2 * B x i))) :=
        Finset.sum_le_sum fun i _ ↦ hyperbolicAuxTerm_eps_le (hA i) (hB i) hε
      rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
      linarith
    have hsInf_le : sInf S ≤ ratioAuxObjective A B x ζε βε :=
      csInf_le hbdd ⟨(ζε, βε), hmultε, rfl⟩
    linarith
  exact le_antisymm hub hlb

/-- **Global optimality equivalence (auxiliary-to-original)**: if `(xStar, ζStar, βStar)` minimizes
`ratioAuxObjective` over `{p | p.1 ∈ X ∧ IsHyperbolicMultiplier p.2.1 p.2.2}` where `A` is
nonnegative and `B` is strictly positive on `X`, then `xStar` globally minimizes
`sumOfRatiosObj A B` on `X` and the optimal objective values coincide. -/
theorem isMinOn_sumOfRatiosObj_of_isMinOn_ratioAuxObjective {α ι : Type*} [Fintype ι]
    (A B : α → ι → ℝ) (X : Set α) (xStar : α) (ζStar βStar : ι → ℝ)
    (hxStar : xStar ∈ X) (hmultStar : IsHyperbolicMultiplier ζStar βStar)
    (hnonneg : ∀ x ∈ X, ∀ i, 0 ≤ A x i ∧ 0 < B x i)
    (hmin : IsMinOn (fun p : α × (ι → ℝ) × (ι → ℝ) ↦ ratioAuxObjective A B p.1 p.2.1 p.2.2)
      {p | p.1 ∈ X ∧ IsHyperbolicMultiplier p.2.1 p.2.2} (xStar, ζStar, βStar)) :
    IsMinOn (sumOfRatiosObj A B) X xStar ∧
      sumOfRatiosObj A B xStar = ratioAuxObjective A B xStar ζStar βStar := by
  have hle_star : sumOfRatiosObj A B xStar ≤ ratioAuxObjective A B xStar ζStar βStar :=
    sumOfRatiosObj_le_ratioAuxObjective A B xStar hmultStar
  have hopt_le : ∀ x ∈ X, ratioAuxObjective A B xStar ζStar βStar ≤ sumOfRatiosObj A B x := by
    intro x hx
    rw [← sInf_ratioAuxObjective_eq_sumOfRatiosObj A B x
      (fun i ↦ (hnonneg x hx i).1) (fun i ↦ (hnonneg x hx i).2)]
    refine le_csInf ?_ ?_
    · exact ⟨ratioAuxObjective A B x (fun _ ↦ 1) (fun _ ↦ 1),
        ⟨((fun _ ↦ 1), (fun _ ↦ 1)), fun _ ↦ ⟨zero_lt_one, zero_lt_one, (mul_one (1 : ℝ)).ge⟩,
          rfl⟩⟩
    · rintro _ ⟨p, hp, rfl⟩
      have hp' : IsHyperbolicMultiplier p.1 p.2 := hp
      exact hmin (a := (x, p.1, p.2)) ⟨hx, hp'⟩
  exact ⟨fun x hx ↦ hle_star.trans (hopt_le x hx),
    le_antisymm hle_star (hopt_le xStar hxStar)⟩

/-- **Global optimality equivalence (original-to-auxiliary)**: if `xStar ∈ X` globally minimizes
`sumOfRatiosObj A B` on `X` and `A`, `B` are strictly positive at `xStar`, then pairing `xStar`
with its closed-form ratio multipliers globally minimizes `ratioAuxObjective`. -/
theorem isMinOn_ratioAuxObjective_of_isMinOn_sumOfRatiosObj {α ι : Type*} [Fintype ι]
    (A B : α → ι → ℝ) (X : Set α) (xStar : α) (hxStar : xStar ∈ X)
    (hposStar : ∀ i, 0 < A xStar i ∧ 0 < B xStar i)
    (hmin : IsMinOn (sumOfRatiosObj A B) X xStar) :
    IsMinOn (fun p : α × (ι → ℝ) × (ι → ℝ) ↦ ratioAuxObjective A B p.1 p.2.1 p.2.2)
      {p | p.1 ∈ X ∧ IsHyperbolicMultiplier p.2.1 p.2.2}
      (xStar, fun i ↦ Optimization.optRatioZeta (A xStar i) (B xStar i),
        fun i ↦ Optimization.optRatioBeta (A xStar i) (B xStar i)) := by
  have _ := hxStar
  rintro ⟨x, ζ, β⟩ ⟨hx, hmult⟩
  obtain ⟨_, heqStar⟩ := ratioAuxObjective_optRatio_eq A B xStar
    (fun i ↦ (hposStar i).1) (fun i ↦ (hposStar i).2)
  change ratioAuxObjective A B xStar _ _ ≤ ratioAuxObjective A B x ζ β
  rw [heqStar]
  exact (hmin hx).trans (sumOfRatiosObj_le_ratioAuxObjective A B x hmult)

/-! ### 2. Multi-period fuel consumption auxiliary reformulation -/

/-- Repaired multi-period fuel consumption auxiliary objective for the AC-OPF + ESS model,
replacing each instantaneous fuel-rate ratio $P_{i,g}^t / \eta_{i,g}(P_{i,g}^t)$ in
`fuelConsumption` by its hyperbolic quadratic surrogate. -/
@[expose] noncomputable def fuelAuxObjective {nB nG nS horizon : ℕ}
    (grid : PowerGrid nB nG nS horizon) (d : AcDispatch nB nG nS horizon)
    (ζ β : Fin (horizon + 1) → Fin nG → ℝ) : ℝ :=
  (1 / grid.fuelDensity) *
    ∑ t : Fin (horizon + 1), ∑ i : Fin nG,
      Optimization.hyperbolicAuxTerm (d.genActive t i)
        (1 / (grid.generators i).efficiency (d.genActive t i)) (ζ t i) (β t i) * grid.timeStep

lemma fuelAuxObjective_def {nB nG nS horizon : ℕ}
    (grid : PowerGrid nB nG nS horizon) (d : AcDispatch nB nG nS horizon)
    (ζ β : Fin (horizon + 1) → Fin nG → ℝ) :
    fuelAuxObjective grid d ζ β =
      (1 / grid.fuelDensity) *
        ∑ t : Fin (horizon + 1), ∑ i : Fin nG,
          Optimization.hyperbolicAuxTerm (d.genActive t i)
            (1 / (grid.generators i).efficiency (d.genActive t i)) (ζ t i) (β t i) *
            grid.timeStep := rfl

@[simp, grind =]
lemma fuelAuxObjective_apply {nB nG nS horizon : ℕ}
    (grid : PowerGrid nB nG nS horizon) (d : AcDispatch nB nG nS horizon)
    (ζ β : Fin (horizon + 1) → Fin nG → ℝ) :
    fuelAuxObjective grid d ζ β =
      (1 / grid.fuelDensity) *
        ∑ t : Fin (horizon + 1), ∑ i : Fin nG,
          Optimization.hyperbolicAuxTerm (d.genActive t i)
            (1 / (grid.generators i).efficiency (d.genActive t i)) (ζ t i) (β t i) *
            grid.timeStep := rfl

/-- Nonnegativity of `fuelAuxObjective` when $\alpha > 0$, $\Delta t \ge 0$, and all multipliers
are nonnegative. -/
theorem fuelAuxObjective_nonneg {nB nG nS horizon : ℕ}
    (grid : PowerGrid nB nG nS horizon) (d : AcDispatch nB nG nS horizon)
    {ζ β : Fin (horizon + 1) → Fin nG → ℝ}
    (hα : 0 < grid.fuelDensity) (hdt : 0 ≤ grid.timeStep)
    (hζ : ∀ t i, 0 ≤ ζ t i) (hβ : ∀ t i, 0 ≤ β t i) :
    0 ≤ fuelAuxObjective grid d ζ β := by
  rw [fuelAuxObjective_apply grid d]
  refine mul_nonneg (one_div_nonneg.mpr hα.le) (Finset.sum_nonneg fun t _ ↦ ?_)
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (Optimization.hyperbolicAuxTerm_nonneg _ _ (hζ t i) (hβ t i)) hdt

/-- Expresses `fuelConsumption` as `(grid.timeStep / grid.fuelDensity)` times `sumOfRatiosObj`
indexed over `Fin (horizon + 1) × Fin nG`. -/
theorem fuelConsumption_eq_mul_sumOfRatiosObj {nB nG nS horizon : ℕ}
    (grid : PowerGrid nB nG nS horizon) (d : AcDispatch nB nG nS horizon) :
    fuelConsumption grid d =
      (grid.timeStep / grid.fuelDensity) *
        sumOfRatiosObj
          (fun d' : AcDispatch nB nG nS horizon ↦ fun k : Fin (horizon + 1) × Fin nG ↦
            d'.genActive k.1 k.2)
          (fun d' : AcDispatch nB nG nS horizon ↦ fun k : Fin (horizon + 1) × Fin nG ↦
            (grid.generators k.2).efficiency (d'.genActive k.1 k.2)) d := by
  rw [fuelConsumption_def grid d, sumOfRatiosObj_apply, Fintype.sum_prod_type]
  simp only [GeneratorUnit.fuelRateRatio_apply, ← Finset.sum_mul]
  ring

/-- Expresses `fuelAuxObjective` as `(grid.timeStep / grid.fuelDensity)` times
`ratioAuxObjective` indexed over `Fin (horizon + 1) × Fin nG`. -/
theorem fuelAuxObjective_eq_mul_ratioAuxObjective {nB nG nS horizon : ℕ}
    (grid : PowerGrid nB nG nS horizon) (d : AcDispatch nB nG nS horizon)
    (ζ β : Fin (horizon + 1) → Fin nG → ℝ) :
    fuelAuxObjective grid d ζ β =
      (grid.timeStep / grid.fuelDensity) *
        ratioAuxObjective
          (fun d' : AcDispatch nB nG nS horizon ↦ fun k : Fin (horizon + 1) × Fin nG ↦
            d'.genActive k.1 k.2)
          (fun d' : AcDispatch nB nG nS horizon ↦ fun k : Fin (horizon + 1) × Fin nG ↦
            (grid.generators k.2).efficiency (d'.genActive k.1 k.2))
          d (Function.uncurry ζ) (Function.uncurry β) := by
  rw [fuelAuxObjective_apply grid d, ratioAuxObjective_apply, Optimization.hyperbolicAuxObj_apply,
    Fintype.sum_prod_type]
  simp only [Function.uncurry_apply_pair, ← Finset.sum_mul]
  ring

/-- **Fuel objective majorization**: for $\alpha > 0$, $\Delta t \ge 0$, and hyperbolic-feasible
multipliers $\zeta_i^t > 0, \beta_i^t > 0, \zeta_i^t \beta_i^t \ge 1$, `fuelAuxObjective`
upper-bounds `fuelConsumption`. -/
theorem fuelConsumption_le_fuelAuxObjective {nB nG nS horizon : ℕ}
    (grid : PowerGrid nB nG nS horizon) (d : AcDispatch nB nG nS horizon)
    {ζ β : Fin (horizon + 1) → Fin nG → ℝ}
    (hα : 0 < grid.fuelDensity) (hdt : 0 ≤ grid.timeStep)
    (hmult : ∀ t i, 0 < ζ t i ∧ 0 < β t i ∧ 1 ≤ ζ t i * β t i) :
    fuelConsumption grid d ≤ fuelAuxObjective grid d ζ β := by
  rw [fuelConsumption_eq_mul_sumOfRatiosObj, fuelAuxObjective_eq_mul_ratioAuxObjective]
  have hmult' : IsHyperbolicMultiplier (Function.uncurry ζ) (Function.uncurry β) :=
    fun ⟨t, i⟩ ↦ hmult t i
  exact mul_le_mul_of_nonneg_left
    (sumOfRatiosObj_le_ratioAuxObjective _ _ d hmult') (div_nonneg hdt hα.le)

/-- **Exactness of `fuelAuxObjective` at closed-form ratio multipliers**: whenever
$P_{i,g}^t > 0$ and $\eta_{i,g}(P_{i,g}^t) > 0$, evaluating `fuelAuxObjective` at
$\zeta_i^t = 1 / (P_{i,g}^t \eta_{i,g}(P_{i,g}^t))$ and
$\beta_i^t = P_{i,g}^t \eta_{i,g}(P_{i,g}^t)$ satisfies all hyperbolic multiplier constraints
and recovers `fuelConsumption grid d` identically. -/
theorem fuelAuxObjective_optRatio_eq {nB nG nS horizon : ℕ}
    (grid : PowerGrid nB nG nS horizon) (d : AcDispatch nB nG nS horizon)
    (hP : ∀ t i, 0 < d.genActive t i)
    (heff : ∀ t i, 0 < (grid.generators i).efficiency (d.genActive t i)) :
    (∀ t i,
        0 < Optimization.optRatioZeta (d.genActive t i)
              ((grid.generators i).efficiency (d.genActive t i)) ∧
        0 < Optimization.optRatioBeta (d.genActive t i)
              ((grid.generators i).efficiency (d.genActive t i)) ∧
        1 ≤ Optimization.optRatioZeta (d.genActive t i)
              ((grid.generators i).efficiency (d.genActive t i)) *
            Optimization.optRatioBeta (d.genActive t i)
              ((grid.generators i).efficiency (d.genActive t i))) ∧
      fuelAuxObjective grid d
        (fun t i ↦ Optimization.optRatioZeta (d.genActive t i)
          ((grid.generators i).efficiency (d.genActive t i)))
        (fun t i ↦ Optimization.optRatioBeta (d.genActive t i)
          ((grid.generators i).efficiency (d.genActive t i))) =
        fuelConsumption grid d := by
  obtain ⟨hmult, heq⟩ := ratioAuxObjective_optRatio_eq
    (fun d' : AcDispatch nB nG nS horizon ↦ fun k : Fin (horizon + 1) × Fin nG ↦
      d'.genActive k.1 k.2)
    (fun d' : AcDispatch nB nG nS horizon ↦ fun k : Fin (horizon + 1) × Fin nG ↦
      (grid.generators k.2).efficiency (d'.genActive k.1 k.2))
    d (fun ⟨t, i⟩ ↦ hP t i) (fun ⟨t, i⟩ ↦ heff t i)
  refine ⟨fun t i ↦ hmult (t, i), ?_⟩
  rw [fuelAuxObjective_eq_mul_ratioAuxObjective, fuelConsumption_eq_mul_sumOfRatiosObj]
  exact congrArg ((grid.timeStep / grid.fuelDensity) * ·) heq

/-- **Global optimality equivalence for multi-period fuel minimization (auxiliary-to-original)**:
if `(dStar, ζStar, βStar)` minimizes `fuelAuxObjective` over feasible dispatches `X` (where
$P_{i,g}^t \ge 0$ and $\eta_{i,g}(P_{i,g}^t) > 0$) and hyperbolic multipliers, then `dStar`
globally minimizes `fuelConsumption grid` on `X` with equal objective value. -/
theorem isMinOn_fuelConsumption_of_isMinOn_fuelAuxObjective {nB nG nS horizon : ℕ}
    (grid : PowerGrid nB nG nS horizon) (X : Set (AcDispatch nB nG nS horizon))
    (dStar : AcDispatch nB nG nS horizon) (ζStar βStar : Fin (horizon + 1) → Fin nG → ℝ)
    (hα : 0 < grid.fuelDensity) (hdt : 0 ≤ grid.timeStep)
    (hdStar : dStar ∈ X)
    (hmultStar : ∀ t i, 0 < ζStar t i ∧ 0 < βStar t i ∧ 1 ≤ ζStar t i * βStar t i)
    (hnonneg : ∀ d ∈ X, ∀ t i,
      0 ≤ d.genActive t i ∧ 0 < (grid.generators i).efficiency (d.genActive t i))
    (hmin : IsMinOn
      (fun p : AcDispatch nB nG nS horizon × (Fin (horizon + 1) → Fin nG → ℝ) ×
          (Fin (horizon + 1) → Fin nG → ℝ) ↦ fuelAuxObjective grid p.1 p.2.1 p.2.2)
      {p | p.1 ∈ X ∧ ∀ t i, 0 < p.2.1 t i ∧ 0 < p.2.2 t i ∧ 1 ≤ p.2.1 t i * p.2.2 t i}
      (dStar, ζStar, βStar)) :
    IsMinOn (fuelConsumption grid) X dStar ∧
      fuelConsumption grid dStar = fuelAuxObjective grid dStar ζStar βStar := by
  have hle_star : fuelConsumption grid dStar ≤ fuelAuxObjective grid dStar ζStar βStar :=
    fuelConsumption_le_fuelAuxObjective grid dStar hα hdt hmultStar
  have hopt_le : ∀ d ∈ X, fuelAuxObjective grid dStar ζStar βStar ≤ fuelConsumption grid d := by
    intro d hd
    let A : AcDispatch nB nG nS horizon → Fin (horizon + 1) × Fin nG → ℝ :=
      fun d' k ↦ d'.genActive k.1 k.2
    let B : AcDispatch nB nG nS horizon → Fin (horizon + 1) × Fin nG → ℝ :=
      fun d' k ↦ (grid.generators k.2).efficiency (d'.genActive k.1 k.2)
    rw [fuelAuxObjective_eq_mul_ratioAuxObjective, fuelConsumption_eq_mul_sumOfRatiosObj]
    rcases eq_or_lt_of_le hdt with hdt0 | hdtpos
    · simp [← hdt0]
    · have hc : 0 < grid.timeStep / grid.fuelDensity := div_pos hdtpos hα
      refine mul_le_mul_of_nonneg_left ?_ hc.le
      change ratioAuxObjective A B dStar (Function.uncurry ζStar) (Function.uncurry βStar) ≤
        sumOfRatiosObj A B d
      rw [← sInf_ratioAuxObjective_eq_sumOfRatiosObj A B d
        (fun ⟨t, i⟩ ↦ (hnonneg d hd t i).1) (fun ⟨t, i⟩ ↦ (hnonneg d hd t i).2)]
      refine le_csInf ?_ ?_
      · exact ⟨ratioAuxObjective A B d (fun _ ↦ 1) (fun _ ↦ 1),
          ⟨((fun _ ↦ 1), (fun _ ↦ 1)), fun _ ↦ ⟨zero_lt_one, zero_lt_one, (mul_one (1 : ℝ)).ge⟩,
            rfl⟩⟩
      · rintro _ ⟨p, hp, rfl⟩
        have hp' : IsHyperbolicMultiplier p.1 p.2 := hp
        have hstep :
            fuelAuxObjective grid dStar ζStar βStar ≤
              fuelAuxObjective grid d (Function.curry p.1) (Function.curry p.2) :=
          hmin (a := (d, Function.curry p.1, Function.curry p.2)) ⟨hd, fun t i ↦ hp' (t, i)⟩
        have hlhs :
            fuelAuxObjective grid dStar ζStar βStar =
              (grid.timeStep / grid.fuelDensity) *
                ratioAuxObjective A B dStar (Function.uncurry ζStar) (Function.uncurry βStar) :=
          fuelAuxObjective_eq_mul_ratioAuxObjective grid dStar ζStar βStar
        have hrhs :
            fuelAuxObjective grid d (Function.curry p.1) (Function.curry p.2) =
              (grid.timeStep / grid.fuelDensity) * ratioAuxObjective A B d p.1 p.2 := by
          rw [fuelAuxObjective_eq_mul_ratioAuxObjective]
          rfl
        rw [hlhs, hrhs] at hstep
        exact (mul_le_mul_iff_right₀ hc).mp hstep
  exact ⟨fun d hd ↦ hle_star.trans (hopt_le d hd),
    le_antisymm hle_star (hopt_le dStar hdStar)⟩

/-- **Global optimality equivalence for multi-period fuel minimization (original-to-auxiliary)**:
if `dStar ∈ X` globally minimizes `fuelConsumption grid` on `X` and `dStar` has strictly positive
active generation and efficiency at every `(t, i)`, then pairing `dStar` with its closed-form
ratio multipliers globally minimizes `fuelAuxObjective`. -/
theorem isMinOn_fuelAuxObjective_of_isMinOn_fuelConsumption {nB nG nS horizon : ℕ}
    (grid : PowerGrid nB nG nS horizon) (X : Set (AcDispatch nB nG nS horizon))
    (dStar : AcDispatch nB nG nS horizon)
    (hα : 0 < grid.fuelDensity) (hdt : 0 ≤ grid.timeStep)
    (hdStar : dStar ∈ X)
    (hposStar : ∀ t i,
      0 < dStar.genActive t i ∧ 0 < (grid.generators i).efficiency (dStar.genActive t i))
    (hmin : IsMinOn (fuelConsumption grid) X dStar) :
    IsMinOn
      (fun p : AcDispatch nB nG nS horizon × (Fin (horizon + 1) → Fin nG → ℝ) ×
          (Fin (horizon + 1) → Fin nG → ℝ) ↦ fuelAuxObjective grid p.1 p.2.1 p.2.2)
      {p | p.1 ∈ X ∧ ∀ t i, 0 < p.2.1 t i ∧ 0 < p.2.2 t i ∧ 1 ≤ p.2.1 t i * p.2.2 t i}
      (dStar,
        fun t i ↦ Optimization.optRatioZeta (dStar.genActive t i)
          ((grid.generators i).efficiency (dStar.genActive t i)),
        fun t i ↦ Optimization.optRatioBeta (dStar.genActive t i)
          ((grid.generators i).efficiency (dStar.genActive t i))) := by
  have _ := hdStar
  rintro ⟨d, ζ, β⟩ ⟨hd, hmult⟩
  obtain ⟨_, heqStar⟩ := fuelAuxObjective_optRatio_eq grid dStar
    (fun t i ↦ (hposStar t i).1) (fun t i ↦ (hposStar t i).2)
  change fuelAuxObjective grid dStar _ _ ≤ fuelAuxObjective grid d ζ β
  rw [heqStar]
  exact (hmin hd).trans (fuelConsumption_le_fuelAuxObjective grid d hα hdt hmult)

/-- Specialization of `isMinOn_fuelConsumption_of_isMinOn_fuelAuxObjective` to the full AC-OPF +
ESS feasible dispatch set `{d | IsAcFeasible grid d}`. -/
theorem isMinOn_fuelConsumption_acFeasible_of_isMinOn_fuelAuxObjective {nB nG nS horizon : ℕ}
    (grid : PowerGrid nB nG nS horizon)
    (dStar : AcDispatch nB nG nS horizon) (ζStar βStar : Fin (horizon + 1) → Fin nG → ℝ)
    (hα : 0 < grid.fuelDensity) (hdt : 0 ≤ grid.timeStep)
    (hdStar : IsAcFeasible grid dStar)
    (hmultStar : ∀ t i, 0 < ζStar t i ∧ 0 < βStar t i ∧ 1 ≤ ζStar t i * βStar t i)
    (hnonneg : ∀ d, IsAcFeasible grid d → ∀ t i,
      0 ≤ d.genActive t i ∧ 0 < (grid.generators i).efficiency (d.genActive t i))
    (hmin : IsMinOn
      (fun p : AcDispatch nB nG nS horizon × (Fin (horizon + 1) → Fin nG → ℝ) ×
          (Fin (horizon + 1) → Fin nG → ℝ) ↦ fuelAuxObjective grid p.1 p.2.1 p.2.2)
      {p | IsAcFeasible grid p.1 ∧
        ∀ t i, 0 < p.2.1 t i ∧ 0 < p.2.2 t i ∧ 1 ≤ p.2.1 t i * p.2.2 t i}
      (dStar, ζStar, βStar)) :
    IsMinOn (fuelConsumption grid) {d | IsAcFeasible grid d} dStar ∧
      fuelConsumption grid dStar = fuelAuxObjective grid dStar ζStar βStar :=
  isMinOn_fuelConsumption_of_isMinOn_fuelAuxObjective grid {d | IsAcFeasible grid d}
    dStar ζStar βStar hα hdt hdStar hmultStar (fun d hd ↦ hnonneg d hd) hmin

/-! ### 3. Convexity of the fuel auxiliary objective in generator active power -/

/-- Convexity of `u ↦ 1 / u ^ 2` on the positive open ray `Set.Ioi (0 : ℝ)`. -/
theorem convexOn_one_div_sq_Ioi : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun u : ℝ ↦ 1 / u ^ 2) := by
  refine ⟨convex_Ioi 0, fun u hu v hv a b ha hb hab ↦ ?_⟩
  rw [Set.mem_Ioi] at hu hv
  simp only [smul_eq_mul]
  have hw : 0 < a * u + b * v := by
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1
      linarith
    · nlinarith
  simp only [mul_one_div]
  rw [div_add_div _ _ (sq_pos_of_pos hu).ne' (sq_pos_of_pos hv).ne',
    div_le_div_iff₀ (sq_pos_of_pos hw) (mul_pos (sq_pos_of_pos hu) (sq_pos_of_pos hv))]
  have hsub : b = 1 - a := by linarith
  subst hsub
  have hid :
      (a * v ^ 2 + (1 - a) * u ^ 2) * (a * u + (1 - a) * v) ^ 2 - u ^ 2 * v ^ 2 =
        a * (1 - a) * (u - v) ^ 2 *
          (a * u * (u + 2 * v) + (1 - a) * v * (2 * u + v)) := by
    ring
  have hnonneg :
      0 ≤ a * (1 - a) * (u - v) ^ 2 *
        (a * u * (u + 2 * v) + (1 - a) * v * (2 * u + v)) := by
    have ha1 : 0 ≤ 1 - a := sub_nonneg.mpr (by linarith)
    positivity
  linarith

/-- Convexity of `p ↦ Optimization.hyperbolicAuxTerm p (1 / g.efficiency p) ζ₀ β₀` on
`{p : ℝ | 0 ≤ p ∧ 0 < g.efficiency p}` whenever `g.coeffA ≤ 0`, `0 ≤ ζ₀`, and `0 ≤ β₀`. -/
theorem convexOn_hyperbolicAuxTerm_one_div_efficiency (g : GeneratorUnit)
    (ha : g.coeffA ≤ 0) {ζ₀ β₀ : ℝ} (hζ₀ : 0 ≤ ζ₀) (hβ₀ : 0 ≤ β₀) :
    ConvexOn ℝ {p : ℝ | 0 ≤ p ∧ 0 < g.efficiency p}
      (fun p ↦ Optimization.hyperbolicAuxTerm p (1 / g.efficiency p) ζ₀ β₀) := by
  have hconv_dom : Convex ℝ {p : ℝ | 0 ≤ p ∧ 0 < g.efficiency p} := by
    rintro x ⟨hx0, hxeff⟩ y ⟨hy0, hyeff⟩ a b ha' hb' hab
    refine ⟨add_nonneg (mul_nonneg ha' hx0) (mul_nonneg hb' hy0), ?_⟩
    have hconc := (concaveOn_generatorEfficiency g ha convex_univ).2
      (Set.mem_univ x) (Set.mem_univ y) ha' hb' hab
    simp only [smul_eq_mul] at hconc
    have hpos_comb : 0 < a * g.efficiency x + b * g.efficiency y := by
      rcases eq_or_lt_of_le ha' with rfl | ha''
      · have hb1 : b = 1 := by linarith
        subst hb1
        linarith
      · nlinarith
    exact lt_of_lt_of_le hpos_comb hconc
  refine ⟨hconv_dom, fun x hx y hy a b ha' hb' hab ↦ ?_⟩
  simp only [smul_eq_mul, Optimization.hyperbolicAuxTerm_apply, one_div_pow]
  have hconc := (concaveOn_generatorEfficiency g ha convex_univ).2
    (Set.mem_univ x) (Set.mem_univ y) ha' hb' hab
  simp only [smul_eq_mul] at hconc
  have hw_pos : 0 < a * g.efficiency x + b * g.efficiency y := by
    rcases eq_or_lt_of_le ha' with rfl | ha''
    · have hb1 : b = 1 := by linarith
      subst hb1
      linarith [hy.2]
    · nlinarith [hx.2, hy.2]
  have hmono :
      1 / (g.efficiency (a * x + b * y)) ^ 2 ≤
        1 / (a * g.efficiency x + b * g.efficiency y) ^ 2 :=
    one_div_le_one_div_of_le (sq_pos_of_pos hw_pos) (sq_le_sq.mpr (by
      rw [abs_of_pos hw_pos, abs_of_pos (lt_of_lt_of_le hw_pos hconc)]
      exact hconc))
  have hinv_conv := convexOn_one_div_sq_Ioi.2 hx.2 hy.2 ha' hb' hab
  simp only [smul_eq_mul] at hinv_conv
  have hsq_conv : (a * x + b * y) ^ 2 ≤ a * x ^ 2 + b * y ^ 2 := by
    have hb_eq : b = 1 - a := by linarith
    subst hb_eq
    have hid : a * x ^ 2 + (1 - a) * y ^ 2 - (a * x + (1 - a) * y) ^ 2 =
        a * (1 - a) * (x - y) ^ 2 := by ring
    have hnn : 0 ≤ a * (1 - a) * (x - y) ^ 2 := by
      have ha1 : 0 ≤ 1 - a := sub_nonneg.mpr (by linarith)
      positivity
    linarith
  have hinv_le :
      1 / (g.efficiency (a * x + b * y)) ^ 2 ≤
        a * (1 / (g.efficiency x) ^ 2) + b * (1 / (g.efficiency y) ^ 2) :=
    hmono.trans hinv_conv
  have hterm1 : (1 / 2 : ℝ) * ζ₀ * (a * x + b * y) ^ 2 ≤
      (1 / 2 : ℝ) * ζ₀ * (a * x ^ 2 + b * y ^ 2) :=
    mul_le_mul_of_nonneg_left hsq_conv (by positivity)
  have hterm2 : (1 / 2 : ℝ) * β₀ * (1 / (g.efficiency (a * x + b * y)) ^ 2) ≤
      (1 / 2 : ℝ) * β₀ * (a * (1 / (g.efficiency x) ^ 2) + b * (1 / (g.efficiency y) ^ 2)) :=
    mul_le_mul_of_nonneg_left hinv_le (by positivity)
  linarith

/-- **Convexity of `fuelAuxObjective` in generator real power schedules**: for fixed nonnegative
multipliers `(ζ, β)`, $\alpha > 0$, $\Delta t \ge 0$, and concave generator efficiency curves
($a_i \le 0$), `P ↦ fuelAuxObjective grid { d with genActive := P } ζ β` is convex on the set of
nonnegative schedules `P` with strictly positive generator efficiency
$\eta_{i,g}(P_{i,g}^t) > 0$. -/
theorem convexOn_fuelAuxObjective_genActive {nB nG nS horizon : ℕ}
    (grid : PowerGrid nB nG nS horizon) (d : AcDispatch nB nG nS horizon)
    {ζ β : Fin (horizon + 1) → Fin nG → ℝ}
    (hα : 0 < grid.fuelDensity) (hdt : 0 ≤ grid.timeStep)
    (ha : ∀ i, (grid.generators i).coeffA ≤ 0)
    (hζ : ∀ t i, 0 ≤ ζ t i) (hβ : ∀ t i, 0 ≤ β t i) :
    ConvexOn ℝ
      {P : Fin (horizon + 1) → Fin nG → ℝ |
        ∀ t i, 0 ≤ P t i ∧ 0 < (grid.generators i).efficiency (P t i)}
      (fun P ↦ fuelAuxObjective grid { d with genActive := P } ζ β) := by
  have hdom :
      Convex ℝ {P : Fin (horizon + 1) → Fin nG → ℝ |
        ∀ t i, 0 ≤ P t i ∧ 0 < (grid.generators i).efficiency (P t i)} := by
    intro P₁ hP₁ P₂ hP₂ a b ha' hb' hab t i
    exact ((convexOn_hyperbolicAuxTerm_one_div_efficiency (grid.generators i) (ha i)
      (hζ t i) (hβ t i)).1 (hP₁ t i) (hP₂ t i) ha' hb' hab)
  refine ⟨hdom, fun P₁ hP₁ P₂ hP₂ a b ha' hb' hab ↦ ?_⟩
  simp only [fuelAuxObjective_apply, smul_eq_mul, Pi.add_apply, Pi.smul_apply]
  have hsum :
      ∑ t : Fin (horizon + 1), ∑ i : Fin nG,
        Optimization.hyperbolicAuxTerm (a * P₁ t i + b * P₂ t i)
          (1 / (grid.generators i).efficiency (a * P₁ t i + b * P₂ t i)) (ζ t i) (β t i) *
          grid.timeStep ≤
      ∑ t : Fin (horizon + 1), ∑ i : Fin nG,
        (a * (Optimization.hyperbolicAuxTerm (P₁ t i)
            (1 / (grid.generators i).efficiency (P₁ t i)) (ζ t i) (β t i) * grid.timeStep) +
          b * (Optimization.hyperbolicAuxTerm (P₂ t i)
            (1 / (grid.generators i).efficiency (P₂ t i)) (ζ t i) (β t i) * grid.timeStep)) := by
    refine Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
    have hterm := (convexOn_hyperbolicAuxTerm_one_div_efficiency (grid.generators i) (ha i)
      (hζ t i) (hβ t i)).2 (hP₁ t i) (hP₂ t i) ha' hb' hab
    simp only [smul_eq_mul] at hterm
    calc
      Optimization.hyperbolicAuxTerm (a * P₁ t i + b * P₂ t i)
          (1 / (grid.generators i).efficiency (a * P₁ t i + b * P₂ t i)) (ζ t i) (β t i) *
          grid.timeStep
        ≤ (a * Optimization.hyperbolicAuxTerm (P₁ t i)
            (1 / (grid.generators i).efficiency (P₁ t i)) (ζ t i) (β t i) +
          b * Optimization.hyperbolicAuxTerm (P₂ t i)
            (1 / (grid.generators i).efficiency (P₂ t i)) (ζ t i) (β t i)) * grid.timeStep :=
          mul_le_mul_of_nonneg_right hterm hdt
      _ = a * (Optimization.hyperbolicAuxTerm (P₁ t i)
            (1 / (grid.generators i).efficiency (P₁ t i)) (ζ t i) (β t i) * grid.timeStep) +
          b * (Optimization.hyperbolicAuxTerm (P₂ t i)
            (1 / (grid.generators i).efficiency (P₂ t i)) (ζ t i) (β t i) * grid.timeStep) := by
          ring
  have hsum_eq :
      ∑ t : Fin (horizon + 1), ∑ i : Fin nG,
        (a * (Optimization.hyperbolicAuxTerm (P₁ t i)
            (1 / (grid.generators i).efficiency (P₁ t i)) (ζ t i) (β t i) * grid.timeStep) +
          b * (Optimization.hyperbolicAuxTerm (P₂ t i)
            (1 / (grid.generators i).efficiency (P₂ t i)) (ζ t i) (β t i) * grid.timeStep)) =
      a * (∑ t : Fin (horizon + 1), ∑ i : Fin nG,
        Optimization.hyperbolicAuxTerm (P₁ t i)
          (1 / (grid.generators i).efficiency (P₁ t i)) (ζ t i) (β t i) * grid.timeStep) +
      b * (∑ t : Fin (horizon + 1), ∑ i : Fin nG,
        Optimization.hyperbolicAuxTerm (P₂ t i)
          (1 / (grid.generators i).efficiency (P₂ t i)) (ζ t i) (β t i) * grid.timeStep) := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum_eq] at hsum
  calc
    (1 / grid.fuelDensity) *
        ∑ t : Fin (horizon + 1), ∑ i : Fin nG,
          Optimization.hyperbolicAuxTerm (a * P₁ t i + b * P₂ t i)
            (1 / (grid.generators i).efficiency (a * P₁ t i + b * P₂ t i)) (ζ t i) (β t i) *
            grid.timeStep
      ≤ (1 / grid.fuelDensity) *
          (a * (∑ t : Fin (horizon + 1), ∑ i : Fin nG,
              Optimization.hyperbolicAuxTerm (P₁ t i)
                (1 / (grid.generators i).efficiency (P₁ t i)) (ζ t i) (β t i) * grid.timeStep) +
            b * (∑ t : Fin (horizon + 1), ∑ i : Fin nG,
              Optimization.hyperbolicAuxTerm (P₂ t i)
                (1 / (grid.generators i).efficiency (P₂ t i)) (ζ t i) (β t i) * grid.timeStep)) :=
        mul_le_mul_of_nonneg_left hsum (one_div_nonneg.mpr hα.le)
    _ = a * ((1 / grid.fuelDensity) *
          ∑ t : Fin (horizon + 1), ∑ i : Fin nG,
            Optimization.hyperbolicAuxTerm (P₁ t i)
              (1 / (grid.generators i).efficiency (P₁ t i)) (ζ t i) (β t i) * grid.timeStep) +
        b * ((1 / grid.fuelDensity) *
          ∑ t : Fin (horizon + 1), ∑ i : Fin nG,
            Optimization.hyperbolicAuxTerm (P₂ t i)
              (1 / (grid.generators i).efficiency (P₂ t i)) (ζ t i) (β t i) * grid.timeStep) := by
        ring

/-! ### 4. Concrete AC-OPF + ESS reformulation witness -/

/-- **Non-vacuity witness for the fractional reformulation**: there exists an AC-feasible 2-bus,
2-generator, 1-ESS, 2-period dispatch together with strictly positive hyperbolic multipliers
$(\zeta, \beta)$ satisfying $\zeta_i^t \beta_i^t \ge 1$ such that `fuelAuxObjective` recovers
the strictly positive total fuel consumption identically. -/
theorem fuelAuxObjective_exact_witness :
    ∃ (grid : PowerGrid 2 2 1 1) (d : AcDispatch 2 2 1 1)
      (ζ β : Fin 2 → Fin 2 → ℝ),
      0 < grid.fuelDensity ∧ 0 < grid.timeStep ∧ IsAcFeasible grid d ∧
        (∀ t i, 0 < ζ t i ∧ 0 < β t i ∧ 1 ≤ ζ t i * β t i) ∧
        fuelAuxObjective grid d ζ β = fuelConsumption grid d ∧
        0 < fuelConsumption grid d := by
  let gUnit : GeneratorUnit :=
    { basePower := 10, coeffA := -1 / 10, coeffB := 3 / 10, coeffC := 1 / 5,
      minActive := 0, maxActive := 10, minReactive := -5, maxReactive := 5,
      downRamp := 5, upRamp := 5 }
  let sUnit : StorageUnit :=
    { capacity := 10, maxCharge := 5, maxDischarge := 5, efficiency := 1,
      minSoc := 1 / 5, maxSoc := 4 / 5 }
  let grid : PowerGrid 2 2 1 1 :=
    { conductance := fun _ _ ↦ 0,
      susceptance := fun _ _ ↦ 0,
      lineActiveLimit := fun _ _ ↦ 10,
      lineReactiveLimit := fun _ _ ↦ 10,
      minVoltage := fun _ ↦ 9 / 10,
      maxVoltage := fun _ ↦ 11 / 10,
      minAngle := fun _ ↦ -1,
      maxAngle := fun _ ↦ 1,
      generators := fun _ ↦ gUnit,
      genBus := fun i ↦ i,
      storages := fun _ ↦ sUnit,
      essBus := fun _ ↦ 0,
      initialEnergy := fun _ ↦ 5,
      activeLoad := fun t i ↦ if i = 0 then (if t = 0 then 2 else 4) else 3,
      reactiveLoad := fun _ _ ↦ 0,
      fuelDensity := 1,
      timeStep := 1 }
  let d : AcDispatch 2 2 1 1 :=
    { genActive := fun _ _ ↦ 3,
      genReactive := fun _ _ ↦ 0,
      voltage := fun _ _ ↦ 1,
      angle := fun _ _ ↦ 0,
      essEnergy := fun t _ ↦ if t = 0 then 6 else 5,
      essPower := fun t _ ↦ if t = 0 then -1 else 1 }
  have hP : ∀ t i, 0 < d.genActive t i := fun _ _ ↦ by norm_num [d]
  have heff : ∀ t i, 0 < (grid.generators i).efficiency (d.genActive t i) :=
    fun _ _ ↦ by simp [grid, d, gUnit]; norm_num
  obtain ⟨hmult, heq⟩ := fuelAuxObjective_optRatio_eq grid d hP heff
  have hcard0 : (Finset.univ.filter (fun g : Fin 2 ↦ g = 0)).card = 1 := by decide
  have hcard1 : (Finset.univ.filter (fun g : Fin 2 ↦ g = 1)).card = 1 := by decide
  refine ⟨grid, d,
    (fun t i ↦ Optimization.optRatioZeta (d.genActive t i)
      ((grid.generators i).efficiency (d.genActive t i))),
    (fun t i ↦ Optimization.optRatioBeta (d.genActive t i)
      ((grid.generators i).efficiency (d.genActive t i))),
    by norm_num [grid], by norm_num [grid], ?_, hmult, heq, ?_⟩
  · have hActInj : ∀ t i, acActiveInjection grid d t i = 0 :=
      fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [grid]
    have hReactInj : ∀ t i, acReactiveInjection grid d t i = 0 :=
      fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [grid]
    have hBranchAct : ∀ t i k, acBranchActiveFlow grid d t i k = 0 :=
      fun _ _ _ ↦ by change _ - _ = 0; simp [grid]
    have hBranchReact : ∀ t i k, acBranchReactiveFlow grid d t i k = 0 :=
      fun _ _ _ ↦ by change _ + _ = 0; simp [grid]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t i
      rw [hActInj]
      fin_cases t <;> fin_cases i <;>
        simp [grid, d, hcard0, hcard1] <;> norm_num
    · intro t i
      rw [hReactInj]
      fin_cases t <;> fin_cases i <;> simp [grid, d]
    · intro t g
      fin_cases t <;> fin_cases g <;> simp [grid, d, gUnit] <;> norm_num
    · intro t g
      fin_cases t <;> fin_cases g <;> simp [grid, d, gUnit]
    · intro t i
      fin_cases t <;> fin_cases i <;> simp [grid, d] <;> norm_num
    · intro t i
      fin_cases t <;> fin_cases i <;> simp [grid, d]
    · intro t i k
      rw [hBranchAct]
      simp [grid]
    · intro t i k
      rw [hBranchReact]
      simp [grid]
    · intro t ht g
      have ht0 : t = 0 := by omega
      subst ht0
      fin_cases g <;> simp [grid, d, gUnit]
    · intro s
      fin_cases s
      simp [grid, d]
      norm_num
    · intro t ht s
      have ht0 : t = 0 := by omega
      subst ht0
      fin_cases s
      simp [grid, d]
      norm_num
    · intro t s
      fin_cases t <;> fin_cases s <;> simp [grid, d, sUnit] <;> norm_num
    · intro s
      fin_cases s
      simp [d]
    · intro t s
      fin_cases t <;> fin_cases s <;> simp [grid, d, sUnit] <;> norm_num
  · rw [fuelConsumption_def]
    simp [grid, d, gUnit]
    norm_num

end Papers.arxiv_2310_17913
