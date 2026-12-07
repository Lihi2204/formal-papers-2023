module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Friedrich Pillichshammer, "The
   BMO-discrepancy suffers from the curse of dimensionality", arXiv:2301.06853,
   https://arxiv.org/abs/2301.06853v3, DOI: https://doi.org/10.1016/j.jco.2023.101739. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_06853.ExtremeDomination
public import Papers.arxiv_2301_06853.ExtremeMonteCarlo

/-!
# Curse of Dimensionality and Roth Lower Bounds for BMO-Discrepancy

Main results on the inverse $\mathrm{BMO}$-discrepancy $N_{\mathrm{BMO}}(\varepsilon, d)$, the
curse of dimensionality and failure of multivariate tractability for $\mathrm{BMO}$-discrepancy,
Roth-type lower bounds for normalized extreme $L_2$-, star $L_2$-, and $\mathrm{BMO}$-
discrepancies, and a concrete planar regular-grid witness, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2301_06853.discAttainmentSet_bmoDiscrepancy_nonempty`,
  `Papers.arxiv_2301_06853.initialDiscrepancy_bmoDiscrepancy_eq_normL2ExtremeDiscrepancy`,
  `Papers.arxiv_2301_06853.nthMinimalDiscrepancy_normL2ExtremeDiscrepancy_le_bmoDiscrepancy`,
  `Papers.arxiv_2301_06853.discAttainmentSet_bmoDiscrepancy_subset_normL2ExtremeDiscrepancy`,
  `Papers.arxiv_2301_06853.inverseL2ExtremeDiscrepancy_le_inverseBMODiscrepancy`:
  nonemptiness of the $\mathrm{BMO}$-discrepancy attainment set, equality of initial discrepancies
  $\|\Delta_\emptyset\|_{\mathrm{BMO}} = L_{2, 0}^{\mathrm{extr}}(\emptyset)$, comparison of $N$-th
  minimal discrepancies and attainment sets, and the inverse-discrepancy inequality
  $N_{L_2^{\mathrm{extr}}}(\varepsilon, d) \le N_{\mathrm{BMO}}(\varepsilon, d)$.
* `Papers.arxiv_2301_06853.four_thirds_pow_mul_le_inverseBMODiscrepancy`,
  `Papers.arxiv_2301_06853.suffersCurseOfDimensionality_bmoDiscrepancy`,
  `Papers.arxiv_2301_06853.not_isTractable_bmoDiscrepancy`,
  `Papers.arxiv_2301_06853.not_isWeaklyTractable_bmoDiscrepancy`,
  `Papers.arxiv_2301_06853.not_isPolynomiallyTractable_bmoDiscrepancy`:
  exponential lower bound $(4 / 3)^d (1 - \varepsilon^2) \le N_{\mathrm{BMO}}(\varepsilon, d)$, the
  curse of dimensionality for $\mathrm{BMO}$-discrepancy, and refutation of tractability, weak
  tractability, and polynomial tractability.
* `Papers.arxiv_2301_06853.roth_lower_bound_normL2ExtremeDiscrepancy`,
  `Papers.arxiv_2301_06853.roth_lower_bound_normL2StarDiscrepancy`,
  `Papers.arxiv_2301_06853.roth_lower_bound_bmoDiscrepancy`,
  `Papers.arxiv_2301_06853.roth_lower_bound_nthMinimalDiscrepancy_bmoDiscrepancy`:
  Roth-type lower bounds $c_d (1 + \log N)^{(d - 1) / 2} / N$ for normalized extreme
  $L_2$-discrepancy, normalized star $L_2$-discrepancy, $\mathrm{BMO}$-discrepancy on $[0, 1)^d$,
  and the $N$-th minimal $\mathrm{BMO}$-discrepancy.
* `Papers.arxiv_2301_06853.bmoDiscrepancy_planar_grid_witness`:
  concrete non-degenerate planar grid witness ($d = 2$, $\varepsilon = 1 / 2$, $\Gamma_{2, 2}$).

## Source correspondence

* `main.tex` (`arXiv:2301.06853v3`), lines 170–172
  and lines 216–223:
  - Attainment, initial-discrepancy equality, and inverse-discrepancy comparison (lines 217–221):
    `discAttainmentSet_bmoDiscrepancy_nonempty`,
    `initialDiscrepancy_bmoDiscrepancy_eq_normL2ExtremeDiscrepancy`,
    `nthMinimalDiscrepancy_normL2ExtremeDiscrepancy_le_bmoDiscrepancy`,
    `discAttainmentSet_bmoDiscrepancy_subset_normL2ExtremeDiscrepancy`,
    `inverseL2ExtremeDiscrepancy_le_inverseBMODiscrepancy`.
  - Exponential inverse-discrepancy lower bound, curse of dimensionality, and tractability
    negations (, lines 109–116, 170–172, 216–223):
    `four_thirds_pow_mul_le_inverseBMODiscrepancy`,
    `suffersCurseOfDimensionality_bmoDiscrepancy`,
    `not_isTractable_bmoDiscrepancy`,
    `not_isWeaklyTractable_bmoDiscrepancy`,
    `not_isPolynomiallyTractable_bmoDiscrepancy`,
    `bmoDiscrepancy_planar_grid_witness`.
* `main.tex` (`arXiv:2301.06853v3`), lines 225–227:
  - Roth-type lower bounds for extreme $L_2$-discrepancy, star $L_2$-discrepancy, and
    $\mathrm{BMO}$-discrepancy:
    `roth_lower_bound_normL2ExtremeDiscrepancy`,
    `Papers.arxiv_2301_06853.roth_lower_bound_normL2StarDiscrepancy`,
    `roth_lower_bound_bmoDiscrepancy`,
    `roth_lower_bound_nthMinimalDiscrepancy_bmoDiscrepancy`.

## Formalization notes

* Intermediate proof-step notes are recorded in `Papers/arxiv_2301_06853/README.md`
  (`## Formalization Notes`), with supporting formalizations in `TractabilityBounds` and
  `ExtremeMonteCarlo`. In particular, line 222 of `main.tex`
  (`arXiv:2301.06853v3`) writes $N_{L_2^{\mathrm{extr}}}(\varepsilon, d) \ge (9 / 4)^d
  (1 - \varepsilon^2)$ as an intermediate step in deducing the bound
  $N_{\mathrm{BMO}}(\varepsilon, d) \ge (4 / 3)^d (1 - \varepsilon^2)$ stated on line 171. For the
  ordered extreme $L_2$-discrepancy defined on lines 91–93, the sharp Warnock lower bound has base
  $4 / 3$ (`TractabilityBounds`: `four_thirds_pow_mul_le_inverseL2ExtremeDiscrepancy`), while base
  $9 / 4$ is exceeded by the Monte Carlo bound at $d = 12, \varepsilon = 3 / 4$
  (`ExtremeMonteCarlo`: `not_forall_nine_fourths_pow_mul_le_inverseL2ExtremeDiscrepancy`).
  Combining `four_thirds_pow_mul_le_inverseL2ExtremeDiscrepancy` with
  `inverseL2ExtremeDiscrepancy_le_inverseBMODiscrepancy` establishes the exact $(4 / 3)^d
  (1 - \varepsilon^2)$ bound of line 171 (`four_thirds_pow_mul_le_inverseBMODiscrepancy`) and the
  curse of dimensionality (`suffersCurseOfDimensionality_bmoDiscrepancy`) unchanged.
-/

public section

namespace Papers.arxiv_2301_06853

open MeasureTheory PaperLib.MeasureTheory NumberTheory.Discrepancy

/-! ### 1. Attainment-Set Nonemptiness and Inverse-Discrepancy Comparison -/

/-- Nonemptiness of the attainment set of $\mathrm{BMO}$-discrepancy for every $\varepsilon > 0$
and $d \in \mathbb{N}$. -/
theorem discAttainmentSet_bmoDiscrepancy_nonempty {ε : ℝ} {d : ℕ} (hε : 0 < ε) :
    (discAttainmentSet bmoDiscrepancy ε d).Nonempty :=
  discAttainmentSet_nonempty_of_le_mul_normLinfStarDiscrepancy zero_le_one
    (fun P _ ↦ bmoDiscrepancy_nonneg P)
    (fun P _ ↦ by rw [one_mul]; exact bmoDiscrepancy_le_normLinfStarDiscrepancy P)
    (by rw [initialDiscrepancy_bmoDiscrepancy]; positivity) hε

/-- The initial $\mathrm{BMO}$-discrepancy and the initial normalized extreme $L_2$-discrepancy
coincide in every dimension $d \in \mathbb{N}$:
$\|\Delta_\emptyset\|_{\mathrm{BMO}} = L_{2, 0}^{\mathrm{extr}}(\emptyset)$. -/
theorem initialDiscrepancy_bmoDiscrepancy_eq_normL2ExtremeDiscrepancy (d : ℕ) :
    initialDiscrepancy bmoDiscrepancy d = initialDiscrepancy normL2ExtremeDiscrepancy d := by
  rw [initialDiscrepancy_bmoDiscrepancy, initialDiscrepancy_normL2ExtremeDiscrepancy]

/-- Comparison of $N$-th minimal discrepancies: for all $N, d \in \mathbb{N}$,
$\mathrm{disc}_{L_2^{\mathrm{extr}}}(N, d) \le \mathrm{disc}_{\mathrm{BMO}}(N, d)$. -/
theorem nthMinimalDiscrepancy_normL2ExtremeDiscrepancy_le_bmoDiscrepancy (N d : ℕ) :
    nthMinimalDiscrepancy normL2ExtremeDiscrepancy N d ≤
      nthMinimalDiscrepancy bmoDiscrepancy N d := by
  refine (le_nthMinimalDiscrepancy_iff fun P _ ↦ bmoDiscrepancy_nonneg P).mpr fun P hP ↦ ?_
  exact (nthMinimalDiscrepancy_le (fun Q _ ↦ normL2ExtremeDiscrepancy_nonneg Q) hP).trans
    (normL2ExtremeDiscrepancy_le_bmoDiscrepancy hP)

/-- Inclusion of attainment sets: every positive sample size reducing the initial
$\mathrm{BMO}$-discrepancy by $\varepsilon$ also reduces the initial normalized extreme
$L_2$-discrepancy by $\varepsilon$. -/
theorem discAttainmentSet_bmoDiscrepancy_subset_normL2ExtremeDiscrepancy (ε : ℝ) (d : ℕ) :
    discAttainmentSet bmoDiscrepancy ε d ⊆ discAttainmentSet normL2ExtremeDiscrepancy ε d := by
  intro N hN
  rw [mem_discAttainmentSet_iff] at hN ⊢
  refine ⟨hN.1, (nthMinimalDiscrepancy_normL2ExtremeDiscrepancy_le_bmoDiscrepancy N d).trans ?_⟩
  rw [← initialDiscrepancy_bmoDiscrepancy_eq_normL2ExtremeDiscrepancy d]
  exact hN.2

/-- Inverse-discrepancy comparison: for every $\varepsilon > 0$ and $d \in \mathbb{N}$,
$N_{L_2^{\mathrm{extr}}}(\varepsilon, d) \le N_{\mathrm{BMO}}(\varepsilon, d)$. -/
theorem inverseL2ExtremeDiscrepancy_le_inverseBMODiscrepancy {ε : ℝ} {d : ℕ} (hε : 0 < ε) :
    inverseL2ExtremeDiscrepancy ε d ≤ inverseBMODiscrepancy ε d := by
  rw [inverseL2ExtremeDiscrepancy_def, inverseBMODiscrepancy_def]
  exact inverseDiscrepancy_le_of_mem
    (discAttainmentSet_bmoDiscrepancy_subset_normL2ExtremeDiscrepancy ε d
      (inverseDiscrepancy_mem (discAttainmentSet_bmoDiscrepancy_nonempty hε)))

/-! ### 2. Exponential Inverse Lower Bound and Curse of Dimensionality -/

/-- Exponential lower bound on the inverse $\mathrm{BMO}$-discrepancy: for all $d \in \mathbb{N}$
and $\varepsilon \in (0, 1)$,
$N_{\mathrm{BMO}}(\varepsilon, d) \ge (4 / 3)^d (1 - \varepsilon^2)$. -/
theorem four_thirds_pow_mul_le_inverseBMODiscrepancy (d : ℕ) {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    (4 / 3 : ℝ) ^ d * (1 - ε ^ 2) ≤ (inverseBMODiscrepancy ε d : ℝ) :=
  (four_thirds_pow_mul_le_inverseL2ExtremeDiscrepancy d hε).trans
    (Nat.cast_le.mpr (inverseL2ExtremeDiscrepancy_le_inverseBMODiscrepancy hε.1))

/-- The $\mathrm{BMO}$-discrepancy suffers from the curse of dimensionality. -/
theorem suffersCurseOfDimensionality_bmoDiscrepancy :
    SuffersCurseOfDimensionality bmoDiscrepancy := by
  rw [suffersCurseOfDimensionality_iff_of_nonempty
    fun _ hε _ _ ↦ discAttainmentSet_bmoDiscrepancy_nonempty hε.1]
  refine ⟨3 / 4, by norm_num, 1 / 3, by norm_num, 1 / 2, ⟨by norm_num, by norm_num⟩,
    fun ε hε ↦ (Set.Ici_infinite 1).mono fun d hd ↦ ⟨hd, ?_⟩⟩
  rw [← inverseBMODiscrepancy_def]
  have h1 : (3 / 4 : ℝ) ≤ 1 - ε ^ 2 := by nlinarith [hε.1, hε.2]
  calc (3 / 4 : ℝ) * (1 + 1 / 3) ^ d
      = (4 / 3 : ℝ) ^ d * (3 / 4) := by ring
    _ ≤ (4 / 3 : ℝ) ^ d * (1 - ε ^ 2) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ (inverseBMODiscrepancy ε d : ℝ) :=
        four_thirds_pow_mul_le_inverseBMODiscrepancy d ⟨hε.1, hε.2.trans (by norm_num)⟩

/-- The $\mathrm{BMO}$-discrepancy is not tractable. -/
theorem not_isTractable_bmoDiscrepancy : ¬ IsTractable bmoDiscrepancy := by
  rw [isTractable_def, not_not]
  exact suffersCurseOfDimensionality_bmoDiscrepancy

/-- The $\mathrm{BMO}$-discrepancy is not weakly tractable. -/
theorem not_isWeaklyTractable_bmoDiscrepancy : ¬ IsWeaklyTractable bmoDiscrepancy :=
  fun h ↦ not_isTractable_bmoDiscrepancy h.isTractable

/-- The $\mathrm{BMO}$-discrepancy is not polynomially tractable. -/
theorem not_isPolynomiallyTractable_bmoDiscrepancy :
    ¬ IsPolynomiallyTractable bmoDiscrepancy :=
  fun h ↦ not_isTractable_bmoDiscrepancy h.isTractable

/-! ### 3. Roth-Type Lower Bounds -/

/-- Roth-type lower bound for normalized extreme $L_2$-discrepancy: for every dimension $d \ge 1$,
there exists $c > 0$ such that every $N$-point configuration $\mathcal{P}$ in $\mathbb{R}^d$
($N \ge 1$) satisfies
$L_{2, N}^{\mathrm{extr}}(\mathcal{P}) \ge c (1 + \log N)^{(d - 1) / 2} / N$. -/
theorem roth_lower_bound_normL2ExtremeDiscrepancy (d : ℕ) (hd : 1 ≤ d) :
    ∃ c > (0 : ℝ), ∀ N : ℕ, 1 ≤ N → ∀ P : Fin N → Fin d → ℝ,
      c * (1 + Real.log (N : ℝ)) ^ (((d : ℝ) - 1) / 2) / (N : ℝ) ≤
        normL2ExtremeDiscrepancy P := by
  obtain ⟨c, hc, hbound⟩ := roth_lower_bound_l2ExtremeDiscrepancy d hd
  refine ⟨c, hc, fun N hN P ↦ ?_⟩
  rw [normL2ExtremeDiscrepancy_of_pos hN]
  exact div_le_div_of_nonneg_right (hbound N hN P) (Nat.cast_nonneg N)

/-- Roth-type lower bound for normalized star $L_2$-discrepancy: for every dimension $d \ge 1$,
there exists $c > 0$ such that every $N$-point configuration $\mathcal{P}$ in $\mathbb{R}^d$
($N \ge 1$) satisfies
$L_{2, N}(\mathcal{P}) \ge c (1 + \log N)^{(d - 1) / 2} / N$. -/
theorem roth_lower_bound_normL2StarDiscrepancy (d : ℕ) (hd : 1 ≤ d) :
    ∃ c > (0 : ℝ), ∀ N : ℕ, 1 ≤ N → ∀ P : Fin N → Fin d → ℝ,
      c * (1 + Real.log (N : ℝ)) ^ (((d : ℝ) - 1) / 2) / (N : ℝ) ≤
        normL2StarDiscrepancy P := by
  obtain ⟨c, hc, hbound⟩ := roth_lower_bound_l2StarDiscrepancy d hd
  refine ⟨c, hc, fun N hN P ↦ ?_⟩
  rw [normL2StarDiscrepancy_of_pos hN]
  exact div_le_div_of_nonneg_right (hbound N hN P) (Nat.cast_nonneg N)

/-- Roth-type lower bound for $\mathrm{BMO}$-discrepancy: for every dimension $d \ge 1$, there
exists $c > 0$ such that every $N$-point configuration $\mathcal{P}$ in $[0, 1)^d$ ($N \ge 1$)
satisfies $\|\Delta_{\mathcal{P}}\|_{\mathrm{BMO}} \ge c (1 + \log N)^{(d - 1) / 2} / N$. -/
theorem roth_lower_bound_bmoDiscrepancy (d : ℕ) (hd : 1 ≤ d) :
    ∃ c > (0 : ℝ), ∀ N : ℕ, 1 ≤ N → ∀ P : Fin N → Fin d → ℝ, (∀ k, P k ∈ unitCube d) →
      c * (1 + Real.log (N : ℝ)) ^ (((d : ℝ) - 1) / 2) / (N : ℝ) ≤
        bmoDiscrepancy P := by
  obtain ⟨c, hc, hbound⟩ := roth_lower_bound_normL2ExtremeDiscrepancy d hd
  exact ⟨c, hc, fun N hN P hP ↦
    (hbound N hN P).trans (normL2ExtremeDiscrepancy_le_bmoDiscrepancy hP)⟩

/-- Roth-type lower bound for the $N$-th minimal $\mathrm{BMO}$-discrepancy: for every dimension
$d \ge 1$, there exists $c > 0$ such that every $N \ge 1$ satisfies
$\mathrm{disc}_{\mathrm{BMO}}(N, d) \ge c (1 + \log N)^{(d - 1) / 2} / N$. -/
theorem roth_lower_bound_nthMinimalDiscrepancy_bmoDiscrepancy (d : ℕ) (hd : 1 ≤ d) :
    ∃ c > (0 : ℝ), ∀ N : ℕ, 1 ≤ N →
      c * (1 + Real.log (N : ℝ)) ^ (((d : ℝ) - 1) / 2) / (N : ℝ) ≤
        nthMinimalDiscrepancy bmoDiscrepancy N d := by
  obtain ⟨c, hc, hbound⟩ := roth_lower_bound_bmoDiscrepancy d hd
  exact ⟨c, hc, fun N hN ↦
    (le_nthMinimalDiscrepancy_iff fun P _ ↦ bmoDiscrepancy_nonneg P).mpr (hbound N hN)⟩

/-! ### 4. Concrete Non-Degenerate Planar Grid Witness -/

private lemma bmoDiscrepancy_pos {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    {P : Fin N → Fin d → ℝ} (hP : ∀ k, P k ∈ unitCube d) :
    0 < bmoDiscrepancy P := by
  obtain ⟨c, hc, hbound⟩ := roth_lower_bound_bmoDiscrepancy d hd
  have hNr : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have hlog : 0 < 1 + Real.log (N : ℝ) := by linarith [Real.log_nonneg hNr]
  have hpos : 0 < c * (1 + Real.log (N : ℝ)) ^ (((d : ℝ) - 1) / 2) / (N : ℝ) :=
    div_pos (mul_pos hc (Real.rpow_pos_of_pos hlog _)) (by linarith)
  exact hpos.trans_le (hbound N hN P hP)

/-- Concrete non-degenerate witness on the planar $4$-point regular grid $\Gamma_{2, 2}$ in
$[0, 1)^2$ at threshold $\varepsilon = 1 / 2$: pairwise distinctness, unit-cube membership,
`MemBMO` regularity, strict positivity of $\|\Delta_{\Gamma_{2, 2}}\|_{\mathrm{BMO}}$, attainment of
$N_{\mathrm{BMO}}(1 / 2, 2)$, and the lower bound
$(4 / 3)^2 (1 - (1 / 2)^2) \le N_{\mathrm{BMO}}(1 / 2, 2)$. -/
theorem bmoDiscrepancy_planar_grid_witness :
    1 ≤ (2 : ℕ) ∧ (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      Function.Injective (regularGrid 2 2) ∧
      (∀ k, regularGrid 2 2 k ∈ unitCube 2) ∧
      MemBMO (anchoredDiscrepancyFun (regularGrid 2 2)) ∧
      0 < bmoDiscrepancy (regularGrid 2 2) ∧
      inverseBMODiscrepancy (1 / 2) 2 ∈ discAttainmentSet bmoDiscrepancy (1 / 2) 2 ∧
      (4 / 3 : ℝ) ^ 2 * (1 - (1 / 2 : ℝ) ^ 2) ≤ (inverseBMODiscrepancy (1 / 2) 2 : ℝ) := by
  have hm : 1 ≤ (2 : ℕ) := by omega
  have hε : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hgrid : ∀ k, regularGrid 2 2 k ∈ unitCube 2 := regularGrid_mem_unitCube hm
  refine ⟨hm, hε, injective_regularGrid hm, hgrid,
    memBMO_anchoredDiscrepancyFun (regularGrid 2 2),
    bmoDiscrepancy_pos hm (by omega) hgrid, ?_,
    four_thirds_pow_mul_le_inverseBMODiscrepancy 2 hε⟩
  rw [inverseBMODiscrepancy_def]
  exact inverseDiscrepancy_mem (discAttainmentSet_bmoDiscrepancy_nonempty hε.1)

end Papers.arxiv_2301_06853
