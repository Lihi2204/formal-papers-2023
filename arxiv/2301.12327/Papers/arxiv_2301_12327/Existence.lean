/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orestes Bueno, John Cotrina, Yboon García,
   "Generalized Ordinal Nash Games: Variational Approach", arXiv:2301.12327,
   https://arxiv.org/abs/2301.12327. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2301_12327/README.md.
-/
module

public import Papers.arxiv_2301_12327.Defs
public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Topology.Constructions

import Papers.arxiv_2301_12327.HemicontinuityQVI
import Papers.arxiv_2301_12327.VariationalCharacterization
import Mathlib.Topology.Semicontinuity.Hemicontinuity
import Mathlib.Topology.Sequences

/-!
# Existence of Generalized Ordinal Nash Equilibria via Quasivariational Inequalities

This module formalizes Subsection 3.2 (*An Existence Result*) of Bueno, Cotrina, and García,
*Generalized Ordinal Nash Games: Variational Approach* (`arXiv:2301.12327`):

1. **Proposition 3.4**: If $U_\nu^s$ is lower hemicontinuous for all
   $\nu \in \iota$, then $T(x) = \prod_{\nu \in \iota} \mathrm{conv}(N_\nu(x) \cap S_\nu(0, 1))$
   is upper hemicontinuous with compact convex values
   (`sphericalNormalHullMap_upperHemicontinuous_compact_convex`); moreover, in nontrivial
   finite-dimensional Euclidean spaces, if $U_\nu^s(x)$ is convex for every $x$, then $T(x)$ is
   nonempty for every $x$ (`sphericalNormalHullMap_nonempty`).
2. **Remark 3.5**: Openness of the asymmetric strict preference relation $\succ_\nu$ in
   $\mathrm{PiLp}\ 2\ E \times \mathrm{PiLp}\ 2\ E$ is sufficient for lower hemicontinuity of
   $U_\nu^s$ (`lowerHemicontinuous_strictUpperContour_of_isOpen`), which in particular holds
   whenever $\succ_\nu$ admits a continuous numerical representation $f_\nu(x, y) > 0 \iff
   x \succ_\nu y$ in the sense of Shafer (1974)
   (`lowerHemicontinuous_strictUpperContour_of_continuous_rep`), whereas openness of $\succ_\nu$ is
   not necessary, as shown by the relation $(a, b) \succeq (x, y) \iff a \ge 0 \land b \ge y$ on
   $\mathbb{R}^2$ (`remark3_5_not_isOpen_strictPref`, `remark3_5_lowerHemicontinuous`).
3. **Theorem 3.6**: If for each player $\nu \in \iota$, $X_\nu$ is
   nonempty, convex, and compact, $K_\nu$ is continuous with nonempty, closed, and convex values
   in $X_\nu$, $U_\nu^s(x)$ is convex and open for all $x$, and $U_\nu^s$ is lower
   hemicontinuous, then there exists at least one generalized ordinal Nash equilibrium
   (`exists_isGeneralizedOrdinalNashEquilibrium`).
4. **Corollary 3.8**: When player preferences $\succeq_\nu$ are induced by continuous
   quasiconcave utility functions $\theta_\nu$, Theorem 3.6 recovers the Arrow–Debreu existence
   theorem for generalized Nash equilibria
   (`exists_isGeneralizedOrdinalNashEquilibrium_of_quasiconcaveOn`).

## Main declarations

- `Papers.arxiv_2301_12327.sphericalNormalHullMap_upperHemicontinuous_compact_convex`,
  `Papers.arxiv_2301_12327.sphericalNormalHullMap_nonempty`: Proposition 3.4 (regularity and
  nonemptiness of the convexified spherical normal cone map $T$).
- `Papers.arxiv_2301_12327.lowerHemicontinuous_strictUpperContour_of_isOpen`,
  `Papers.arxiv_2301_12327.lowerHemicontinuous_strictUpperContour_of_continuous_rep`,
  `Papers.arxiv_2301_12327.remark3_5_pref`,
  `Papers.arxiv_2301_12327.remark3_5_not_isOpen_strictPref`,
  `Papers.arxiv_2301_12327.remark3_5_lowerHemicontinuous`: Remark 3.5 sufficient conditions and
  non-necessity counterexample.
- `Papers.arxiv_2301_12327.exists_isGeneralizedOrdinalNashEquilibrium`: Theorem 3.6 (main
  existence theorem for generalized ordinal Nash equilibria).
- `Papers.arxiv_2301_12327.utilityPref`,
  `Papers.arxiv_2301_12327.exists_isGeneralizedOrdinalNashEquilibrium_of_quasiconcaveOn`:
  Corollary 3.8 (Arrow–Debreu continuous quasiconcave utility specialization).

## Source correspondence

- `main.tex`, Proposition 3.4 (`\label{Prop1}`, lines 244–265):
  `sphericalNormalHullMap_upperHemicontinuous_compact_convex` and
  `sphericalNormalHullMap_nonempty`.
- `main.tex`, Remark 3.5 (lines 267–284):
  `lowerHemicontinuous_strictUpperContour_of_isOpen`,
  `lowerHemicontinuous_strictUpperContour_of_continuous_rep`, `remark3_5_pref`,
  `remark3_5_not_isOpen_strictPref`, `remark3_5_strictUpperContour_eq`, and
  `remark3_5_lowerHemicontinuous`.
- `main.tex`, Theorem 3.6 (`\label{main-result}`, lines 287–312):
  `exists_isGeneralizedOrdinalNashEquilibrium`.
- `main.tex`, Corollary 3.8 (lines 330–332):
  `utilityPref` and `exists_isGeneralizedOrdinalNashEquilibrium_of_quasiconcaveOn`.

## Formalization Notes

- In `main.tex` line 292 (Theorem 3.6, condition 3), "$U^s(x)$ is convex and open" is a minor
  typographical omission of the player subscript $\nu$; formalized per player $\nu \in \iota$ as
  $U_\nu^s(x)$.
- In Proposition 3.4 and Theorem 3.6, nonemptiness of $N_\nu(x) \cap S_\nu(0, 1)$ requires the
  unit sphere $S_\nu(0, 1) \subseteq \mathbb{R}^{n_\nu}$ to be nonempty ($n_\nu \ge 1$), which is
  made explicit via `[∀ ν, Nontrivial (E ν)]`.
-/

@[expose] public section

open Filter Topology

namespace Papers.arxiv_2301_12327

section Proposition3_4

/-- **Proposition 3.4 (`\label{Prop1}`, regularity part)**: Assume that $U_\nu^s$ is lower
hemicontinuous for all $\nu \in \iota$. Then the correspondence
$T(x) = \prod_{\nu \in \iota} \mathrm{conv}(N_\nu(x) \cap S_\nu(0, 1))$ is upper hemicontinuous
with convex and compact values. -/
theorem sphericalNormalHullMap_upperHemicontinuous_compact_convex
    {ι : Type*} [Finite ι] [DecidableEq ι] {E : ι → Type*}
    [∀ ν, NormedAddCommGroup (E ν)] [∀ ν, InnerProductSpace ℝ (E ν)]
    [∀ ν, FiniteDimensional ℝ (E ν)]
    {pref : ι → PiLp 2 E → PiLp 2 E → Prop}
    (hU_lhc : ∀ ν, LowerHemicontinuous (strictUpperContour pref ν)) :
    UpperHemicontinuous (sphericalNormalHullMap pref) ∧
      (∀ x, Convex ℝ (sphericalNormalHullMap pref x)) ∧
      (∀ x, IsCompact (sphericalNormalHullMap pref x)) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let D (ν : ι) (x : PiLp 2 E) : Set (E ν) :=
    normalConeMap pref ν x ∩ Metric.sphere (0 : E ν) 1
  have hD_reg : ∀ ν : ι, UpperHemicontinuous (D ν) ∧ ∀ x, IsCompact (D ν x) := by
    intro ν
    have hN_closed : IsClosed {p : PiLp 2 E × E ν | p.2 ∈ normalConeMap pref ν p.1} :=
      isClosed_graph_normalConeMap_of_lowerHemicontinuous (hU_lhc ν)
    have hD_closed : IsClosed {p : PiLp 2 E × E ν | p.2 ∈ D ν p.1} := by
      have heq : {p : PiLp 2 E × E ν | p.2 ∈ D ν p.1} =
          {p : PiLp 2 E × E ν | p.2 ∈ normalConeMap pref ν p.1} ∩
            (Set.univ ×ˢ Metric.sphere (0 : E ν) 1) := by
        ext p
        simp [D]
      rw [heq]
      exact hN_closed.inter (isClosed_univ.prod Metric.isClosed_sphere)
    exact upperHemicontinuous_of_isClosed_graph_subset_isCompact
      (isCompact_sphere (0 : E ν) 1) (fun _ ↦ Set.inter_subset_right) hD_closed
  let C (ν : ι) (x : PiLp 2 E) : Set (E ν) := convexHull ℝ (D ν x)
  have hC_reg : ∀ ν : ι, UpperHemicontinuous (C ν) ∧ ∀ x, IsCompact (C ν x) :=
    fun ν ↦ upperHemicontinuous_convexHull (hD_reg ν).1 (hD_reg ν).2
  have hT_uhc_comp :=
    upperHemicontinuous_piLpStrategySet (fun ν ↦ (hC_reg ν).1) (fun ν ↦ (hC_reg ν).2)
  refine ⟨hT_uhc_comp.1, fun x ↦ ?_, hT_uhc_comp.2⟩
  exact GameTheory.convex_piLpStrategySet fun ν ↦ convex_convexHull ℝ (D ν x)

/-- **Proposition 3.4 (`\label{Prop1}`, nonemptiness part)**: If $U_\nu^s(x)$ is convex for
every player $\nu \in \iota$ and every profile $x$, then $T(x)$ is nonempty-valued. -/
theorem sphericalNormalHullMap_nonempty
    {ι : Type*} [DecidableEq ι] {E : ι → Type*}
    [∀ ν, NormedAddCommGroup (E ν)] [∀ ν, InnerProductSpace ℝ (E ν)]
    [∀ ν, FiniteDimensional ℝ (E ν)] [∀ ν, Nontrivial (E ν)]
    {pref : ι → PiLp 2 E → PiLp 2 E → Prop}
    (hU_conv : ∀ ν (x : PiLp 2 E), Convex ℝ (strictUpperContour pref ν x))
    (x : PiLp 2 E) :
    (sphericalNormalHullMap pref x).Nonempty := by
  have hcoord : ∀ ν : ι,
      (convexHull ℝ (normalConeMap pref ν x ∩ Metric.sphere (0 : E ν) 1)).Nonempty := by
    intro ν
    by_cases hempty : strictUpperContour pref ν x = ∅
    · obtain ⟨v, hv⟩ := exists_ne (0 : E ν)
      have hnorm_ne : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
      let u : E ν := ‖v‖⁻¹ • v
      have hu_sphere : u ∈ Metric.sphere (0 : E ν) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
          inv_mul_cancel₀ hnorm_ne]
      have hu_cone : u ∈ normalConeMap pref ν x := by
        rw [normalConeMap_eq_univ_of_strictUpperContour_eq_empty hempty]
        exact Set.mem_univ u
      exact ⟨u, subset_convexHull ℝ _ ⟨hu_cone, hu_sphere⟩⟩
    · have hU_ne : (strictUpperContour pref ν x).Nonempty :=
        Set.nonempty_iff_ne_empty.mpr hempty
      have hdisj : Disjoint ({x ν} : Set (E ν)) (strictUpperContour pref ν x) :=
        Set.disjoint_singleton_left.mpr (self_notMem_strictUpperContour pref ν x)
      obtain ⟨v, hv_ne, hv_sep⟩ := exists_ne_zero_inner_nonneg_sub_of_disjoint
        (Set.singleton_nonempty (x ν)) hU_ne (convex_singleton (x ν)) (hU_conv ν x) hdisj
      have hv_cone : v ∈ normalConeMap pref ν x := by
        intro y hy
        have h0 : 0 ≤ inner ℝ v (x ν - y) := hv_sep (x ν) (Set.mem_singleton (x ν)) y hy
        have hneg : x ν - y = -(y - x ν) := by abel
        rw [hneg, inner_neg_right] at h0
        linarith
      have hnorm_ne : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv_ne
      let u : E ν := ‖v‖⁻¹ • v
      have hu_cone : u ∈ normalConeMap pref ν x :=
        smul_mem_normalCone hv_cone (by positivity)
      have hu_sphere : u ∈ Metric.sphere (0 : E ν) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
          inv_mul_cancel₀ hnorm_ne]
      exact ⟨u, subset_convexHull ℝ _ ⟨hu_cone, hu_sphere⟩⟩
  obtain ⟨z, hz⟩ := Classical.axiomOfChoice hcoord
  exact ⟨WithLp.toLp 2 z, hz⟩

end Proposition3_4

section Remark3_5

/-- **Remark 3.5 (open strict preference graph)**: If the asymmetric preference relation
$\succ_\nu$ is an open subset of $\mathrm{PiLp}\ 2\ E \times \mathrm{PiLp}\ 2\ E$, then
player $\nu$'s strict upper contour map $U_\nu^s$ is lower hemicontinuous. -/
theorem lowerHemicontinuous_strictUpperContour_of_isOpen
    {ι : Type*} [Finite ι] [DecidableEq ι] {E : ι → Type*}
    [∀ ν, NormedAddCommGroup (E ν)]
    {pref : ι → PiLp 2 E → PiLp 2 E → Prop} {ν : ι}
    (hopen : IsOpen {p : PiLp 2 E × PiLp 2 E | strictPref pref ν p.1 p.2}) :
    LowerHemicontinuous (strictUpperContour pref ν) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [lowerHemicontinuous_iff_isOpen_inter_nonempty]
  intro W _
  rw [isOpen_iff_mem_nhds]
  rintro x₀ ⟨y, hyU, hyW⟩
  let e : PiLp 2 E ≃ₜ (∀ j, E j) := PiLp.homeomorph 2 E
  have hins_cont : Continuous (fun x : PiLp 2 E ↦ insertStrategy x ν y) := by
    have heq : (fun x : PiLp 2 E ↦ insertStrategy x ν y) =
        fun x ↦ e.symm (Function.update (e x) ν y) := by
      ext x j
      rfl
    rw [heq]
    refine e.symm.continuous.comp (continuous_pi fun j ↦ ?_)
    by_cases hj : j = ν
    · subst hj; simp [continuous_const]
    · simp only [Function.update_of_ne hj]
      exact (continuous_apply j).comp e.continuous
  let f : PiLp 2 E → PiLp 2 E × PiLp 2 E := fun x ↦ (insertStrategy x ν y, x)
  have hf_cont : Continuous f := hins_cont.prodMk continuous_id
  have hx₀_mem : x₀ ∈ f ⁻¹' {p : PiLp 2 E × PiLp 2 E | strictPref pref ν p.1 p.2} := by
    simpa [f] using hyU
  filter_upwards [(hopen.preimage hf_cont).mem_nhds hx₀_mem] with x hx
  exact ⟨y, by simpa [f] using hx, hyW⟩

/-- **Remark 3.5 (Shafer 1974 continuous representation)**: If there exists a jointly continuous
function $f_\nu : \mathrm{PiLp}\ 2\ E \times \mathrm{PiLp}\ 2\ E \to \mathbb{R}$ satisfying
$f_\nu(x, y) > 0 \iff x \succ_\nu y$, then $U_\nu^s$ is lower hemicontinuous. -/
theorem lowerHemicontinuous_strictUpperContour_of_continuous_rep
    {ι : Type*} [Finite ι] [DecidableEq ι] {E : ι → Type*}
    [∀ ν, NormedAddCommGroup (E ν)]
    {pref : ι → PiLp 2 E → PiLp 2 E → Prop} {ν : ι}
    (f : PiLp 2 E → PiLp 2 E → ℝ) (hf_cont : Continuous (Function.uncurry f))
    (hf_rep : ∀ x y, 0 < f x y ↔ strictPref pref ν x y) :
    LowerHemicontinuous (strictUpperContour pref ν) := by
  refine lowerHemicontinuous_strictUpperContour_of_isOpen ?_
  have heq : {p : PiLp 2 E × PiLp 2 E | strictPref pref ν p.1 p.2} =
      (Function.uncurry f) ⁻¹' Set.Ioi 0 := by
    ext ⟨x, y⟩
    simp [hf_rep]
  rw [heq]
  exact isOpen_Ioi.preimage hf_cont

/-- Two-player preference relation on $\mathbb{R}^2$ from Remark 3.5:
$(a, b) \succeq_\nu (x, y) \iff a \ge 0 \land b \ge y$. -/
def remark3_5_pref (_ν : Fin 2) (p q : PiLp 2 (fun _ : Fin 2 ↦ ℝ)) : Prop :=
  0 ≤ p 0 ∧ q 1 ≤ p 1

/-- In Remark 3.5, the asymmetric relation $\succ_0$ is not an open subset of
$\mathbb{R}^2 \times \mathbb{R}^2$. -/
theorem remark3_5_not_isOpen_strictPref :
    ¬ IsOpen {p : PiLp 2 (fun _ : Fin 2 ↦ ℝ) × PiLp 2 (fun _ : Fin 2 ↦ ℝ) |
      strictPref remark3_5_pref 0 p.1 p.2} := by
  intro hopen
  let e : PiLp 2 (fun _ : Fin 2 ↦ ℝ) ≃ₜ (Fin 2 → ℝ) := PiLp.homeomorph 2 (fun _ : Fin 2 ↦ ℝ)
  let a₀ : PiLp 2 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 2 ![0, 0]
  let b₀ : PiLp 2 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 2 ![-1, 0]
  let a : ℕ → PiLp 2 (fun _ : Fin 2 ↦ ℝ) :=
    fun k ↦ WithLp.toLp 2 ![-(1 / ((k : ℝ) + 1)), 0]
  have ha_lim : Tendsto a atTop (𝓝 a₀) := by
    refine (e.symm.continuous.tendsto ![0, 0]).comp (tendsto_pi_nhds.mpr fun i ↦ ?_)
    fin_cases i
    · have h0 : Tendsto (fun k : ℕ ↦ -(1 / ((k : ℝ) + 1))) atTop (𝓝 (0 : ℝ)) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
      simpa using h0
    · simp
  have hlim_mem : (a₀, b₀) ∈
      {p : PiLp 2 (fun _ : Fin 2 ↦ ℝ) × PiLp 2 (fun _ : Fin 2 ↦ ℝ) |
        strictPref remark3_5_pref 0 p.1 p.2} := by
    simp only [Set.mem_ofPred_eq, strictPref_iff, remark3_5_pref]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change (0 : ℝ) ≤ 0; exact le_refl 0
    · change (0 : ℝ) ≤ 0; exact le_refl 0
    · rintro ⟨hneg, _⟩
      change (0 : ℝ) ≤ -1 at hneg
      linarith
  have hseq_notMem : ∀ k : ℕ, (a k, b₀) ∉
      {p : PiLp 2 (fun _ : Fin 2 ↦ ℝ) × PiLp 2 (fun _ : Fin 2 ↦ ℝ) |
        strictPref remark3_5_pref 0 p.1 p.2} := by
    intro k hk
    simp only [Set.mem_ofPred_eq, strictPref_iff, remark3_5_pref] at hk
    have h0 : 0 ≤ -(1 / ((k : ℝ) + 1)) := hk.1.1
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    linarith
  have hseq_lim : Tendsto (fun k ↦ (a k, b₀)) atTop (𝓝 (a₀, b₀)) :=
    ha_lim.prodMk_nhds tendsto_const_nhds
  obtain ⟨k, hk⟩ := (hseq_lim.eventually (hopen.mem_nhds hlim_mem)).exists
  exact hseq_notMem k hk

/-- In Remark 3.5, player $0$'s strict upper contour set is
$U_0^s(x, y) = [0, \infty)$ if $x < 0$, and $\emptyset$ otherwise. -/
theorem remark3_5_strictUpperContour_eq (x : PiLp 2 (fun _ : Fin 2 ↦ ℝ)) :
    strictUpperContour remark3_5_pref 0 x = if x 0 < 0 then Set.Ici (0 : ℝ) else ∅ := by
  ext c
  split_ifs with hx0
  · simp [remark3_5_pref, hx0]
  · simp only [mem_strictUpperContour_iff, strictPref_iff, remark3_5_pref,
      insertStrategy_apply_self,
      insertStrategy_apply_of_ne (x := x) (by decide : (1 : Fin 2) ≠ 0),
      Set.mem_empty_iff_false, iff_false, not_and]
    intro _ hnot
    exact hnot (not_lt.mp hx0) le_rfl

/-- In Remark 3.5, player $0$'s strict upper contour correspondence $U_0^s$ is lower
hemicontinuous even though $\succ_0$ is not open. -/
theorem remark3_5_lowerHemicontinuous :
    LowerHemicontinuous (strictUpperContour remark3_5_pref 0) := by
  rw [lowerHemicontinuous_iff_isOpen_inter_nonempty]
  intro W _
  rw [isOpen_iff_mem_nhds]
  rintro x₀ ⟨c, hcU, hcW⟩
  rw [remark3_5_strictUpperContour_eq] at hcU
  split_ifs at hcU with hx₀
  · have hopen_lt : IsOpen {x : PiLp 2 (fun _ : Fin 2 ↦ ℝ) | x 0 < 0} :=
      isOpen_gt' (0 : ℝ) |>.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)
    filter_upwards [hopen_lt.mem_nhds hx₀] with x hx
    refine ⟨c, ?_, hcW⟩
    rw [remark3_5_strictUpperContour_eq]
    simpa [hx] using hcU
  · simp at hcU

end Remark3_5

section MainExistenceTheorem3_6

/-- Lower hemicontinuity of a finite product correspondence in `PiLp 2 E`. -/
private lemma lowerHemicontinuous_piLpStrategySet
    {α : Type*} [TopologicalSpace α] {ι : Type*} [Finite ι]
    {E : ι → Type*} [∀ ν, NormedAddCommGroup (E ν)]
    {C : ∀ ν, α → Set (E ν)} (hC_lhc : ∀ ν, LowerHemicontinuous (C ν)) :
    LowerHemicontinuous (fun x ↦ GameTheory.piLpStrategySet (fun ν ↦ C ν x)) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [lowerHemicontinuous_iff_isOpen_inter_nonempty]
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro x₀ ⟨y₀, hy₀C, hy₀U⟩
  let e : PiLp 2 E ≃ₜ (∀ ν, E ν) := PiLp.homeomorph 2 E
  have heU_open : IsOpen (e '' U) := e.isOpenMap U hU
  have hey₀_mem : e y₀ ∈ e '' U := ⟨y₀, hy₀U, rfl⟩
  rw [isOpen_pi_iff] at heU_open
  obtain ⟨I, V, hIV, hIV_sub⟩ := heU_open (e y₀) hey₀_mem
  have hev : ∀ ν : ι, ∀ᶠ x in 𝓝 x₀, ∃ z ∈ C ν x, ν ∈ I → z ∈ V ν := by
    intro ν
    by_cases hνI : ν ∈ I
    · have hmeet : (C ν x₀ ∩ V ν).Nonempty := ⟨y₀ ν, hy₀C ν, (hIV ν hνI).2⟩
      filter_upwards [lowerHemicontinuous_iff_isOpen_inter_nonempty.mp (hC_lhc ν) (V ν)
        (hIV ν hνI).1 |>.mem_nhds hmeet] with x ⟨z, hzC, hzV⟩
      exact ⟨z, hzC, fun _ ↦ hzV⟩
    · have hmeet : (C ν x₀ ∩ Set.univ).Nonempty := ⟨y₀ ν, hy₀C ν, trivial⟩
      filter_upwards [lowerHemicontinuous_iff_isOpen_inter_nonempty.mp (hC_lhc ν) Set.univ
        isOpen_univ |>.mem_nhds hmeet] with x ⟨z, hzC, _⟩
      exact ⟨z, hzC, fun h ↦ absurd h hνI⟩
  rw [← eventually_all] at hev
  filter_upwards [hev] with x hx
  choose z hzC hzV using hx
  have hze_mem : z ∈ Set.pi (I : Set ι) V := fun ν hνI ↦ hzV ν hνI
  obtain ⟨y, hyU, hye⟩ := hIV_sub hze_mem
  refine ⟨y, fun ν ↦ ?_, hyU⟩
  have hyν : y ν = z ν := congrFun hye ν
  rw [hyν]
  exact hzC ν

/-- **Theorem 3.6**: For each player $\nu \in \iota$, assume that:
1. $X_\nu$ is nonempty, convex, and compact;
2. $K_\nu : E_{-\nu} \rightrightarrows E_\nu$ is continuous (upper and lower hemicontinuous)
   with nonempty, closed, and convex values contained in $X_\nu$;
3. $U_\nu^s(x)$ is convex and open for all $x$;
4. $U_\nu^s$ is lower hemicontinuous.
Then there exists at least one generalized ordinal Nash equilibrium $\hat{x}$. -/
theorem exists_isGeneralizedOrdinalNashEquilibrium
    {ι : Type*} [Finite ι] [DecidableEq ι] {E : ι → Type*}
    [∀ ν, NormedAddCommGroup (E ν)] [∀ ν, InnerProductSpace ℝ (E ν)]
    [∀ ν, FiniteDimensional ℝ (E ν)] [∀ ν, Nontrivial (E ν)]
    {X : ∀ ν, Set (E ν)}
    {K : ∀ ν, RivalProfile E ν → Set (E ν)}
    {pref : ι → PiLp 2 E → PiLp 2 E → Prop}
    (hX_ne : ∀ ν, (X ν).Nonempty)
    (hX_conv : ∀ ν, Convex ℝ (X ν))
    (hX_comp : ∀ ν, IsCompact (X ν))
    (hK_sub : ∀ ν (w : RivalProfile E ν), K ν w ⊆ X ν)
    (hK_ne : ∀ ν (w : RivalProfile E ν), (K ν w).Nonempty)
    (hK_closed : ∀ ν (w : RivalProfile E ν), IsClosed (K ν w))
    (hK_conv : ∀ ν (w : RivalProfile E ν), Convex ℝ (K ν w))
    (hK_uhc : ∀ ν, UpperHemicontinuous (K ν))
    (hK_lhc : ∀ ν, LowerHemicontinuous (K ν))
    (hU_conv : ∀ ν (x : PiLp 2 E), Convex ℝ (strictUpperContour pref ν x))
    (hU_open : ∀ ν (x : PiLp 2 E), IsOpen (strictUpperContour pref ν x))
    (hU_lhc : ∀ ν, LowerHemicontinuous (strictUpperContour pref ν)) :
    ∃ xHat : PiLp 2 E, IsGeneralizedOrdinalNashEquilibrium K pref xHat := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let Xjoint : Set (PiLp 2 E) := GameTheory.piLpStrategySet X
  let Mjoint : Set (PiLp 2 E) :=
    GameTheory.piLpStrategySet fun ν ↦ Metric.closedBall (0 : E ν) 1
  have hXjoint_ne : Xjoint.Nonempty := GameTheory.nonempty_piLpStrategySet hX_ne
  have hXjoint_comp : IsCompact Xjoint := GameTheory.isCompact_piLpStrategySet hX_comp
  have hXjoint_conv : Convex ℝ Xjoint := GameTheory.convex_piLpStrategySet hX_conv
  have hMjoint_comp : IsCompact Mjoint :=
    GameTheory.isCompact_piLpStrategySet fun ν ↦ isCompact_closedBall (0 : E ν) 1
  have hMjoint_conv : Convex ℝ Mjoint :=
    GameTheory.convex_piLpStrategySet fun ν ↦ convex_closedBall (0 : E ν) 1
  obtain ⟨hT_uhc, hT_conv, hT_comp⟩ :=
    sphericalNormalHullMap_upperHemicontinuous_compact_convex hU_lhc
  have hT_sub : ∀ x ∈ Xjoint, sphericalNormalHullMap pref x ⊆ Mjoint := by
    intro x _ xStar hxStar ν
    have hsub_ball : normalConeMap pref ν x ∩ Metric.sphere (0 : E ν) 1 ⊆
        Metric.closedBall (0 : E ν) 1 :=
      Set.inter_subset_right.trans Metric.sphere_subset_closedBall
    exact convexHull_min hsub_ball (convex_closedBall (0 : E ν) 1) (hxStar ν)
  have hT_ne : ∀ x ∈ Xjoint, (sphericalNormalHullMap pref x).Nonempty :=
    fun x _ ↦ sphericalNormalHullMap_nonempty hU_conv x
  have hT_closed : ∀ x ∈ Xjoint, IsClosed (sphericalNormalHullMap pref x) :=
    fun x _ ↦ (hT_comp x).isClosed
  have h_rivalOf_cont : ∀ ν : ι, Continuous (fun x : PiLp 2 E ↦ rivalOf x ν) := fun ν ↦
    continuous_pi fun j ↦ PiLp.continuous_apply 2 E j.1
  have hK_comp_uhc : ∀ ν : ι, UpperHemicontinuous (fun x : PiLp 2 E ↦ K ν (rivalOf x ν)) := by
    intro ν
    rw [upperHemicontinuous_iff_isOpen_preimage_Iic]
    intro U hU
    have hopen_pre : IsOpen {w : RivalProfile E ν | K ν w ⊆ U} :=
      (upperHemicontinuous_iff_isOpen_preimage_Iic.mp (hK_uhc ν)) U hU
    exact hopen_pre.preimage (h_rivalOf_cont ν)
  have hK_comp_lhc : ∀ ν : ι, LowerHemicontinuous (fun x : PiLp 2 E ↦ K ν (rivalOf x ν)) := by
    intro ν
    rw [lowerHemicontinuous_iff_isOpen_inter_nonempty]
    intro U hU
    have hopen_pre : IsOpen {w : RivalProfile E ν | (K ν w ∩ U).Nonempty} :=
      (lowerHemicontinuous_iff_isOpen_inter_nonempty.mp (hK_lhc ν)) U hU
    exact hopen_pre.preimage (h_rivalOf_cont ν)
  have hK_comp_val : ∀ (ν : ι) (x : PiLp 2 E), IsCompact (K ν (rivalOf x ν)) :=
    fun ν x ↦ (hX_comp ν).of_isClosed_subset
      (hK_closed ν (rivalOf x ν)) (hK_sub ν (rivalOf x ν))
  have hKjoint_uhc : UpperHemicontinuous (jointConstraint K) :=
    (upperHemicontinuous_piLpStrategySet hK_comp_uhc hK_comp_val).1
  have hKjoint_lhc : LowerHemicontinuous (jointConstraint K) :=
    lowerHemicontinuous_piLpStrategySet hK_comp_lhc
  obtain ⟨xHat, hxHat_svip⟩ := exists_mem_svip_of_upperHemicontinuous_continuous
    hXjoint_ne hXjoint_comp hXjoint_conv hMjoint_comp hMjoint_conv
    hT_sub hT_ne (fun x _ ↦ hT_conv x) hT_closed hT_uhc
    (fun _ _ _ hy ν ↦ hK_sub ν _ (mem_jointConstraint_iff.mp hy ν))
    (fun x _ ↦ GameTheory.nonempty_piLpStrategySet fun ν ↦ hK_ne ν (rivalOf x ν))
    (fun x _ ↦ GameTheory.isClosed_piLpStrategySet fun ν ↦ hK_closed ν (rivalOf x ν))
    (fun x _ ↦ GameTheory.convex_piLpStrategySet fun ν ↦ hK_conv ν (rivalOf x ν))
    (hKjoint_uhc.upperHemicontinuousOn Xjoint) (hKjoint_lhc.lowerHemicontinuousOn Xjoint)
  refine ⟨xHat, ?_⟩
  rw [isGeneralizedOrdinalNashEquilibrium_iff_disjoint_strictUpperContour]
  rcases mem_svipSet_iff.mp hxHat_svip with ⟨hxHatK, xStar, hxStar_mem, hvi⟩
  refine ⟨hxHatK, fun ν₀ ↦ Set.disjoint_left.mpr fun x₀ hx₀U hx₀K ↦ ?_⟩
  have hUne : (strictUpperContour pref ν₀ xHat).Nonempty := ⟨x₀, hx₀U⟩
  have hxStar_ν₀_hull := (mem_sphericalNormalHullMap_iff.mp hxStar_mem) ν₀
  have hxStar_ν₀_ne : xStar ν₀ ≠ 0 := by
    intro hzero
    rw [hzero] at hxStar_ν₀_hull
    exact zero_notMem_convexHull_normalCone_inter_sphere_of_isOpen_of_nonempty
      (hU_open ν₀ xHat) hUne (xHat ν₀) hxStar_ν₀_hull
  have hcone_conv : Convex ℝ (normalConeMap pref ν₀ xHat) := by
    intro v₁ hv₁ v₂ hv₂ a b ha hb _
    exact add_mem_normalCone (smul_mem_normalCone hv₁ ha) (smul_mem_normalCone hv₂ hb)
  have hxStar_ν₀_cone : xStar ν₀ ∈ normalConeMap pref ν₀ xHat :=
    convexHull_min Set.inter_subset_left hcone_conv hxStar_ν₀_hull
  let y : PiLp 2 E := insertStrategy xHat ν₀ x₀
  have hyK : y ∈ jointConstraint K xHat := by
    intro ν
    by_cases hν : ν = ν₀
    · subst hν; simpa [y] using hx₀K
    · simpa [y, hν] using hxHatK ν
  have hnonneg : 0 ≤ inner ℝ xStar (y - xHat) := hvi y hyK
  have hsum : inner ℝ xStar (y - xHat) = inner ℝ (xStar ν₀) (x₀ - xHat ν₀) := by
    rw [PiLp.inner_apply (𝕜 := ℝ)]
    have hy0 : (y - xHat) ν₀ = x₀ - xHat ν₀ := by simp [y]
    rw [← hy0]
    refine Finset.sum_eq_single (f := fun ν ↦ inner ℝ (xStar ν) ((y - xHat) ν)) ν₀
      (fun ν _ hν ↦ ?_) (fun hnot ↦ absurd (Finset.mem_univ ν₀) hnot)
    have hy_sub : (y - xHat) ν = 0 := by simp [y, hν]
    rw [hy_sub, inner_zero_right]
  have hneg : inner ℝ (xStar ν₀) (x₀ - xHat ν₀) < 0 :=
    inner_lt_zero_of_mem_normalCone_of_isOpen (hU_open ν₀ xHat) hxStar_ν₀_cone hxStar_ν₀_ne hx₀U
  linarith

end MainExistenceTheorem3_6

section ArrowDebreuCorollary3_8

/-- Preference relation $\succeq_\nu$ induced by a utility function $\theta_\nu :
\mathrm{PiLp}\ 2\ E \to \mathbb{R}$ via $x \succeq_\nu y \iff \theta_\nu(x) \ge \theta_\nu(y)$. -/
def utilityPref {ι : Type*} {E : ι → Type*} (θ : ι → PiLp 2 E → ℝ)
    (ν : ι) (x y : PiLp 2 E) : Prop :=
  θ ν y ≤ θ ν x

/-- Definitional equality for `utilityPref`. -/
theorem utilityPref_def {ι : Type*} {E : ι → Type*} (θ : ι → PiLp 2 E → ℝ)
    (ν : ι) (x y : PiLp 2 E) :
    utilityPref θ ν x y = (θ ν y ≤ θ ν x) :=
  rfl

/-- Strict preference characterization for `utilityPref`. -/
theorem strictPref_utilityPref_iff {ι : Type*} {E : ι → Type*} {θ : ι → PiLp 2 E → ℝ}
    {ν : ι} {x y : PiLp 2 E} :
    strictPref (utilityPref θ) ν x y ↔ θ ν y < θ ν x := by
  simp only [strictPref_iff, utilityPref, not_le]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.le, h⟩⟩

/-- **Corollary 3.8 (Arrow–Debreu generalized Nash equilibrium theorem)**: Suppose for each player
$\nu \in \iota$, $X_\nu$ is compact, convex, and nonempty, the objective function $\theta_\nu$ is
continuous and quasiconcave in player $\nu$'s own strategy, and the constraint map $K_\nu$ is
continuous with nonempty, closed, and convex values in $X_\nu$. Then there exists at least one
generalized ordinal Nash equilibrium $\hat{x}$ (satisfying $\theta_\nu(y^\nu, \hat{x}^{-\nu}) \le
\theta_\nu(\hat{x})$ for all $\nu \in \iota$ and $y^\nu \in K_\nu(\hat{x}^{-\nu})$). -/
theorem exists_isGeneralizedOrdinalNashEquilibrium_of_quasiconcaveOn
    {ι : Type*} [Finite ι] [DecidableEq ι] {E : ι → Type*}
    [∀ ν, NormedAddCommGroup (E ν)] [∀ ν, InnerProductSpace ℝ (E ν)]
    [∀ ν, FiniteDimensional ℝ (E ν)] [∀ ν, Nontrivial (E ν)]
    {X : ∀ ν, Set (E ν)}
    {K : ∀ ν, RivalProfile E ν → Set (E ν)}
    {θ : ι → PiLp 2 E → ℝ}
    (hX_ne : ∀ ν, (X ν).Nonempty)
    (hX_conv : ∀ ν, Convex ℝ (X ν))
    (hX_comp : ∀ ν, IsCompact (X ν))
    (hK_sub : ∀ ν (w : RivalProfile E ν), K ν w ⊆ X ν)
    (hK_ne : ∀ ν (w : RivalProfile E ν), (K ν w).Nonempty)
    (hK_closed : ∀ ν (w : RivalProfile E ν), IsClosed (K ν w))
    (hK_conv : ∀ ν (w : RivalProfile E ν), Convex ℝ (K ν w))
    (hK_uhc : ∀ ν, UpperHemicontinuous (K ν))
    (hK_lhc : ∀ ν, LowerHemicontinuous (K ν))
    (hθ_cont : ∀ ν, Continuous (θ ν))
    (hθ_qc : ∀ ν (w : RivalProfile E ν),
      QuasiconcaveOn ℝ Set.univ (fun y : E ν ↦ θ ν (combineStrategy ν y w))) :
    ∃ xHat : PiLp 2 E, IsGeneralizedOrdinalNashEquilibrium K (utilityPref θ) xHat := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let e : PiLp 2 E ≃ₜ (∀ j, E j) := PiLp.homeomorph 2 E
  have h_comb_cont : ∀ (ν : ι) (w : RivalProfile E ν),
      Continuous (fun y : E ν ↦ combineStrategy ν y w) := by
    intro ν w
    have heq : (fun y : E ν ↦ combineStrategy ν y w) =
        fun y ↦ e.symm fun j ↦ if hj : j = ν then hj ▸ y else w ⟨j, hj⟩ := by
      ext y j
      rfl
    rw [heq]
    refine e.symm.continuous.comp (continuous_pi fun j ↦ ?_)
    by_cases hj : j = ν
    · subst hj
      convert (continuous_id : Continuous (fun a : E j ↦ a)) using 2
      simp
    · have hconst : Continuous (fun _ : E ν ↦ w ⟨j, hj⟩) := continuous_const
      convert hconst using 2
      simp [hj]
  refine exists_isGeneralizedOrdinalNashEquilibrium hX_ne hX_conv hX_comp
    hK_sub hK_ne hK_closed hK_conv hK_uhc hK_lhc ?_ ?_ ?_
  · intro ν x y₁ hy₁ y₂ hy₂ a b ha hb hab
    simp only [mem_strictUpperContour_iff, strictPref_utilityPref_iff,
      ← combineStrategy_rivalOf_eq_insertStrategy] at hy₁ hy₂ ⊢
    set r : ℝ := min (θ ν (combineStrategy ν y₁ (rivalOf x ν)))
      (θ ν (combineStrategy ν y₂ (rivalOf x ν)))
    have hr_gt : θ ν x < r := lt_min hy₁ hy₂
    have hconv_ge := hθ_qc ν (rivalOf x ν) r
    have hmem_ge : a • y₁ + b • y₂ ∈
        {y : E ν | y ∈ Set.univ ∧ r ≤ θ ν (combineStrategy ν y (rivalOf x ν))} :=
      hconv_ge ⟨Set.mem_univ _, min_le_left _ _⟩ ⟨Set.mem_univ _, min_le_right _ _⟩ ha hb hab
    exact lt_of_lt_of_le hr_gt hmem_ge.2
  · intro ν x
    have heq : strictUpperContour (utilityPref θ) ν x =
        {y : E ν | θ ν x < θ ν (combineStrategy ν y (rivalOf x ν))} := by
      ext y
      simp only [Set.mem_ofPred_eq, mem_strictUpperContour_iff,
        ← combineStrategy_rivalOf_eq_insertStrategy]
      exact strictPref_utilityPref_iff
    rw [heq]
    exact isOpen_lt continuous_const ((hθ_cont ν).comp (h_comb_cont ν (rivalOf x ν)))
  · intro ν
    refine lowerHemicontinuous_strictUpperContour_of_isOpen ?_
    have heq : {p : PiLp 2 E × PiLp 2 E | strictPref (utilityPref θ) ν p.1 p.2} =
        {p : PiLp 2 E × PiLp 2 E | θ ν p.2 < θ ν p.1} := by
      ext ⟨x, y⟩
      simp only [Set.mem_ofPred_eq]
      exact strictPref_utilityPref_iff
    rw [heq]
    exact isOpen_lt ((hθ_cont ν).comp continuous_snd) ((hθ_cont ν).comp continuous_fst)

end ArrowDebreuCorollary3_8

end Papers.arxiv_2301_12327
