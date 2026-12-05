module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishesh Jain, Marcus Michelen, Fan Wei,
   "The Binomial Random Graph is a Bad Inducer", arXiv:2306.13014,
   https://arxiv.org/abs/2306.13014, DOI: https://doi.org/10.1002/rsa.70067. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_13014.LinearPerturbation

import Mathlib.Tactic.FinCases

/-!
# Limitations of Linear Perturbations: $C_5$ at Edge Density $1 / 2$

This module formalizes Section 2.2 (and Proposition 2.2 / Section 1 linear-ray discussion) of
*The Binomial Random Graph is a Bad Inducer* (`arXiv:2306.13014`) under standard Lean axioms
(building on the low-edge subgraph classification from
`Papers.arxiv_2306_13014.LowEdgeSubgraphs`):

1. **Self-complementary odd-edge vanishing**: if $F \cong F^{\mathrm{c}}$ and $e(H)$ is odd, then
   $n_j(H, F) = n_{e(H) - j}(H, F)$ and $P_{H, F}(1 / 2) = 0$; in particular this holds for
   $F = C_5$.
2. **Cherry and $4$-cycle densities**: $t(P_2, \Delta) = \int_0^1 (\int_0^1 \Delta(x, y)\,dy)^2\,dx
   \ge 0$ with equality iff $\Delta$ is $0$-regular (`Δ.IsRegularOf 0`), and $t(C_4, \Delta) > 0$
   whenever $\Delta$ is not almost-everywhere zero on $[0, 1]^2$.
3. **Exact split counts for $C_5$**: $n_j(P_2, C_5) = (5, 20, 5)$ giving
   $P_{P_2, C_5}(1 / 2) = -5 / 128$, and $n_j(C_4, C_5) = (0, 5, 5, 5, 0)$ giving
   $P_{C_4, C_5}(1 / 2) = -5 / 64$.
4. **Linear-perturbation barrier for $C_5$ at $p = 1 / 2$**: every symmetric kernel $\Delta$ on
   $([0, 1], \mathrm{volume})$ with $\rho(\Delta) = 0$ (`Δ.meanDegree = 0`) and $\Delta \not\equiv
   0$ a.e. satisfies $\rho_{C_5}(W_{1/2} + \varepsilon \Delta) \le \mathrm{rand}(C_5, 1 / 2) -
   c \varepsilon^4$ for all $|\varepsilon| \le \varepsilon_0$ (and strict inequality for
   $0 < |\varepsilon| \le \varepsilon_0$).

## Main declarations

- `Papers.arxiv_2306_13014.subgraphSplitCount_eq_sub_of_iso_compl`,
  `Papers.arxiv_2306_13014.expansionPoly_eval_half_eq_zero_of_iso_compl_of_odd`,
  `Papers.arxiv_2306_13014.iso_compl_cycleGraph_five`,
  `Papers.arxiv_2306_13014.expansionPoly_cycleGraph_five_eval_half_of_odd`
- `Papers.arxiv_2306_13014.kernelHomDensity_starGraph_two`,
  `Papers.arxiv_2306_13014.kernelHomDensity_starGraph_two_nonneg`,
  `Papers.arxiv_2306_13014.kernelHomDensity_starGraph_two_eq_zero_iff`,
  `Papers.arxiv_2306_13014.kernelHomDensity_cycleGraph_four_pos`
- `Papers.arxiv_2306_13014.subgraphSplitCount_cycleGraph_five_cherry`,
  `Papers.arxiv_2306_13014.expansionPoly_cycleGraph_five_cherry_eval_half`,
  `Papers.arxiv_2306_13014.subgraphSplitCount_cycleGraph_five_cycleFour`,
  `Papers.arxiv_2306_13014.expansionPoly_cycleGraph_five_cycleFour_eval_half`
- `Papers.arxiv_2306_13014.exists_linear_perturbation_upper_bound_cycleGraph_five`,
  `Papers.arxiv_2306_13014.exists_linear_perturbation_strict_upper_bound_cycleGraph_five`,
  `Papers.arxiv_2306_13014.universalLinearKernel_not_ae_zero`,
  `Papers.arxiv_2306_13014.exists_nonZero_zeroEdgeDensity_kernel`

## Source correspondence

- Section 1 (`main.tex`, lines 206–208): strict local optimality of
  $W_{1/2}$ for $C_5$ along every linear ray
  (`exists_linear_perturbation_strict_upper_bound_cycleGraph_five`).
- Section 2 (`main.tex`, lines 247–249, 307–329):
  `\label{fact:C5}` (`exists_linear_perturbation_upper_bound_cycleGraph_five`),
  `\label{eq:P_2-count}` (`kernelHomDensity_starGraph_two`),
  `\label{eq:fourth-expansion}` (used in `exists_linear_perturbation_upper_bound_cycleGraph_five`).

## Formalization notes

- In Section 2.2 (`main.tex`, lines 316 and 325–326,
  `arXiv:2306.13014`), line 316 transcribes $P_{P_2, C_5}(1 / 2) = -5 / 128$ as $-5 / 32$, and
  lines 325–326 list $n_2(C_4, C_5) = 0$ and $P_{C_4, C_5}(1 / 2) = -5 / 32$, omitting the five
  crossed $4$-cycles in $K_5$. Including them yields $n_2(C_4, C_5) = 5$ and
  $P_{C_4, C_5}(1 / 2) = -5 / 64 < 0$ (`subgraphSplitCount_cycleGraph_five_cycleFour`,
  `expansionPoly_cycleGraph_five_cycleFour_eval_half`); Proposition 2.2 holds
  unchanged.
- In Section 1 (`main.tex`, lines 206–207), strict inequality
  $\rho_{C_5}(W_{1/2} + \delta \Delta) < \rho_{C_5}(W_{1/2})$ requires $\delta \ne 0$
  (`exists_linear_perturbation_strict_upper_bound_cycleGraph_five` states $0 < |\varepsilon| \le
  \varepsilon_0$).
-/

public section

noncomputable section

open Finset Filter MeasureTheory Set SimpleGraph TauCeti.DenseGraphLimits

open scoped Polynomial Topology unitInterval

namespace Papers.arxiv_2306_13014

section CycleFiveLimitation

private def isoComplSymm {V : Type*} {F : SimpleGraph V} (φ : F ≃g Fᶜ) : F ≃g Fᶜ where
  toEquiv := φ.toEquiv.symm
  map_rel_iff' {a b} := by
    by_cases hab : a = b
    · subst hab; simp
    · have hne' : φ.toEquiv.symm a ≠ φ.toEquiv.symm b := φ.toEquiv.symm.injective.ne hab
      rw [SimpleGraph.compl_adj, and_iff_right hne', ← φ.map_rel_iff]
      have ha : φ (φ.toEquiv.symm a) = a := φ.apply_symm_apply a
      have hb : φ (φ.toEquiv.symm b) = b := φ.apply_symm_apply b
      rw [ha, hb]
      simp [SimpleGraph.compl_adj, hab]

private theorem map_mem_subgraphEdgeSets_of_iso_compl {V : Type*} [Fintype V]
    {F : SimpleGraph V} (φ : F ≃g Fᶜ) (H : UnlabeledSubgraph V) (j : ℕ)
    {E : Finset (Sym2 V)} (hE : E ∈ subgraphEdgeSets F H j) :
    E.map φ.toEquiv.toEmbedding.sym2Map ∈ subgraphEdgeSets F H (H.edgeCount - j) := by
  classical
  obtain ⟨hsub, hdiag, hne, hmk, hj⟩ := (mem_subgraphEdgeSets F H j).mp hE
  let f : V ↪ V := φ.toEquiv.toEmbedding
  let E' : Finset (Sym2 V) := E.map f.sym2Map
  have hsub' : E' ⊆ (⊤ : SimpleGraph V).edgeFinset := fun e' he' ↦ by
    obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp he'
    induction e using Sym2.ind with
    | _ a b => exact SimpleGraph.mem_edgeFinset.mpr <|
        f.injective.ne (SimpleGraph.mem_edgeFinset.mp (hsub he))
  have hdiag' : ∀ e' ∈ E', ¬ e'.IsDiag :=
    fun e' he' ↦ SimpleGraph.not_isDiag_of_mem_edgeFinset (hsub' he')
  have hne' : E'.Nonempty := hne.map
  have hsup_mem (u : edgeSupport E) : φ u.1 ∈ edgeSupport E' := by
    obtain ⟨e, he, hue⟩ := mem_edgeSupport.mp u.2
    refine mem_edgeSupport.mpr ⟨f.sym2Map e, Finset.mem_map_of_mem _ he, ?_⟩
    induction e using Sym2.ind with
    | _ a b => change φ u.1 ∈ s(φ a, φ b); rcases Sym2.mem_iff.mp hue with h | h <;> simp [h]
  have hsup_inv (v : edgeSupport E') : φ.symm v.1 ∈ edgeSupport E := by
    obtain ⟨_, he', hve'⟩ := mem_edgeSupport.mp v.2
    obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp he'
    refine mem_edgeSupport.mpr ⟨e, he, ?_⟩
    induction e using Sym2.ind with
    | _ a b => rcases (Sym2.mem_iff.mp hve' : v.1 = φ a ∨ v.1 = φ b) with h | h <;> simp [h]
  let ψ : supportGraph E ≃g supportGraph E' :=
    ⟨⟨fun u ↦ ⟨φ u.1, hsup_mem u⟩, fun v ↦ ⟨φ.symm v.1, hsup_inv v⟩,
      fun u ↦ Subtype.ext (φ.symm_apply_apply u.1), fun v ↦ Subtype.ext (φ.apply_symm_apply v.1)⟩,
      fun {u v} ↦ by
        simp only [Equiv.coe_fn_mk, supportGraph_adj, φ.injective.ne_iff]
        refine and_congr_left fun _ ↦ ?_
        change f.sym2Map s(u.1, v.1) ∈ E.map f.sym2Map ↔ s(u.1, v.1) ∈ E
        exact Finset.mem_map' f.sym2Map⟩
  have hmk' : UnlabeledSubgraph.mk E' hdiag' hne' = H :=
    (UnlabeledSubgraph.mk_eq_mk_iff.mpr ⟨ψ.symm⟩).trans hmk
  have hsdiff : E' \ F.edgeFinset = (E ∩ F.edgeFinset).map f.sym2Map := by
    ext e'; rw [Finset.mem_sdiff, Finset.mem_map, Finset.mem_map]; constructor
    · rintro ⟨⟨e, he, rfl⟩, hnotF⟩
      refine ⟨e, Finset.mem_inter.mpr ⟨he, ?_⟩, rfl⟩
      induction e using Sym2.ind with
      | _ a b =>
        exact F.mem_edgeFinset.mpr
          (φ.map_rel_iff.mp ⟨φ.injective.ne (SimpleGraph.mem_edgeFinset.mp (hsub he)),
            fun h ↦ hnotF (F.mem_edgeFinset.mpr h)⟩)
    · rintro ⟨e, heI, rfl⟩
      obtain ⟨he, heF⟩ := Finset.mem_inter.mp heI
      refine ⟨⟨e, he, rfl⟩, ?_⟩
      induction e using Sym2.ind with
      | _ a b =>
        exact fun h ↦ (φ.map_rel_iff.mpr (F.mem_edgeFinset.mp heF)).2 (F.mem_edgeFinset.mp h)
  have hj' : #(E' \ F.edgeFinset) = H.edgeCount - j := by
    rw [hsdiff, Finset.card_map]
    have hcardE : E.card = H.edgeCount := by simpa using congrArg UnlabeledSubgraph.edgeCount hmk
    have := Finset.card_inter_add_card_sdiff E F.edgeFinset; omega
  exact (mem_subgraphEdgeSets F H (H.edgeCount - j)).mpr ⟨hsub', hdiag', hne', hmk', hj'⟩

private theorem map_sym2Map_comp_eq_self {V : Type*} {f₁ f₂ : V ↪ V}
    (hinv : ∀ x : V, f₂ (f₁ x) = x) (E : Finset (Sym2 V)) :
    (E.map f₁.sym2Map).map f₂.sym2Map = E := by
  rw [Finset.map_map]
  have hemb : f₁.sym2Map.trans f₂.sym2Map = Function.Embedding.refl _ := by
    refine Function.Embedding.ext fun e ↦ ?_
    induction e using Sym2.ind with
    | _ a b => exact Sym2.eq_iff.mpr (Or.inl ⟨hinv a, hinv b⟩)
  rw [hemb, Finset.map_refl]

/-- Self-complementary split-count symmetry: if `F ≃g Fᶜ` and `j ≤ H.edgeCount`, then
`subgraphSplitCount F H j = subgraphSplitCount F H (H.edgeCount - j)`. -/
theorem subgraphSplitCount_eq_sub_of_iso_compl {V : Type*} [Fintype V] {F : SimpleGraph V}
    (hF : Nonempty (F ≃g Fᶜ)) (H : UnlabeledSubgraph V) {j : ℕ} (hj : j ≤ H.edgeCount) :
    subgraphSplitCount F H j = subgraphSplitCount F H (H.edgeCount - j) := by
  classical
  obtain ⟨φ⟩ := hF
  let φ' : F ≃g Fᶜ := isoComplSymm φ
  rw [subgraphSplitCount_def, subgraphSplitCount_def]
  exact Finset.card_nbij'
    (fun E ↦ E.map φ.toEquiv.toEmbedding.sym2Map)
    (fun E' ↦ E'.map φ'.toEquiv.toEmbedding.sym2Map)
    (fun E hE ↦ map_mem_subgraphEdgeSets_of_iso_compl φ H j hE)
    (fun E' hE' ↦ by simpa [Nat.sub_sub_self hj] using
      map_mem_subgraphEdgeSets_of_iso_compl φ' H (H.edgeCount - j) hE')
    (fun E _ ↦ map_sym2Map_comp_eq_self φ.symm_apply_apply E)
    (fun E' _ ↦ map_sym2Map_comp_eq_self φ.apply_symm_apply E')

/-- For any self-complementary graph `F` and any `H` with `Odd H.edgeCount`,
`(expansionPoly F H).eval (1 / 2) = 0`. -/
theorem expansionPoly_eval_half_eq_zero_of_iso_compl_of_odd {V : Type*} [Fintype V]
    {F : SimpleGraph V} (hF : Nonempty (F ≃g Fᶜ)) {H : UnlabeledSubgraph V}
    (hodd : Odd H.edgeCount) :
    (expansionPoly F H).eval (1 / 2) = 0 := by
  rw [expansionPoly_eval_eq_div F H (by norm_num) (by norm_num)]
  have hterm (j : ℕ) (hj : j ∈ Finset.range (H.edgeCount + 1)) :
      (1 - (1 / 2 : ℝ)) ^ (H.edgeCount - j) * (-(1 / 2 : ℝ)) ^ j *
          (subgraphSplitCount F H j : ℝ) =
        (1 / 2 : ℝ) ^ H.edgeCount * ((-1 : ℝ) ^ j * (subgraphSplitCount F H j : ℝ)) := by
    have hj_le : j ≤ H.edgeCount := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num,
      show (-(1 / 2 : ℝ)) ^ j = (-1 : ℝ) ^ j * (1 / 2 : ℝ) ^ j by rw [← mul_pow]; norm_num,
      show (1 / 2 : ℝ) ^ (H.edgeCount - j) * ((-1 : ℝ) ^ j * (1 / 2 : ℝ) ^ j) *
          (subgraphSplitCount F H j : ℝ) =
        ((1 / 2 : ℝ) ^ (H.edgeCount - j) * (1 / 2 : ℝ) ^ j) *
          ((-1 : ℝ) ^ j * (subgraphSplitCount F H j : ℝ)) by ring,
      ← pow_add, Nat.sub_add_cancel hj_le]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  let f (j : ℕ) : ℝ := (-1 : ℝ) ^ j * (subgraphSplitCount F H j : ℝ)
  have hrefl : ∑ j ∈ Finset.range (H.edgeCount + 1), f (H.edgeCount - j) =
      ∑ j ∈ Finset.range (H.edgeCount + 1), f j := by
    simpa [Nat.add_sub_cancel] using Finset.sum_range_reflect f (H.edgeCount + 1)
  have hneg : ∑ j ∈ Finset.range (H.edgeCount + 1), f (H.edgeCount - j) =
      -(∑ j ∈ Finset.range (H.edgeCount + 1), f j) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ H.edgeCount := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    dsimp only [f]; rw [← subgraphSplitCount_eq_sub_of_iso_compl hF H hj_le]
    have hprod : (-1 : ℝ) ^ (H.edgeCount - j) * (-1 : ℝ) ^ j = -1 := by
      rw [← pow_add, Nat.sub_add_cancel hj_le, hodd.neg_one_pow]
    have hsq : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by
      rw [← pow_add, ← two_mul]; exact Even.neg_one_pow ⟨j, by ring⟩
    have hpow : (-1 : ℝ) ^ (H.edgeCount - j) = -((-1 : ℝ) ^ j) := by
      calc (-1 : ℝ) ^ (H.edgeCount - j)
          = (-1 : ℝ) ^ (H.edgeCount - j) * ((-1 : ℝ) ^ j * (-1 : ℝ) ^ j) := by rw [hsq, mul_one]
        _ = ((-1 : ℝ) ^ (H.edgeCount - j) * (-1 : ℝ) ^ j) * (-1 : ℝ) ^ j := by ring
        _ = -((-1 : ℝ) ^ j) := by rw [hprod, neg_one_mul]
    rw [hpow, neg_mul]
  have hS : ∑ j ∈ Finset.range (H.edgeCount + 1), f j = 0 := by linarith
  change _ * ((1 / 2 : ℝ) ^ H.edgeCount * ∑ j ∈ Finset.range (H.edgeCount + 1), f j) = 0
  rw [hS, mul_zero, mul_zero]

/-- Explicit self-complementary isomorphism `i ↦ 2 * i` from $C_5$ to $C_5^{\mathrm{c}}$. -/
def iso_compl_cycleGraph_five : SimpleGraph.cycleGraph 5 ≃g (SimpleGraph.cycleGraph 5)ᶜ :=
  ⟨⟨(2 * ·), (3 * ·), fun i ↦ by fin_cases i <;> decide, fun i ↦ by fin_cases i <;> decide⟩,
    fun {i j} ↦ by fin_cases i <;> fin_cases j <;> decide⟩

/-- $C_5$ is self-complementary. -/
theorem nonempty_iso_compl_cycleGraph_five :
    Nonempty (SimpleGraph.cycleGraph 5 ≃g (SimpleGraph.cycleGraph 5)ᶜ) :=
  ⟨iso_compl_cycleGraph_five⟩

/-- For any `H : UnlabeledSubgraph (Fin 5)` with `Odd H.edgeCount`,
`(expansionPoly (SimpleGraph.cycleGraph 5) H).eval (1 / 2) = 0`. -/
theorem expansionPoly_cycleGraph_five_eval_half_of_odd {H : UnlabeledSubgraph (Fin 5)}
    (hodd : Odd H.edgeCount) :
    (expansionPoly (SimpleGraph.cycleGraph 5) H).eval (1 / 2) = 0 :=
  expansionPoly_eval_half_eq_zero_of_iso_compl_of_odd nonempty_iso_compl_cycleGraph_five hodd

/-- Integral formula for the cherry ($P_2 = \mathrm{starGraph}\ 0$) homomorphism density in `Δ`. -/
theorem kernelHomDensity_starGraph_two (Δ : SymmKernel I (volume : Measure I)) :
    kernelHomDensity (SimpleGraph.starGraph (0 : Fin 3)) Δ =
      ∫ x : I, (∫ y : I, Δ x y ∂volume) ^ 2 ∂volume := by
  have hedge : (SimpleGraph.starGraph (0 : Fin 3)).edgeFinset = {s(0, 1), s(0, 2)} := by decide
  have hint_prod : Integrable
      (fun p : I × I × I ↦
        ∏ e ∈ (SimpleGraph.starGraph (0 : Fin 3)).edgeFinset, Δ.edgeFactor ![p.1, p.2.1, p.2.2] e)
      ((volume : Measure I).prod (volume.prod volume)) := by
    have hmp := (TauCeti.measurePreserving_finThreeArrow (volume : Measure I)).symm
    simpa only [Function.comp_def, TauCeti.finThreeArrow_symm_apply] using
      hmp.integrable_comp_of_integrable (SymmKernel.integrable_prod_edgeFactor
        (SimpleGraph.starGraph (0 : Fin 3)).edgeFinset fun _ ↦ Δ)
  have hpt (p : I × I × I) :
      (∏ e ∈ (SimpleGraph.starGraph (0 : Fin 3)).edgeFinset,
          Δ.edgeFactor ![p.1, p.2.1, p.2.2] e) = Δ p.1 p.2.1 * Δ p.1 p.2.2 := by
    rw [hedge, Finset.prod_pair (by decide)]; simp [SymmKernel.edgeFactor_mk]
  have hint := hint_prod.congr (ae_of_all _ hpt)
  rw [kernelHomDensity_fin_three, integral_congr_ae (ae_of_all _ hpt), integral_prod _ hint]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by
    dsimp only; rw [integral_prod_mul (fun y : I ↦ Δ x y) (fun z : I ↦ Δ x z), sq])

/-- The cherry homomorphism density $t(P_2, \Delta)$ is nonnegative for every kernel `Δ`. -/
theorem kernelHomDensity_starGraph_two_nonneg (Δ : SymmKernel I (volume : Measure I)) :
    0 ≤ kernelHomDensity (SimpleGraph.starGraph (0 : Fin 3)) Δ := by
  rw [kernelHomDensity_starGraph_two]; exact integral_nonneg fun _ ↦ sq_nonneg _

/-- $t(P_2, \Delta) = 0$ if and only if `Δ` is $0$-regular (`Δ.IsRegularOf 0`). -/
theorem kernelHomDensity_starGraph_two_eq_zero_iff (Δ : SymmKernel I (volume : Measure I)) :
    kernelHomDensity (SimpleGraph.starGraph (0 : Fin 3)) Δ = 0 ↔ Δ.IsRegularOf (0 : ℝ) := by
  rw [kernelHomDensity_starGraph_two]; simp_rw [← SymmKernel.degree_def]
  rw [integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) Δ.integrable_degree_sq,
    SymmKernel.isRegularOf_iff]
  exact ⟨fun h ↦ h.mono fun x hx ↦ by dsimp at hx; exact sq_eq_zero_iff.mp hx,
    fun h ↦ h.mono fun x hx ↦ by dsimp; simp [hx]⟩

/-- For any symmetric kernel `Δ` that is not almost-everywhere zero on $I \times I$,
`0 < kernelHomDensity (SimpleGraph.cycleGraph 4) Δ`. -/
theorem kernelHomDensity_cycleGraph_four_pos {Δ : SymmKernel I (volume : Measure I)}
    (hNz : ¬ ∀ᵐ q : I × I ∂((volume : Measure I).prod volume), Δ q.1 q.2 = 0) :
    0 < kernelHomDensity (SimpleGraph.cycleGraph 4) Δ := by
  rw [← Δ.l2sq_pathTwo_eq_kernelHomDensity_cycleGraph_four, Δ.l2sq_pathTwo_eq_boxNormFourPow]
  have hne : boxNormFourPow volume Δ ≠ 0 := by
    rwa [ne_eq, boxNormFourPow_eq_zero_iff_cutNorm_eq_zero, cutNorm_eq_zero_iff]
  exact lt_of_le_of_ne (boxNormFourPow_nonneg volume Δ) hne.symm

/-- Cherry split counts $n_j(P_2, C_5)$ for $j = 0, 1, 2$ equal $(5, 20, 5)$. -/
theorem subgraphSplitCount_cycleGraph_five_cherry :
    let P₂ := UnlabeledSubgraph.cherrySubgraph (by decide : 3 ≤ Fintype.card (Fin 5))
    subgraphSplitCount (SimpleGraph.cycleGraph 5) P₂ 0 = 5 ∧
    subgraphSplitCount (SimpleGraph.cycleGraph 5) P₂ 1 = 20 ∧
    subgraphSplitCount (SimpleGraph.cycleGraph 5) P₂ 2 = 5 := by
  dsimp only; repeat' rw [subgraphSplitCount_cherrySubgraph]
  decide

/-- Exact value $P_{P_2, C_5}(1 / 2) = -5 / 128$. -/
theorem expansionPoly_cycleGraph_five_cherry_eval_half :
    (expansionPoly (SimpleGraph.cycleGraph 5)
      (UnlabeledSubgraph.cherrySubgraph (by decide))).eval (1 / 2) = -5 / 128 := by
  obtain ⟨h0, h1, h2⟩ := subgraphSplitCount_cycleGraph_five_cherry
  rw [expansionPoly_eval_eq_div _ _ (by norm_num) (by norm_num), randInducedDensity_def,
    UnlabeledSubgraph.edgeCount_cherrySubgraph,
    show #(SimpleGraph.cycleGraph 5).edgeFinset = 5 by decide,
    show (Fintype.card (Fin 5)).choose 2 = 10 by decide]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1, h2, Nat.cast_ofNat]
  norm_num

/-- Four-cycle split counts $n_j(C_4, C_5)$ for $j = 0, 1, 2, 3, 4$ equal $(0, 5, 5, 5, 0)$
(in particular $n_2(C_4, C_5) = 5$ from the five crossed $4$-cycles in $K_5$). -/
theorem subgraphSplitCount_cycleGraph_five_cycleFour :
    let C₄ := UnlabeledSubgraph.cycleFourSubgraph (by decide : 4 ≤ Fintype.card (Fin 5))
    subgraphSplitCount (SimpleGraph.cycleGraph 5) C₄ 0 = 0 ∧
    subgraphSplitCount (SimpleGraph.cycleGraph 5) C₄ 1 = 5 ∧
    subgraphSplitCount (SimpleGraph.cycleGraph 5) C₄ 2 = 5 ∧
    subgraphSplitCount (SimpleGraph.cycleGraph 5) C₄ 3 = 5 ∧
    subgraphSplitCount (SimpleGraph.cycleGraph 5) C₄ 4 = 0 := by
  dsimp only; repeat' rw [subgraphSplitCount_cycleFourSubgraph]
  decide

/-- Exact value $P_{C_4, C_5}(1 / 2) = -5 / 64$. -/
theorem expansionPoly_cycleGraph_five_cycleFour_eval_half :
    (expansionPoly (SimpleGraph.cycleGraph 5)
      (UnlabeledSubgraph.cycleFourSubgraph (by decide))).eval (1 / 2) = -5 / 64 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := subgraphSplitCount_cycleGraph_five_cycleFour
  rw [expansionPoly_eval_eq_div _ _ (by norm_num) (by norm_num), randInducedDensity_def,
    UnlabeledSubgraph.edgeCount_cycleFourSubgraph,
    show #(SimpleGraph.cycleGraph 5).edgeFinset = 5 by decide,
    show (Fintype.card (Fin 5)).choose 2 = 10 by decide]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1, h2, h3, h4,
    Nat.cast_zero, Nat.cast_ofNat]
  norm_num

private theorem exists_upper_bound_of_negative_leading_even {V : Type*} [Fintype V]
    (F : SimpleGraph V) (Δ : SymmKernel I (volume : Measure I))
    (H₀ : UnlabeledSubgraph V) (heven : Even H₀.edgeCount) (hle4 : H₀.edgeCount ≤ 4)
    {a : ℝ} (ha_pos : 0 < a)
    (hlead : (expansionPoly F H₀).eval (1 / 2) * H₀.homDensity Δ = -a)
    (hvanish : ∀ H : UnlabeledSubgraph V, H.edgeCount < H₀.edgeCount + 1 → H ≠ H₀ →
      (expansionPoly F H).eval (1 / 2) * H.homDensity Δ = 0) :
    ∃ c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧
      ∀ {ε : ℝ}, |ε| ≤ ε₀ →
        ∃ hmem : ∀ x y : I,
            Graphon.const (volume : Measure I) ⟨1 / 2, by norm_num⟩ x y + (ε • Δ) x y ∈
              Set.Icc (0 : ℝ) 1,
          indHomDensity F
              (addKernel (Graphon.const (volume : Measure I) ⟨1 / 2, by norm_num⟩) (ε • Δ) hmem) ≤
            randInducedDensity F (1 / 2) - c * ε ^ 4 := by
  let pI : I := ⟨1 / 2, by norm_num⟩
  obtain ⟨B, hB⟩ := Δ.exists_bound
  let M : ℝ := max B 1
  have hM1 : 1 ≤ M := le_max_right B 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  obtain ⟨C, hC0, hC⟩ := abs_indHomDensity_addKernel_smul_sub_leading_le F pI Δ H₀
    (Nat.lt_succ_self _) hvanish
  let ε₀ : ℝ := min (1 / (2 * M)) (a / (2 * (C + 1)))
  refine ⟨a / 2, ε₀, half_pos ha_pos,
    lt_min (div_pos zero_lt_one (by positivity)) (div_pos ha_pos (by linarith)), fun {ε} hε ↦ ?_⟩
  have hεM : |ε| ≤ 1 / (2 * M) := hε.trans (min_le_left _ _)
  have hε1 : |ε| ≤ 1 := hεM.trans (div_le_one_of_le₀ (by linarith) (by positivity))
  have hmem := mem_Icc_constGraphon_add_smul (p := pI) (ε := ε)
    (fun x y ↦ (hB x y).trans (le_max_left B 1))
    (by have h1 : |ε| * (2 * M) ≤ 1 := (le_div_iff₀ (by positivity)).mp hεM
        change |ε| * M ≤ min (1 / 2) (1 - 1 / 2)
        have hmin : min (1 / 2 : ℝ) (1 - 1 / 2) = 1 / 2 := by norm_num
        linarith)
  refine ⟨hmem, ?_⟩
  have hhi : indHomDensity F (addKernel (Graphon.const (volume : Measure I) pI) (ε • Δ) hmem) -
      (randInducedDensity F (pI : ℝ) +
        ε ^ H₀.edgeCount * (expansionPoly F H₀).eval (pI : ℝ) * H₀.homDensity Δ) ≤
      C * |ε| ^ (H₀.edgeCount + 1) := (abs_le.mp (hC ε hε1 hmem)).2
  have hCle : C * |ε| ≤ a / 2 := by
    have h1 := (le_div_iff₀ (by linarith)).mp (hε.trans (min_le_right _ _))
    nlinarith [abs_nonneg ε]
  have habs_k : |ε| ^ H₀.edgeCount = ε ^ H₀.edgeCount := heven.pow_abs ε
  have htail : C * |ε| ^ (H₀.edgeCount + 1) ≤ (a / 2) * ε ^ H₀.edgeCount := by
    rw [show C * |ε| ^ (H₀.edgeCount + 1) = (C * |ε|) * |ε| ^ H₀.edgeCount by ring, habs_k]
    exact mul_le_mul_of_nonneg_right hCle (habs_k ▸ pow_nonneg (abs_nonneg ε) _)
  have hpow4 : ε ^ 4 ≤ ε ^ H₀.edgeCount := by
    rw [← Even.pow_abs (by decide : Even 4) ε, ← habs_k]
    exact pow_le_pow_of_le_one (abs_nonneg ε) hε1 hle4
  have hmul4 := mul_le_mul_of_nonneg_left hpow4 (half_pos ha_pos).le
  have hterm : ε ^ H₀.edgeCount * (expansionPoly F H₀).eval (pI : ℝ) * H₀.homDensity Δ =
      -a * ε ^ H₀.edgeCount := by
    change ε ^ H₀.edgeCount * (expansionPoly F H₀).eval (1 / 2) * H₀.homDensity Δ = _
    rw [mul_assoc, hlead]; ring
  rw [hterm] at hhi
  change indHomDensity F (addKernel (Graphon.const (volume : Measure I) pI) (ε • Δ) hmem) ≤
    randInducedDensity F (pI : ℝ) - a / 2 * ε ^ 4
  linarith

/-- **Linear-perturbation barrier for $C_5$ at $p = 1 / 2$**: for every symmetric kernel `Δ` on
$([0, 1], \mathrm{volume})$ with `Δ.meanDegree = 0` that is not almost-everywhere zero,
there exist `c > 0` and `ε₀ > 0` such that for all `|ε| ≤ ε₀`, $W_{1/2} + \varepsilon \Delta$ takes
values in $[0, 1]$ and
$$\rho_{C_5}(W_{1/2} + \varepsilon \Delta) \le \mathrm{rand}(C_5, 1 / 2) - c \varepsilon^4.$$ -/
theorem exists_linear_perturbation_upper_bound_cycleGraph_five
    (Δ : SymmKernel I (volume : Measure I)) (hEdge : Δ.meanDegree = 0)
    (hNz : ¬ ∀ᵐ q : I × I ∂((volume : Measure I).prod volume), Δ q.1 q.2 = 0) :
    ∃ c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧
      ∀ {ε : ℝ}, |ε| ≤ ε₀ →
        ∃ hmem : ∀ x y : I,
            Graphon.const (volume : Measure I) ⟨1 / 2, by norm_num⟩ x y + (ε • Δ) x y ∈
              Set.Icc (0 : ℝ) 1,
          indHomDensity (SimpleGraph.cycleGraph 5)
              (addKernel (Graphon.const (volume : Measure I) ⟨1 / 2, by norm_num⟩) (ε • Δ) hmem) ≤
            randInducedDensity (SimpleGraph.cycleGraph 5) (1 / 2) - c * ε ^ 4 := by
  by_cases hbal : Δ.IsRegularOf (0 : ℝ)
  · let C₄ : UnlabeledSubgraph (Fin 5) := UnlabeledSubgraph.cycleFourSubgraph (by decide)
    have ht₄ := kernelHomDensity_cycleGraph_four_pos hNz
    refine exists_upper_bound_of_negative_leading_even (SimpleGraph.cycleGraph 5) Δ C₄
      (by rw [UnlabeledSubgraph.edgeCount_cycleFourSubgraph]; decide) (by simp [C₄])
      (mul_pos (by norm_num : (0 : ℝ) < 5 / 64) ht₄)
      (by rw [expansionPoly_cycleGraph_five_cycleFour_eval_half,
            UnlabeledSubgraph.homDensity_cycleFourSubgraph]; ring)
      fun H hlt hne ↦ ?_
    have hle4 : H.edgeCount ≤ 4 := by simp [C₄] at hlt; omega
    by_cases hmin : H.minDegree < 2
    · rw [UnlabeledSubgraph.homDensity_eq_zero_of_minDegree_lt_two hmin hbal, mul_zero]
    · have hd2 : 2 ≤ H.minDegree := by omega
      have h3 : 3 ≤ H.edgeCount :=
        (three_le_vertexCount_and_le_edgeCount_of_two_le_minDegree hd2).1.trans
          (three_le_vertexCount_and_le_edgeCount_of_two_le_minDegree hd2).2
      rcases (by omega : H.edgeCount = 3 ∨ H.edgeCount = 4) with he3 | he4
      · rw [expansionPoly_cycleGraph_five_eval_half_of_odd (he3 ▸ by decide), zero_mul]
      · exact absurd (eq_cycleFourSubgraph_of_edgeCount_eq_four (by decide) he4 hd2) hne
  · let P₂ : UnlabeledSubgraph (Fin 5) := UnlabeledSubgraph.cherrySubgraph (by decide)
    have ht₂_ne : kernelHomDensity (SimpleGraph.starGraph (0 : Fin 3)) Δ ≠ 0 :=
      mt (kernelHomDensity_starGraph_two_eq_zero_iff Δ).mp hbal
    have ht₂ := lt_of_le_of_ne (kernelHomDensity_starGraph_two_nonneg Δ) ht₂_ne.symm
    refine exists_upper_bound_of_negative_leading_even (SimpleGraph.cycleGraph 5) Δ P₂
      (by rw [UnlabeledSubgraph.edgeCount_cherrySubgraph]; decide) (by simp [P₂])
      (mul_pos (by norm_num : (0 : ℝ) < 5 / 128) ht₂)
      (by rw [expansionPoly_cycleGraph_five_cherry_eval_half,
            UnlabeledSubgraph.homDensity_cherrySubgraph]; ring)
      fun H hlt hne ↦ ?_
    have hle2 : H.edgeCount ≤ 2 := by simp [P₂] at hlt; omega
    have hpos : 1 ≤ H.edgeCount := H.edgeCount_pos
    rcases (by omega : H.edgeCount = 1 ∨ H.edgeCount = 2) with he1 | he2
    · rw [homDensity_eq_meanDegree_of_edgeCount_eq_one he1 Δ, hEdge, mul_zero]
    · rcases vertexCount_eq_three_or_four_of_edgeCount_eq_two he2 with hv3 | hv4
      · exact absurd
          (eq_cherrySubgraph_of_edgeCount_eq_two_of_vertexCount_eq_three (by decide) he2 hv3) hne
      · rw [homDensity_eq_sq_meanDegree_of_edgeCount_eq_two_of_vertexCount_eq_four
            he2 hv4 Δ, hEdge]; ring

/-- Strict linear-line local-maximum corollary for $C_5$ at $p = 1 / 2$: for every non-zero
symmetric kernel `Δ` with `Δ.meanDegree = 0`, $W_{1/2}$ strictly dominates
$W_{1/2} + \varepsilon \Delta$ whenever $0 < |\varepsilon| \le \varepsilon_0$. -/
theorem exists_linear_perturbation_strict_upper_bound_cycleGraph_five
    (Δ : SymmKernel I (volume : Measure I)) (hEdge : Δ.meanDegree = 0)
    (hNz : ¬ ∀ᵐ q : I × I ∂((volume : Measure I).prod volume), Δ q.1 q.2 = 0) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ {ε : ℝ}, 0 < |ε| → |ε| ≤ ε₀ →
        ∃ hmem : ∀ x y : I,
            Graphon.const (volume : Measure I) ⟨1 / 2, by norm_num⟩ x y + (ε • Δ) x y ∈
              Set.Icc (0 : ℝ) 1,
          indHomDensity (SimpleGraph.cycleGraph 5)
              (addKernel (Graphon.const (volume : Measure I) ⟨1 / 2, by norm_num⟩) (ε • Δ) hmem) <
            randInducedDensity (SimpleGraph.cycleGraph 5) (1 / 2) := by
  obtain ⟨c, ε₀, hc, hε₀, hbound⟩ :=
    exists_linear_perturbation_upper_bound_cycleGraph_five Δ hEdge hNz
  refine ⟨ε₀, hε₀, fun {ε} hε_pos hε_le ↦ ?_⟩
  obtain ⟨hmem, hle⟩ := hbound hε_le
  have hpow4_pos : 0 < ε ^ 4 := by
    rw [← Even.pow_abs (by decide : Even 4) ε]; exact pow_pos hε_pos 4
  exact ⟨hmem, hle.trans_lt (by linarith [mul_pos hc hpow4_pos])⟩

/-- `universalLinearKernel` is not almost-everywhere zero on `[0, 1]^2`. -/
theorem universalLinearKernel_not_ae_zero :
    ¬ ∀ᵐ q : I × I ∂((volume : Measure I).prod volume), universalLinearKernel q.1 q.2 = 0 := by
  intro hzero
  have hzero_sq :
      (∫ q : I × I, universalLinearKernel q.1 q.2 ^ 2 ∂((volume : Measure I).prod volume)) = 0 :=
    integral_eq_zero_of_ae (hzero.mono fun q hq ↦ by simp [hq])
  have hmp := (TauCeti.unitInterval.measurePreserving_cellFin (m := 3)).prod
    (TauCeti.unitInterval.measurePreserving_cellFin (m := 3))
  let g : Fin 3 × Fin 3 → ℝ := fun p ↦ universalLinearMatrix p.1 p.2 ^ 2
  have hpos :
      (∫ q : I × I, universalLinearKernel q.1 q.2 ^ 2 ∂((volume : Measure I).prod volume)) =
        10 / 9 := by
    have heq : (fun q : I × I ↦ universalLinearKernel q.1 q.2 ^ 2) =
        fun q : I × I ↦ g (Prod.map (TauCeti.unitInterval.cellFin 3)
          (TauCeti.unitInterval.cellFin 3) q) := by
      ext q; simp [g, universalLinearKernel_apply]
    rw [heq, ← integral_map hmp.measurable.aemeasurable
        (measurable_of_countable g).aestronglyMeasurable,
      hmp.map_eq, integral_prod _ Integrable.of_finite, integral_fintype Integrable.of_finite]
    simp_rw [integral_fintype Integrable.of_finite]
    simp only [g, Fin.sum_univ_three, ProbabilityTheory.uniformOn_univ, measureReal_def,
      universalLinearMatrix_def]
    norm_num
  linarith

/-- Non-vacuity witness for the $C_5$ linear-perturbation barrier: `universalLinearKernel` has
mean degree `0` and is not almost-everywhere zero. -/
theorem exists_nonZero_zeroEdgeDensity_kernel :
    ∃ Δ : SymmKernel I (volume : Measure I),
      Δ.meanDegree = 0 ∧
      ¬ ∀ᵐ q : I × I ∂((volume : Measure I).prod volume), Δ q.1 q.2 = 0 :=
  ⟨universalLinearKernel, meanDegree_universalLinearKernel,
    universalLinearKernel_not_ae_zero⟩

end CycleFiveLimitation

end Papers.arxiv_2306_13014

end
