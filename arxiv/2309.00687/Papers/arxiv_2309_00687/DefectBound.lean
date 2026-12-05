module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Márton Erdélyi, Pál Hegedűs, Sándor Z.
   Kiss, Gábor P. Nagy, "On Linear Codes with Random Multiplier Vectors and the Maximum Trace
   Dimension Property", arXiv:2309.00687 (v1), https://arxiv.org/abs/2309.00687v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_00687.TraceCode
public import TauCeti.InformationTheory.Coding.Weight.Enumerator

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.InformationTheory.Coding.Duality

/-!
# Singleton Defect Bound for Maximum Trace Dimension and Random Alternant Codes

This module formalizes Section 4, Section 5, and the main Singleton defect probability bound from
Section 1 of M. Erdélyi, P. Hegedűs, S. Z. Kiss, and G. P. Nagy,
*On Linear Codes with Random Multiplier Vectors and the Maximum Trace Dimension Property*
(`arXiv:2309.00687v1`).

## Main declarations

* `Papers.arxiv_2309_00687.singletonDefect`, `Papers.arxiv_2309_00687.dualWeightDist`,
  `Papers.arxiv_2309_00687.lambdaMoment`, `Papers.arxiv_2309_00687.submatrixRankCount`:
  Singleton defect $h(C) = n + 1 - k - d$, dual weight distribution $B_w(C)$, weighted dual weight
  enumerator moment $\lambda(C)$, and generator submatrix rank counts $N_G(v, r)$.
* `Papers.arxiv_2309_00687.lambdaMoment_eq_avg_pow_codim`,
  `Papers.arxiv_2309_00687.pow_sub_mul_le_lambdaMoment`,
  `Papers.arxiv_2309_00687.maxTraceDimProb_ge_of_lambdaMoment_le`:
  Section 5 Propositions 3 and 4 expressing $\lambda(C)$ as the average over multiplier vectors of
  $|F|^{n - \dim_F(\mathrm{Tr}(C_{\bm{a}}))}$ and bounding $P_C$ from below in terms of upper bounds
  on $\lambda(C)$.
* `Papers.arxiv_2309_00687.sum_choose_mul_dualWeightDist_eq_sum_submatrixRankCount`,
  `Papers.arxiv_2309_00687.lambdaMoment_eq_sum_submatrixRankCount`:
  the Meneghetti–Pellegrini–Sala identity relating $B_s(C)$ to $N_G(v, r)$ and Section 5
  Proposition 5 expressing $\lambda(C)$ in terms of $N_G(v, r)$.
* `Papers.arxiv_2309_00687.rank_submatrix_eq_finrank_of_ge`,
  `Papers.arxiv_2309_00687.card_le_rank_submatrix_add_singletonDefect`,
  `Papers.arxiv_2309_00687.sum_submatrixRankCount_mul_pow_eq_of_ge`,
  `Papers.arxiv_2309_00687.sum_submatrixRankCount_mul_pow_le_of_lt`,
  `Papers.arxiv_2309_00687.lambdaMoment_le_pow_add_sub`:
  submatrix rank bounds from Singleton defect and the moment bound
  $\lambda(C) \le q^{n - mk} + (q^{mh} - q^{-mk})$.
* `Papers.arxiv_2309_00687.maxTraceDimProb_ge_one_sub_of_singletonDefect`,
  `Papers.arxiv_2309_00687.maxTraceDimProb_pos_of_mul_le_card`,
  `Papers.arxiv_2309_00687.mul_finrank_add_singletonDefect_le_iff_minDist`,
  `Papers.arxiv_2309_00687.one_half_le_maxTraceDimProb`:
  Theorem 1 lower bound on $P_C$ in terms of the Singleton defect $h$, positivity when
  $n \ge m(k + h)$ (equivalently $d \ge n(1 - 1/m) + 1$), and the $P_C \ge 1/2$ guarantee whenever
  $(q, n) \ne (2, m(h + k))$.
* `Papers.arxiv_2309_00687.alternantMinDimMultipliers`,
  `Papers.arxiv_2309_00687.alternantMinDimMultipliers_prob_ge`,
  `Papers.arxiv_2309_00687.randomAlternantMinDimProb`,
  `Papers.arxiv_2309_00687.randomAlternantMinDimProb_ge`:
  Section 4 Definition 2 and Proposition 2 on the probability that a random alternant code
  $\mathcal{A}_k(\bm{x}, \bm{a})$ attains minimal dimension $n - mk$.

## Source correspondence

* Section 1 (`max_trace_dim_0809.tex`, lines 98–113):
  `singletonDefect`, `maxTraceDimProb_ge_one_sub_of_singletonDefect` (Theorem 1),
  `maxTraceDimProb_pos_of_mul_le_card`, `mul_finrank_add_singletonDefect_le_iff_minDist`,
  `one_half_le_maxTraceDimProb`.
* Section 4 (`max_trace_dim_0809.tex`, lines 332–350):
  `randomAlternantMinDimProb` (Definition 2), `alternantMinDimMultipliers_prob_ge`,
  `randomAlternantMinDimProb_ge` (Proposition 2).
* Section 5 (`max_trace_dim_0809.tex`, lines 352–491):
  `dualWeightDist`, `lambdaMoment`, `submatrixRankCount` (Definition 3),
  `lambdaMoment_eq_avg_pow_codim` (Proposition 3), `pow_sub_mul_le_lambdaMoment`,
  `maxTraceDimProb_ge_of_lambdaMoment_le` (Proposition 4),
  `sum_choose_mul_dualWeightDist_eq_sum_submatrixRankCount`,
  `lambdaMoment_eq_sum_submatrixRankCount` (Proposition 5),
  `sum_submatrixRankCount_mul_pow_eq_of_ge`, `sum_submatrixRankCount_mul_pow_le_of_lt`,
  `lambdaMoment_le_pow_add_sub`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Matrix Submodule TauCeti
open scoped BigOperators

namespace Papers.arxiv_2309_00687

/-! ### Singleton defect, dual weight distribution, weighted moment, and submatrix rank counts -/

section Definitions

/-- The **Singleton defect** $h(C) = n + 1 - k - d$ of an $E$-linear code $C \le (\iota \to E)$,
measuring the gap between the code parameters $[n, k, d]$ and the linear Singleton bound
$k + d \le n + 1$. -/
def singletonDefect {E ι : Type*} [Field E] [DecidableEq E] [Fintype ι] (C : LinearCode E ι) : ℕ :=
  Fintype.card ι + 1 - Module.finrank E C - (C : Set (ι → E)).hammingMinDist

/-- Defining equation for `singletonDefect`. -/
theorem singletonDefect_def {E ι : Type*} [Field E] [DecidableEq E] [Fintype ι]
    (C : LinearCode E ι) :
    singletonDefect C =
      Fintype.card ι + 1 - Module.finrank E C - (C : Set (ι → E)).hammingMinDist := (rfl)

/-- For a nonzero linear code $C \ne \perp$, $k + h = n + 1 - d$. -/
theorem finrank_add_singletonDefect_eq {E ι : Type*} [Field E] [DecidableEq E] [Fintype ι]
    {C : LinearCode E ι} (hC : C ≠ ⊥) :
    Module.finrank E C + singletonDefect C =
      Fintype.card ι + 1 - (C : Set (ι → E)).hammingMinDist := by
  have hsb := TauCeti.finrank_add_hammingMinDist_le_card_add_one hC
  rw [singletonDefect_def]; omega

/-- For a nonzero linear code $C \ne \perp$, $k + h + d = n + 1$. -/
theorem finrank_add_singletonDefect_add_hammingMinDist_eq {E ι : Type*}
    [Field E] [DecidableEq E] [Fintype ι] {C : LinearCode E ι} (hC : C ≠ ⊥) :
    Module.finrank E C + singletonDefect C + (C : Set (ι → E)).hammingMinDist =
      Fintype.card ι + 1 := by
  have hsb := TauCeti.finrank_add_hammingMinDist_le_card_add_one hC
  rw [singletonDefect_def]; omega

/-- Every nonzero linear code $C \ne \perp$ has positive minimum Hamming distance $1 \le d$. -/
theorem one_le_hammingMinDist_of_ne_bot {E ι : Type*} [Field E] [DecidableEq E] [Fintype ι]
    {C : LinearCode E ι} (hC : C ≠ ⊥) : 1 ≤ (C : Set (ι → E)).hammingMinDist := by
  have hnt : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hC
  obtain ⟨x, y, hxy⟩ := exists_pair_ne C
  exact Set.hammingMinDist_pos_iff.mpr ⟨x.1, x.2, y.1, y.2, Subtype.coe_injective.ne hxy⟩

/-- For a nonzero linear code $C \ne \perp$, $k + h \le n$. -/
theorem finrank_add_singletonDefect_le_card {E ι : Type*} [Field E] [DecidableEq E] [Fintype ι]
    {C : LinearCode E ι} (hC : C ≠ ⊥) :
    Module.finrank E C + singletonDefect C ≤ Fintype.card ι := by
  have hsum := finrank_add_singletonDefect_add_hammingMinDist_eq hC
  have hd := one_le_hammingMinDist_of_ne_bot hC
  omega

/-- A nonzero linear code $C \ne \perp$ has Singleton defect $0$ if and only if it is MDS. -/
theorem singletonDefect_eq_zero_iff_isMDS {E ι : Type*} [Field E] [DecidableEq E] [Fintype ι]
    {C : LinearCode E ι} (hC : C ≠ ⊥) : singletonDefect C = 0 ↔ TauCeti.IsMDS C := by
  have hsb := TauCeti.finrank_add_hammingMinDist_le_card_add_one hC
  rw [TauCeti.isMDS_iff_of_ne_bot hC, singletonDefect_def]; omega

/-- Every Maximum Distance Separable linear code has Singleton defect $0$. -/
theorem singletonDefect_eq_zero_of_isMDS {E ι : Type*} [Field E] [DecidableEq E] [Fintype ι]
    {C : LinearCode E ι} (hC : TauCeti.IsMDS C) : singletonDefect C = 0 :=
  (singletonDefect_eq_zero_iff_isMDS hC.ne_bot).mpr hC

/-- Coordinatewise multiplier rescaling preserves the Singleton defect: $h(C_{\bm{a}}) = h(C)$. -/
@[simp, grind =]
theorem singletonDefect_multiplierCode {E ι : Type*} [Field E] [DecidableEq E] [Fintype ι]
    (C : LinearCode E ι) (a : ι → Eˣ) :
    singletonDefect (multiplierCode C a) = singletonDefect C := by simp [singletonDefect_def]

/-- The **dual weight distribution** $B_w(C) = |\{c \in C^\perp \mid \mathrm{wt}(c) = w\}|$ of a
linear code $C \le (\iota \to E)$, defined as the weight distribution of $C^\perp$. -/
def dualWeightDist {E ι : Type*} [Field E] [DecidableEq E] [Fintype ι]
    (C : LinearCode E ι) (w : ℕ) : ℕ :=
  (C.euclideanDual : Set (ι → E)).weightDistribution w

/-- Defining equation for `dualWeightDist`. -/
theorem dualWeightDist_def {E ι : Type*} [Field E] [DecidableEq E] [Fintype ι]
    (C : LinearCode E ι) (w : ℕ) :
    dualWeightDist C w = (C.euclideanDual : Set (ι → E)).weightDistribution w := (rfl)

/-- At weight $w = 0$, the dual weight distribution satisfies $B_0(C) = 1$. -/
@[simp, grind =]
theorem dualWeightDist_zero {E ι : Type*} [Field E] [DecidableEq E] [Fintype ι]
    (C : LinearCode E ι) : dualWeightDist C 0 = 1 :=
  Set.weightDistribution_zero C.euclideanDual.zero_mem

/-- For $w > |\iota|$, the dual weight distribution vanishes: $B_w(C) = 0$. -/
theorem dualWeightDist_eq_zero_of_card_lt {E ι : Type*} [Field E] [DecidableEq E] [Fintype ι]
    (C : LinearCode E ι) {w : ℕ} (hw : Fintype.card ι < w) : dualWeightDist C w = 0 :=
  Set.weightDistribution_eq_zero_of_card_lt hw

/-- Fiberwise summation identity for `dualWeightDist`: summing $B_w(C) f(w)$ over $0 \le w \le n$
equals summing $f(\mathrm{wt}(c))$ over all dual codewords $c \in C^\perp$. -/
private theorem sum_dualWeightDist_mul_eq_sum_euclideanDual
    {E ι : Type*} [Field E] [Finite E] [DecidableEq E] [Fintype ι]
    (C : LinearCode E ι) {R : Type*} [CommSemiring R] (f : ℕ → R) :
    ∑ w ∈ Finset.range (Fintype.card ι + 1), (dualWeightDist C w : R) * f w =
      ∑ c ∈ (Set.toFinite (C.euclideanDual : Set (ι → E))).toFinset, f (hammingNorm c) := by
  have hC : (C.euclideanDual : Set (ι → E)).Finite := Set.toFinite _
  rw [← Finset.sum_fiberwise_of_maps_to (g := hammingNorm)
    (t := Finset.range (Fintype.card ι + 1))
    fun x _ ↦ Finset.mem_range_succ_iff.mpr hammingNorm_le_card_fintype]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Finset.sum_congr rfl fun c hc ↦ by rw [(Finset.mem_filter.mp hc).2], Finset.sum_const,
    nsmul_eq_mul, dualWeightDist_def, Set.weightDistribution_eq_card_filter hC]

/-- The **weighted dual weight enumerator moment**
$$\lambda(C) = \sum_{w=0}^n B_w(C) \left(\frac{|F| - 1}{|E| - 1}\right)^w$$
of an $E$-linear code $C \le (\iota \to E)$ relative to a subfield $F \le E$. -/
def lambdaMoment (F : Type*) {E ι : Type*} [Fintype F] [Field E] [Fintype E]
    [DecidableEq E] [Fintype ι] (C : LinearCode E ι) : ℝ :=
  ∑ w ∈ Finset.range (Fintype.card ι + 1),
    (dualWeightDist C w : ℝ) * (((Fintype.card F : ℝ) - 1) / ((Fintype.card E : ℝ) - 1)) ^ w

/-- Defining equation for `lambdaMoment`. -/
theorem lambdaMoment_def (F : Type*) {E ι : Type*} [Fintype F] [Field E] [Fintype E]
    [DecidableEq E] [Fintype ι] (C : LinearCode E ι) :
    lambdaMoment F C =
      ∑ w ∈ Finset.range (Fintype.card ι + 1),
        (dualWeightDist C w : ℝ) *
          (((Fintype.card F : ℝ) - 1) / ((Fintype.card E : ℝ) - 1)) ^ w := (rfl)

/-- The **column-submatrix rank count** $N_G(v, r)$ of a matrix $G \in E^{\rho \times \iota}$: the
number of $v$-element column subsets $S \subseteq \iota$ for which the $\rho \times S$ submatrix
$G|_{\rho \times S}$ has rank $r$. -/
def submatrixRankCount {E ρ ι : Type*} [Field E] [Fintype ι]
    (G : Matrix ρ ι E) (v r : ℕ) : ℕ :=
  (Finset.univ.filter fun S : Finset ι ↦
    S.card = v ∧ (G.submatrix id (Subtype.val : S → ι)).rank = r).card

/-- Defining equation for `submatrixRankCount`. -/
theorem submatrixRankCount_def {E ρ ι : Type*} [Field E] [Fintype ι]
    (G : Matrix ρ ι E) (v r : ℕ) :
    submatrixRankCount G v r =
      (Finset.univ.filter fun S : Finset ι ↦
        S.card = v ∧ (G.submatrix id (Subtype.val : S → ι)).rank = r).card := (rfl)

/-- The rank of any $\rho \times S$ column submatrix is at most $|S|$. -/
private theorem rank_submatrix_le_card {E ρ ι : Type*} [Field E] (G : Matrix ρ ι E) (S : Finset ι) :
    (G.submatrix id (Subtype.val : S → ι)).rank ≤ S.card := by
  simpa using Matrix.rank_le_card_width (G.submatrix id (Subtype.val : S → ι))

/-- If $r > v$, then $N_G(v, r) = 0$. -/
theorem submatrixRankCount_eq_zero_of_lt {E ρ ι : Type*} [Field E] [Fintype ι]
    (G : Matrix ρ ι E) {v r : ℕ} (hvr : v < r) : submatrixRankCount G v r = 0 := by
  rw [submatrixRankCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro S - ⟨hcard, hrank⟩
  have hle := rank_submatrix_le_card G S
  omega

/-- For every column size $v$, the submatrix rank counts $N_G(v, r)$ for $0 \le r \le v$ sum to
$\binom{|\iota|}{v}$. -/
theorem sum_submatrixRankCount_eq_choose {E ρ ι : Type*} [Field E] [Fintype ι]
    (G : Matrix ρ ι E) (v : ℕ) :
    ∑ r ∈ Finset.range (v + 1), submatrixRankCount G v r = (Fintype.card ι).choose v := by
  have hpow : (Finset.univ.filter fun S : Finset ι ↦ S.card = v) =
      (Finset.univ : Finset ι).powersetCard v := by ext S; simp [Finset.mem_powersetCard]
  have hcard : (Finset.univ.filter fun S : Finset ι ↦ S.card = v).card =
      (Fintype.card ι).choose v := by rw [hpow, Finset.card_powersetCard, Finset.card_univ]
  rw [← hcard,
    Finset.card_eq_sum_card_fiberwise
      (f := fun S : Finset ι ↦ (G.submatrix id (Subtype.val : S → ι)).rank)
      (t := Finset.range (v + 1))]
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [submatrixRankCount_def, Finset.filter_filter]
  · intro S hS
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range_succ_iff] at hS ⊢
    exact hS ▸ rank_submatrix_le_card G S

end Definitions

/-! ### Double counting of $\lambda(C)$ and lower bound on $P_C$ (Section 5, Propositions 3–4) -/

section DoubleCountingLambda

/-- For a single coordinate value $c \in E$, the number of units $u \in E^\times$ such that
$u^{-1} c \in F$ equals $|E| - 1$ if $c = 0$ and $|F| - 1$ if $c \ne 0$. -/
private theorem card_units_inv_mul_mem_range_algebraMap
    (F : Type*) {E : Type*} [Field F] [Field E] [Fintype F] [Fintype E] [DecidableEq E]
    [Algebra F E] (c : E) :
    (Finset.univ.filter fun u : Eˣ ↦ (↑u⁻¹ : E) * c ∈ Set.range (algebraMap F E)).card =
      if c = 0 then Fintype.card E - 1 else Fintype.card F - 1 := by
  classical
  split_ifs with hc
  · subst hc
    have hfilter :
        (Finset.univ.filter fun u : Eˣ ↦ (↑u⁻¹ : E) * (0 : E) ∈ Set.range (algebraMap F E)) =
          Finset.univ := by
      rw [Finset.filter_eq_self]
      exact fun _ _ ↦ by rw [mul_zero]; exact ⟨0, map_zero (algebraMap F E)⟩
    rw [hfilter, Finset.card_univ, Fintype.card_units]
  · rw [← Fintype.card_units (α := F), ← Finset.card_univ]
    let uc : Eˣ := Units.mk0 c hc
    let φ : Fˣ →* Eˣ := Units.map (algebraMap F E).toMonoidHom
    refine (Finset.card_bij (fun (v : Fˣ) _ ↦ uc * (φ v)⁻¹) ?_ ?_ ?_).symm
    · intro v _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, _root_.mul_inv_rev, Set.mem_range]
      refine ⟨(v : F), ?_⟩
      have huc : (↑uc⁻¹ : E) * c = 1 := Units.inv_mul uc
      have hφ : (φ v : E) = algebraMap F E (v : F) := rfl
      calc algebraMap F E (v : F)
          = (φ v : E) * ((↑uc⁻¹ : E) * c) := by rw [hφ, huc, mul_one]
        _ = (↑(φ v * uc⁻¹) : E) * c := by rw [Units.val_mul, mul_assoc]
        _ = (↑((φ v)⁻¹⁻¹ * uc⁻¹) : E) * c := by rw [inv_inv]
    · intro v₁ _ v₂ _ hEq
      have h2 : φ v₁ = φ v₂ := inv_injective (mul_left_cancel hEq)
      exact Units.ext ((algebraMap F E).injective (congrArg Units.val h2))
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_range] at hu
      obtain ⟨y, hy⟩ := hu
      have hy0 : y ≠ 0 := fun h0 ↦
        mul_ne_zero (Units.ne_zero u⁻¹) hc (by rw [h0, map_zero] at hy; exact hy.symm)
      let v : Fˣ := Units.mk0 y hy0
      have huv : u * φ v = uc := Units.ext (by
        change (u : E) * algebraMap F E y = c
        rw [hy, ← mul_assoc, Units.mul_inv, one_mul])
      exact ⟨v, Finset.mem_univ v, by rw [← huv, mul_inv_cancel_right]⟩

/-- For a fixed word $c : \iota \to E$, the number of multiplier vectors
$\bm{a} \in (E^\times)^\iota$ such that $a_i^{-1} c_i \in F$ for all $i \in \iota$ equals
$(|E| - 1)^{|\iota| - \mathrm{wt}(c)} (|F| - 1)^{\mathrm{wt}(c)}$. -/
private theorem card_multipliers_inv_mul_mem_range_algebraMap
    (F : Type*) {E ι : Type*} [Field F] [Field E] [Fintype F] [Fintype E] [DecidableEq E]
    [Algebra F E] [Fintype ι] (c : ι → E) :
    (Finset.univ.filter fun a : ι → Eˣ ↦
      ∀ i : ι, (↑(a i)⁻¹ : E) * c i ∈ Set.range (algebraMap F E)).card =
      (Fintype.card E - 1) ^ (Fintype.card ι - hammingNorm c) *
        (Fintype.card F - 1) ^ hammingNorm c := by
  classical
  let S : ι → Finset Eˣ := fun i ↦
    Finset.univ.filter fun u : Eˣ ↦ (↑u⁻¹ : E) * c i ∈ Set.range (algebraMap F E)
  have hpi :
      (Finset.univ.filter fun a : ι → Eˣ ↦
        ∀ i : ι, (↑(a i)⁻¹ : E) * c i ∈ Set.range (algebraMap F E)) =
        Fintype.piFinset S := by ext a; simp [S, Fintype.mem_piFinset]
  rw [hpi, Fintype.card_piFinset,
    Finset.prod_congr rfl fun i _ ↦ card_units_inv_mul_mem_range_algebraMap F (c i),
    TauCeti.prod_ite_eq_zero_eq_pow_mul_pow_hammingNorm]

/-- For a fixed multiplier vector $\bm{a} : \iota \to E^\times$, the number of dual codewords
$c \in C^\perp$ such that $a_i^{-1} c_i \in F$ for all $i \in \iota$ equals
$|F|^{|\iota| - \dim_F(\mathrm{Tr}(C_{\bm{a}}))}$. -/
private theorem card_dual_inv_mul_mem_range_algebraMap
    (F : Type*) {E ι : Type*} [Field F] [Field E] [Fintype F] [Finite E]
    [Algebra F E] [Fintype ι] (C : LinearCode E ι) (a : ι → Eˣ)
    [DecidablePred fun c : ι → E ↦
      ∀ i : ι, (↑(a i)⁻¹ : E) * c i ∈ Set.range (algebraMap F E)] :
    ((Set.toFinite (C.euclideanDual : Set (ι → E))).toFinset.filter fun c : ι → E ↦
      ∀ i : ι, (↑(a i)⁻¹ : E) * c i ∈ Set.range (algebraMap F E)).card =
      Fintype.card F ^ (Fintype.card ι - Module.finrank F (traceCode F (multiplierCode C a))) := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  let D := (traceCode F (multiplierCode C a)).euclideanDual
  let _ : Fintype D := Fintype.ofFinite D
  have hD : (subfieldSubcode F (multiplierCode C.euclideanDual a⁻¹) : Set (ι → F)).Finite :=
    Set.toFinite _
  have hC : (C.euclideanDual : Set (ι → E)).Finite := Set.toFinite _
  have hbij :
      hD.toFinset.card =
        (hC.toFinset.filter fun c : ι → E ↦
          ∀ i : ι, (↑(a i)⁻¹ : E) * c i ∈ Set.range (algebraMap F E)).card := by
    refine Finset.card_bij (fun (y : ι → F) _ ↦ fun i : ι ↦ (a i : E) * algebraMap F E (y i))
      ?_ ?_ ?_
    · intro y hy
      rw [hD.mem_toFinset, SetLike.mem_coe, mem_subfieldSubcode,
        mem_multiplierCode_iff_inv] at hy
      rw [Finset.mem_filter, hC.mem_toFinset, SetLike.mem_coe]
      exact ⟨by simpa using hy, fun i ↦ ⟨y i, by rw [← mul_assoc, Units.inv_mul, one_mul]⟩⟩
    · intro y₁ _ y₂ _ hEq
      ext i
      exact (algebraMap F E).injective
        (mul_left_cancel₀ (Units.ne_zero (a i)) (congrFun hEq i))
    · intro c hc
      rw [Finset.mem_filter, hC.mem_toFinset, SetLike.mem_coe] at hc
      choose y hy using hc.2
      refine ⟨y, ?_, funext fun i ↦ by rw [hy i, ← mul_assoc, Units.mul_inv, one_mul]⟩
      rw [hD.mem_toFinset, SetLike.mem_coe, mem_subfieldSubcode, mem_multiplierCode_iff_inv]
      have hcy : (fun i ↦ (↑(a⁻¹ i)⁻¹ : E) * algebraMap F E (y i)) = c := funext fun i ↦ by
        change (a i : E) * algebraMap F E (y i) = c i
        rw [hy i, ← mul_assoc, Units.mul_inv, one_mul]
      exact hcy ▸ hc.1
  rw [← hbij, ← Nat.card_eq_card_finite_toFinset hD,
    subfieldSubcode_multiplierCode_inv_euclideanDual F C a]
  change Nat.card D = _
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F)]
  have hdim := Submodule.finrank_add_finrank_euclideanDual (traceCode F (multiplierCode C a))
  dsimp [D]; congr 1; omega

/-- **Proposition 3** (average trace codimension formula for $\lambda(C)$):
$$\lambda(C) = \frac{1}{|(E^\times)^\iota|} \sum_{\bm{a} \in (E^\times)^\iota}
  |F|^{|\iota| - \dim_F(\mathrm{Tr}(C_{\bm{a}}))}.$$ -/
theorem lambdaMoment_eq_avg_pow_codim (F : Type*) {E ι : Type*} [Field F] [Field E]
    [Fintype F] [Fintype E] [DecidableEq E] [Algebra F E] [Fintype ι] (C : LinearCode E ι) :
    lambdaMoment F C =
      (∑ a : ι → Eˣ,
        (Fintype.card F : ℝ) ^
          (Fintype.card ι - Module.finrank F (traceCode F (multiplierCode C a)))) /
        (Fintype.card (ι → Eˣ) : ℝ) := by
  classical
  let dualSet : Finset (ι → E) := (Set.toFinite (C.euclideanDual : Set (ι → E))).toFinset
  have hdouble :
      (∑ a : ι → Eˣ,
        Fintype.card F ^ (Fintype.card ι - Module.finrank F (traceCode F (multiplierCode C a)))) =
      ∑ c ∈ dualSet,
        (Fintype.card E - 1) ^ (Fintype.card ι - hammingNorm c) *
          (Fintype.card F - 1) ^ hammingNorm c := by
    calc (∑ a : ι → Eˣ,
          Fintype.card F ^
            (Fintype.card ι - Module.finrank F (traceCode F (multiplierCode C a))))
        = ∑ a : ι → Eˣ,
            (dualSet.filter fun c : ι → E ↦
              ∀ i : ι, (↑(a i)⁻¹ : E) * c i ∈ Set.range (algebraMap F E)).card :=
          Finset.sum_congr rfl fun a _ ↦ (card_dual_inv_mul_mem_range_algebraMap F C a).symm
      _ = ∑ a : ι → Eˣ, ∑ c ∈ dualSet,
            if ∀ i : ι, (↑(a i)⁻¹ : E) * c i ∈ Set.range (algebraMap F E) then 1 else 0 := by
          simp_rw [Finset.card_filter]
      _ = ∑ c ∈ dualSet, ∑ a : ι → Eˣ,
            if ∀ i : ι, (↑(a i)⁻¹ : E) * c i ∈ Set.range (algebraMap F E) then 1 else 0 :=
          Finset.sum_comm
      _ = ∑ c ∈ dualSet,
            (Finset.univ.filter fun a : ι → Eˣ ↦
              ∀ i : ι, (↑(a i)⁻¹ : E) * c i ∈ Set.range (algebraMap F E)).card := by
          simp_rw [Finset.card_filter]
      _ = ∑ c ∈ dualSet,
            (Fintype.card E - 1) ^ (Fintype.card ι - hammingNorm c) *
              (Fintype.card F - 1) ^ hammingNorm c :=
          Finset.sum_congr rfl fun c _ ↦ card_multipliers_inv_mul_mem_range_algebraMap F c
  have hdouble_real :
      (∑ a : ι → Eˣ,
        (Fintype.card F : ℝ) ^
          (Fintype.card ι - Module.finrank F (traceCode F (multiplierCode C a)))) =
      ∑ w ∈ Finset.range (Fintype.card ι + 1),
        (dualWeightDist C w : ℝ) *
          (((Fintype.card E : ℝ) - 1) ^ (Fintype.card ι - w) *
            ((Fintype.card F : ℝ) - 1) ^ w) := by
    rw [sum_dualWeightDist_mul_eq_sum_euclideanDual]
    have hcast := congrArg (Nat.cast (R := ℝ)) hdouble
    push_cast at hcast
    rw [hcast]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Nat.cast_sub Fintype.card_pos, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  have hcard_mult :
      (Fintype.card (ι → Eˣ) : ℝ) = ((Fintype.card E : ℝ) - 1) ^ Fintype.card ι := by
    have hnat : Fintype.card (ι → Eˣ) = (Fintype.card E - 1) ^ Fintype.card ι := by
      rw [← Nat.card_eq_fintype_card, Nat.card_fun, Nat.card_eq_fintype_card,
        Nat.card_eq_fintype_card, Fintype.card_units]
    rw [hnat, Nat.cast_pow, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  have hE_gt : (0 : ℝ) < (Fintype.card E : ℝ) - 1 := by
    have h2 : (1 : ℝ) < (Fintype.card E : ℝ) := by exact_mod_cast (Fintype.one_lt_card (α := E))
    linarith
  rw [hdouble_real, hcard_mult, lambdaMoment_def, eq_div_iff (pow_ne_zero _ hE_gt.ne'),
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  have hw_le : w ≤ Fintype.card ι := Finset.mem_range_succ_iff.mp hw
  have hpow_split :
      ((Fintype.card E : ℝ) - 1) ^ Fintype.card ι =
        ((Fintype.card E : ℝ) - 1) ^ (Fintype.card ι - w) *
          ((Fintype.card E : ℝ) - 1) ^ w := by rw [← pow_add, Nat.sub_add_cancel hw_le]
  have hne : ((Fintype.card E : ℝ) - 1) ^ w ≠ 0 := pow_ne_zero _ hE_gt.ne'
  rw [hpow_split, div_pow, mul_assoc,
    ← mul_assoc _ (((Fintype.card E : ℝ) - 1) ^ (Fintype.card ι - w)),
    mul_comm (((Fintype.card F : ℝ) - 1) ^ w / ((Fintype.card E : ℝ) - 1) ^ w),
    mul_assoc (((Fintype.card E : ℝ) - 1) ^ (Fintype.card ι - w)),
    div_mul_cancel₀ _ hne]

/-- Each summand $|F|^{|\iota| - \dim_F(\mathrm{Tr}(C_{\bm{a}}))}$ is at least
$|F|^{|\iota| - [E : F] \dim_E(C)}$. -/
theorem zpow_sub_mul_le_pow_codim (F : Type*) {E ι : Type*} [Field F] [Field E]
    [Fintype F] [Algebra F E] [FiniteDimensional F E] [Fintype ι]
    (C : LinearCode E ι) (a : ι → Eˣ) :
    (Fintype.card F : ℝ) ^ ((Fintype.card ι : ℤ) - (Module.finrank F E * Module.finrank E C : ℤ)) ≤
      (Fintype.card F : ℝ) ^
        (Fintype.card ι - Module.finrank F (traceCode F (multiplierCode C a))) := by
  have hF1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast (Fintype.card_pos (α := F))
  have htr_le_card : Module.finrank F (traceCode F (multiplierCode C a)) ≤ Fintype.card ι := by
    simpa [Module.finrank_fintype_fun_eq_card] using
      Submodule.finrank_le (traceCode F (multiplierCode C a))
  have htr_le_mk :
      Module.finrank F (traceCode F (multiplierCode C a)) ≤
        Module.finrank F E * Module.finrank E C := by
    simpa [finrank_multiplierCode] using finrank_traceCode_le F (multiplierCode C a)
  rw [← zpow_natCast]
  exact zpow_le_zpow_right₀ hF1 (by omega)

/-- Lower bound on $\lambda(C)$: $|F|^{|\iota| - [E : F] \dim_E(C)} \le \lambda(C)$. -/
theorem pow_sub_mul_le_lambdaMoment (F : Type*) {E ι : Type*} [Field F] [Field E]
    [Fintype F] [Fintype E] [DecidableEq E] [Algebra F E] [Fintype ι] (C : LinearCode E ι) :
    (Fintype.card F : ℝ) ^ ((Fintype.card ι : ℤ) - (Module.finrank F E * Module.finrank E C : ℤ)) ≤
      lambdaMoment F C := by
  rw [lambdaMoment_eq_avg_pow_codim]
  have hcard_pos : (0 : ℝ) < (Fintype.card (ι → Eˣ) : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [le_div_iff₀ hcard_pos]
  calc (Fintype.card F : ℝ) ^
          ((Fintype.card ι : ℤ) - (Module.finrank F E * Module.finrank E C : ℤ)) *
        (Fintype.card (ι → Eˣ) : ℝ)
      = ∑ _a : ι → Eˣ,
          (Fintype.card F : ℝ) ^
            ((Fintype.card ι : ℤ) - (Module.finrank F E * Module.finrank E C : ℤ)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ a : ι → Eˣ,
          (Fintype.card F : ℝ) ^
            (Fintype.card ι - Module.finrank F (traceCode F (multiplierCode C a))) :=
        Finset.sum_le_sum fun a _ ↦ zpow_sub_mul_le_pow_codim F C a

/-- Fundamental Markov inequality linking $P_C$ and $\lambda(C)$:
$P_C |F|^{n - km} + (1 - P_C) |F|^{n - km + 1} \le \lambda(C)$. -/
theorem maxTraceDimProb_mul_add_one_sub_mul_le_lambdaMoment (F : Type*) {E ι : Type*}
    [Field F] [Field E] [Fintype F] [Fintype E] [DecidableEq E] [Algebra F E] [Fintype ι]
    (C : LinearCode E ι) :
    maxTraceDimProb F C *
        (Fintype.card F : ℝ) ^
          ((Fintype.card ι : ℤ) - (Module.finrank F E * Module.finrank E C : ℤ)) +
      (1 - maxTraceDimProb F C) *
        ((Fintype.card F : ℝ) *
          (Fintype.card F : ℝ) ^
            ((Fintype.card ι : ℤ) - (Module.finrank F E * Module.finrank E C : ℤ))) ≤
      lambdaMoment F C := by
  rw [lambdaMoment_eq_avg_pow_codim, maxTraceDimProb_def]
  have hcard_pos : (0 : ℝ) < (Fintype.card (ι → Eˣ) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hF1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast (Fintype.card_pos (α := F))
  let qpow : ℝ :=
    (Fintype.card F : ℝ) ^ ((Fintype.card ι : ℤ) - (Module.finrank F E * Module.finrank E C : ℤ))
  have hpt : ∀ a : ι → Eˣ,
      (if a ∈ maxTraceDimMultipliers F C then qpow else (Fintype.card F : ℝ) * qpow) ≤
        (Fintype.card F : ℝ) ^
          (Fintype.card ι - Module.finrank F (traceCode F (multiplierCode C a))) := by
    intro a
    split_ifs with ha
    · exact zpow_sub_mul_le_pow_codim F C a
    · rw [mem_maxTraceDimMultipliers, hasMaxTraceDim_iff, finrank_multiplierCode] at ha
      have htr_le_card : Module.finrank F (traceCode F (multiplierCode C a)) ≤ Fintype.card ι := by
        simpa [Module.finrank_fintype_fun_eq_card] using
          Submodule.finrank_le (traceCode F (multiplierCode C a))
      have htr_le_mk :
          Module.finrank F (traceCode F (multiplierCode C a)) ≤
            Module.finrank F E * Module.finrank E C := by
        simpa [finrank_multiplierCode] using finrank_traceCode_le F (multiplierCode C a)
      have htr_lt_mk := lt_of_le_of_ne htr_le_mk ha
      have hz :
          (Fintype.card F : ℝ) * qpow =
            (Fintype.card F : ℝ) ^
              ((Fintype.card ι : ℤ) - (Module.finrank F E * Module.finrank E C : ℤ) + 1) := by
        dsimp [qpow]; rw [zpow_add_one₀ (by linarith), mul_comm]
      rw [hz, ← zpow_natCast]
      exact zpow_le_zpow_right₀ hF1 (by omega)
  have hsum_le := Finset.sum_le_sum (s := (Finset.univ : Finset (ι → Eˣ))) fun a _ ↦ hpt a
  rw [Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at hsum_le
  have hcompl_card :
      ((Finset.univ.filter fun a : ι → Eˣ ↦ a ∉ maxTraceDimMultipliers F C).card : ℝ) =
        (Fintype.card (ι → Eˣ) : ℝ) - ((maxTraceDimMultipliers F C).card : ℝ) := by
    have hadd := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (ι → Eˣ))) (fun a ↦ a ∈ maxTraceDimMultipliers F C)
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_univ] at hadd
    have hadd' :
        ((maxTraceDimMultipliers F C).card : ℝ) +
          ((Finset.univ.filter fun a : ι → Eˣ ↦ a ∉ maxTraceDimMultipliers F C).card : ℝ) =
        (Fintype.card (ι → Eˣ) : ℝ) := by exact_mod_cast hadd
    linarith
  rw [hcompl_card] at hsum_le
  rw [le_div_iff₀ hcard_pos]
  refine le_trans ?_ hsum_le
  have hne : (Fintype.card (ι → Eˣ) : ℝ) ≠ 0 := hcard_pos.ne'
  dsimp [qpow]; field_simp [hne]; ring_nf; exact le_rfl

/-- **Proposition 4** (lower bound on $P_C$ from an upper bound on $\lambda(C)$):
if $\lambda(C) \le |F|^{|\iota| - [E : F] \dim_E(C)} + D$, then
$$P_C \ge 1 - \frac{D}{(|F| - 1) |F|^{|\iota| - [E : F] \dim_E(C)}}.$$ -/
theorem maxTraceDimProb_ge_of_lambdaMoment_le (F : Type*) {E ι : Type*}
    [Field F] [Field E] [Fintype F] [Fintype E] [DecidableEq E] [Algebra F E] [Fintype ι]
    (C : LinearCode E ι) {D : ℝ}
    (hD :
      lambdaMoment F C ≤
        (Fintype.card F : ℝ) ^
          ((Fintype.card ι : ℤ) - (Module.finrank F E * Module.finrank E C : ℤ)) + D) :
    1 - D / (((Fintype.card F : ℝ) - 1) *
        (Fintype.card F : ℝ) ^
          ((Fintype.card ι : ℤ) - (Module.finrank F E * Module.finrank E C : ℤ))) ≤
      maxTraceDimProb F C := by
  let qpow : ℝ :=
    (Fintype.card F : ℝ) ^ ((Fintype.card ι : ℤ) - (Module.finrank F E * Module.finrank E C : ℤ))
  have hF2 : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast (Fintype.one_lt_card (α := F))
  have hF_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by linarith
  have hqpow_pos : 0 < qpow := zpow_pos hF_pos _
  have hdenom_pos : 0 < ((Fintype.card F : ℝ) - 1) * qpow := mul_pos (by linarith) hqpow_pos
  have hmarkov := (maxTraceDimProb_mul_add_one_sub_mul_le_lambdaMoment F C).trans hD
  change maxTraceDimProb F C * qpow + (1 - maxTraceDimProb F C) * ((Fintype.card F : ℝ) * qpow) ≤
    qpow + D at hmarkov
  have h1 : (1 - maxTraceDimProb F C) * (((Fintype.card F : ℝ) - 1) * qpow) ≤ D := by linarith
  have h2 : 1 - maxTraceDimProb F C ≤ D / (((Fintype.card F : ℝ) - 1) * qpow) :=
    (le_div_iff₀ hdenom_pos).mpr h1
  linarith

end DoubleCountingLambda

/-! ### Meneghetti–Pellegrini–Sala identity and Proposition 5 (Section 5, lines 424–455) -/

section SubmatrixRankExpansion

/-- For any generator matrix $G$ of $C$ and any coordinate subset $S \subseteq \iota$, the row space
of the column submatrix $G|_{\rho \times S}$ is the punctured code $\mathrm{puncture}(C, S)$. -/
theorem generatedBy_submatrix_eq_puncture {E ρ ι : Type*} [Field E] [Fintype ρ]
    {C : LinearCode E ι} {G : Matrix ρ ι E} (hG : C.IsGeneratorMatrix G) (S : Finset ι) :
    (G.submatrix id (Subtype.val : S → ι)).generatedBy = TauCeti.puncture C (S : Set ι) := by
  ext y
  rw [Matrix.mem_generatedBy_iff, TauCeti.mem_puncture,
    ← (TauCeti.LinearCode.isGeneratorMatrix_def C G).mp hG]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a ᵥ* G, Matrix.mem_generatedBy_iff.mpr ⟨a, rfl⟩, fun _ ↦ rfl⟩
  · rintro ⟨x, hx, hxy⟩
    obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hx
    exact ⟨a, funext hxy⟩

/-- For any generator matrix $G$ of $C$ and any coordinate subset $S \subseteq \iota$, the rank of
$G|_{\rho \times S}$ equals $\dim_E(\mathrm{puncture}(C, S))$. -/
theorem rank_submatrix_eq_finrank_puncture {E ρ ι : Type*} [Field E] [Fintype ρ]
    {C : LinearCode E ι} {G : Matrix ρ ι E} (hG : C.IsGeneratorMatrix G) (S : Finset ι) :
    (G.submatrix id (Subtype.val : S → ι)).rank =
      Module.finrank E (TauCeti.puncture C (S : Set ι)) := by
  rw [← Matrix.finrank_generatedBy (G.submatrix id (Subtype.val : S → ι)),
    generatedBy_submatrix_eq_puncture hG S]
  rfl

/-- Number of $v$-element subsets $S \subseteq \iota$ containing a given subset $A \subseteq \iota$:
$\binom{|\iota| - |A|}{v - |A|}$ when $|A| \le v$, and $0$ otherwise. -/
private theorem card_finset_card_eq_and_subset
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Finset ι) (v : ℕ) :
    (Finset.univ.filter fun S : Finset ι ↦ S.card = v ∧ A ⊆ S).card =
      if A.card ≤ v then (Fintype.card ι - A.card).choose (v - A.card) else 0 := by
  split_ifs with hAv
  · rw [← Finset.card_compl A, ← Finset.card_powersetCard (v - A.card) Aᶜ]
    refine (Finset.card_bij (fun (T : Finset ι) _ ↦ A ∪ T) ?_ ?_ ?_).symm
    · intro T hT
      rw [Finset.mem_powersetCard, Finset.subset_compl_iff_disjoint_left] at hT
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, Finset.subset_union_left⟩
      rw [Finset.card_union_of_disjoint hT.1, hT.2, Nat.add_sub_of_le hAv]
    · intro T₁ hT₁ T₂ hT₂ hEq
      rw [Finset.mem_powersetCard, Finset.subset_compl_iff_disjoint_left] at hT₁ hT₂
      ext i
      constructor <;> intro hi
      · have hiA : i ∉ A := Finset.disjoint_right.mp hT₁.1 hi
        exact (Finset.mem_union.mp (hEq ▸ Finset.mem_union_right A hi)).resolve_left hiA
      · have hiA : i ∉ A := Finset.disjoint_right.mp hT₂.1 hi
        exact (Finset.mem_union.mp (hEq.symm ▸ Finset.mem_union_right A hi)).resolve_left hiA
    · intro S hS
      rw [Finset.mem_filter] at hS
      refine ⟨S \ A, ?_, Finset.union_sdiff_of_subset hS.2.2⟩
      rw [Finset.mem_powersetCard, Finset.subset_compl_iff_disjoint_left]
      exact ⟨Finset.disjoint_sdiff, by
        have hsd := Finset.card_sdiff_add_card_eq_card hS.2.2
        rw [hS.2.1] at hsd; omega⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro S - ⟨hcard, hAS⟩
    exact hAv (hcard ▸ Finset.card_le_card hAS)

/-- For a fixed word $c : \iota \to E$, the number of $v$-element subsets $S \subseteq \iota$ on
whose complement $c$ vanishes equals $\binom{|\iota| - \mathrm{wt}(c)}{v - \mathrm{wt}(c)}$ when
$\mathrm{wt}(c) \le v$ and $0$ otherwise. -/
private theorem card_finset_card_eq_and_support_subset
    {E ι : Type*} [Zero E] [DecidableEq E] [Fintype ι] (c : ι → E) (v : ℕ)
    [DecidablePred fun S : Finset ι ↦ S.card = v ∧ ∀ i : ι, i ∉ S → c i = 0] :
    (Finset.univ.filter fun S : Finset ι ↦ S.card = v ∧ ∀ i : ι, i ∉ S → c i = 0).card =
      if hammingNorm c ≤ v then
        (Fintype.card ι - hammingNorm c).choose (v - hammingNorm c)
      else 0 := by
  classical
  let A : Finset ι := Finset.univ.filter fun i : ι ↦ c i ≠ 0
  have hA_card : A.card = hammingNorm c := rfl
  rw [← hA_card, ← card_finset_card_eq_and_subset A v]
  congr 1; ext S
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_congr_right_iff]
  intro _
  constructor
  · intro h i hi
    by_contra hiS
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact hi (h i hiS)
  · intro h i hiS
    by_contra hci
    exact hiS (h (by simp [A, hci]))

/-- For a generator matrix $G$ of $C$ and a coordinate subset $S \subseteq \iota$, the number of
dual codewords $c \in C^\perp$ supported in $S$ equals
$|E|^{|S| - \mathrm{rk}(G|_{\rho \times S})}$. -/
private theorem card_dual_supported_in_finset
    {E ρ ι : Type*} [Field E] [Finite E] [Fintype ρ] [Fintype ι]
    {C : LinearCode E ι} {G : Matrix ρ ι E} (hG : C.IsGeneratorMatrix G) (S : Finset ι)
    [DecidablePred fun c : ι → E ↦ ∀ i : ι, i ∉ S → c i = 0] :
    ((Set.toFinite (C.euclideanDual : Set (ι → E))).toFinset.filter fun c : ι → E ↦
      ∀ i : ι, i ∉ S → c i = 0).card =
      Nat.card E ^ (S.card - (G.submatrix id (Subtype.val : S → ι)).rank) := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  let W : Submodule E (ι → E) :=
    C.euclideanDual ⊓ Submodule.pi (S : Set ι)ᶜ fun _ ↦ (⊥ : Submodule E E)
  let _ : Fintype W := Fintype.ofFinite W
  have hW : (W : Set (ι → E)).Finite := Set.toFinite _
  have hC : (C.euclideanDual : Set (ι → E)).Finite := Set.toFinite _
  have hfilter :
      (hC.toFinset.filter fun c : ι → E ↦ ∀ i : ι, i ∉ S → c i = 0) = hW.toFinset := by
    ext c; simp [W]
  rw [hfilter, ← Nat.card_eq_card_finite_toFinset hW]
  change Nat.card W = _
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := E), Nat.card_eq_fintype_card]
  have hdimW :
      Module.finrank E W = Module.finrank E (TauCeti.shorten C.euclideanDual (S : Set ι)) :=
    (TauCeti.finrank_shorten_eq C.euclideanDual (S : Set ι)).symm
  rw [hdimW, ← TauCeti.euclideanDual_puncture, rank_submatrix_eq_finrank_puncture hG S]
  have hdual := Submodule.finrank_add_finrank_euclideanDual (TauCeti.puncture C (S : Set ι))
  have hcardS : Fintype.card (S : Set ι) = S.card := Fintype.card_coe S
  congr 1; omega

/-- **Meneghetti–Pellegrini–Sala identity** (equation (21)): for any generator matrix
$G \in E^{\rho \times \iota}$ of $C$ and any $0 \le v \le |\iota|$,
$$\sum_{s=0}^v \binom{|\iota| - s}{v - s} B_s(C) =
  \sum_{r=0}^v N_G(v, r) |E|^{v - r}.$$ -/
theorem sum_choose_mul_dualWeightDist_eq_sum_submatrixRankCount
    {E ρ ι : Type*} [Field E] [Fintype E] [DecidableEq E] [Fintype ρ] [Fintype ι]
    {C : LinearCode E ι} {G : Matrix ρ ι E} (hG : C.IsGeneratorMatrix G)
    {v : ℕ} (hv : v ≤ Fintype.card ι) :
    ∑ s ∈ Finset.range (v + 1), (Fintype.card ι - s).choose (v - s) * dualWeightDist C s =
      ∑ r ∈ Finset.range (v + 1),
        submatrixRankCount G v r * Fintype.card E ^ (v - r) := by
  classical
  let dualSet : Finset (ι → E) := (Set.toFinite (C.euclideanDual : Set (ι → E))).toFinset
  let vSets : Finset (Finset ι) := Finset.univ.filter fun S : Finset ι ↦ S.card = v
  have hdouble :
      ∑ c ∈ dualSet,
        (if hammingNorm c ≤ v then
          (Fintype.card ι - hammingNorm c).choose (v - hammingNorm c)
        else 0) =
      ∑ S ∈ vSets, Fintype.card E ^ (v - (G.submatrix id (Subtype.val : S → ι)).rank) := by
    calc ∑ c ∈ dualSet,
          (if hammingNorm c ≤ v then
            (Fintype.card ι - hammingNorm c).choose (v - hammingNorm c)
          else 0)
        = ∑ c ∈ dualSet,
            (Finset.univ.filter fun S : Finset ι ↦
              S.card = v ∧ ∀ i : ι, i ∉ S → c i = 0).card :=
          Finset.sum_congr rfl fun c _ ↦ (card_finset_card_eq_and_support_subset c v).symm
      _ = ∑ c ∈ dualSet, ∑ S ∈ vSets, if ∀ i : ι, i ∉ S → c i = 0 then 1 else 0 := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [← Finset.card_filter, Finset.filter_filter]
      _ = ∑ S ∈ vSets, ∑ c ∈ dualSet, if ∀ i : ι, i ∉ S → c i = 0 then 1 else 0 :=
          Finset.sum_comm
      _ = ∑ S ∈ vSets, (dualSet.filter fun c : ι → E ↦ ∀ i : ι, i ∉ S → c i = 0).card := by
          simp_rw [Finset.card_filter]
      _ = ∑ S ∈ vSets, Fintype.card E ^ (v - (G.submatrix id (Subtype.val : S → ι)).rank) := by
          refine Finset.sum_congr rfl fun S hS ↦ ?_
          rw [card_dual_supported_in_finset hG S, Nat.card_eq_fintype_card]
          simp only [vSets, Finset.mem_filter, Finset.mem_univ, true_and] at hS
          rw [hS]
  have hlhs :
      ∑ s ∈ Finset.range (v + 1), (Fintype.card ι - s).choose (v - s) * dualWeightDist C s =
        ∑ c ∈ dualSet,
          (if hammingNorm c ≤ v then
            (Fintype.card ι - hammingNorm c).choose (v - hammingNorm c)
          else 0) := by
    rw [← sum_dualWeightDist_mul_eq_sum_euclideanDual C
      (fun s ↦ if s ≤ v then (Fintype.card ι - s).choose (v - s) else 0),
      ← Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hv 1))]
    · refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hs_le : s ≤ v := Finset.mem_range_succ_iff.mp hs
      simp [hs_le, mul_comm]
    · intro s _ hsnot
      have hnot : ¬ (s ≤ v) := fun h ↦ hsnot (Finset.mem_range_succ_iff.mpr h)
      simp [hnot]
  have hrhs :
      ∑ S ∈ vSets, Fintype.card E ^ (v - (G.submatrix id (Subtype.val : S → ι)).rank) =
        ∑ r ∈ Finset.range (v + 1),
          submatrixRankCount G v r * Fintype.card E ^ (v - r) := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun S : Finset ι ↦ (G.submatrix id (Subtype.val : S → ι)).rank)
      (t := Finset.range (v + 1))]
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_filter.mp hS).2],
        Finset.sum_const, smul_eq_mul, submatrixRankCount_def, Finset.filter_filter]
    · intro S hS
      simp only [vSets, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range_succ_iff] at hS ⊢
      exact hS ▸ rank_submatrix_le_card G S
  rw [hlhs, hdouble, hrhs]

/-- Binomial generating-function identity for submatrix rank counts (equations (22)–(23)):
for any generator matrix $G$ of $C$ and any $x \in \mathbb{R}$,
$$\sum_{v=0}^n x^v \sum_{r=0}^v N_G(v, r) |E|^{v - r} =
  \sum_{s=0}^n B_s(C) x^s (1 + x)^{n - s}.$$ -/
theorem sum_pow_mul_sum_submatrixRankCount_eq
    {E ρ ι : Type*} [Field E] [Fintype E] [DecidableEq E] [Fintype ρ] [Fintype ι]
    {C : LinearCode E ι} {G : Matrix ρ ι E} (hG : C.IsGeneratorMatrix G) (x : ℝ) :
    ∑ v ∈ Finset.range (Fintype.card ι + 1),
      x ^ v *
        ∑ r ∈ Finset.range (v + 1),
          (submatrixRankCount G v r : ℝ) * (Fintype.card E : ℝ) ^ (v - r) =
    ∑ s ∈ Finset.range (Fintype.card ι + 1),
      (dualWeightDist C s : ℝ) * x ^ s * (1 + x) ^ (Fintype.card ι - s) := by
  let n := Fintype.card ι
  have hstep1 :
      ∑ v ∈ Finset.range (n + 1),
        x ^ v *
          ∑ r ∈ Finset.range (v + 1),
            (submatrixRankCount G v r : ℝ) * (Fintype.card E : ℝ) ^ (v - r) =
      ∑ v ∈ Finset.range (n + 1),
        ∑ s ∈ Finset.range (n + 1),
          if s ≤ v then
            (dualWeightDist C s : ℝ) * ((n - s).choose (v - s) : ℝ) * x ^ v
          else 0 := by
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hv_le : v ≤ n := Finset.mem_range_succ_iff.mp hv
    have hmps := congrArg (Nat.cast (R := ℝ))
      (sum_choose_mul_dualWeightDist_eq_sum_submatrixRankCount hG hv_le)
    push_cast at hmps
    rw [← hmps, Finset.mul_sum,
      ← Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hv_le 1))]
    · refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hs_le : s ≤ v := Finset.mem_range_succ_iff.mp hs
      simp only [hs_le, ↓reduceIte]; ring
    · intro s _ hsnot
      have hnot : ¬ (s ≤ v) := fun h ↦ hsnot (Finset.mem_range_succ_iff.mpr h)
      simp [hnot]
  rw [hstep1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs_le : s ≤ n := Finset.mem_range_succ_iff.mp hs
  have hsplit : n + 1 = s + (n - s + 1) := by omega
  rw [hsplit, Finset.sum_range_add _ s (n - s + 1)]
  have hzero :
      ∑ v ∈ Finset.range s,
        (if s ≤ v then
          (dualWeightDist C s : ℝ) * ((n - s).choose (v - s) : ℝ) * x ^ v
        else 0) = 0 := by
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    have hnot : ¬ (s ≤ v) := not_le.mpr (Finset.mem_range.mp hv)
    simp [hnot]
  rw [hzero, zero_add]
  have hbinom :
      (1 + x) ^ (n - s) =
        ∑ k ∈ Finset.range (n - s + 1), ((n - s).choose k : ℝ) * x ^ k := by
    rw [add_comm (1 : ℝ), add_pow]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hbinom, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsk : s ≤ s + k := Nat.le_add_right s k
  simp only [hsk, ↓reduceIte, Nat.add_sub_cancel_left, pow_add]; ring

/-- **Proposition 5** (generator submatrix rank expansion of $\lambda(C)$): for a proper extension
$[E : F] > 1$ and any generator matrix $G \in E^{\rho \times \iota}$ of $C$,
$$\lambda(C) = \left(\frac{|E| - |F|}{|E| - 1}\right)^{|\iota|}
  \sum_{v=0}^{|\iota|} \left(\frac{|F| - 1}{|E| - |F|}\right)^v
    \sum_{r=0}^v N_G(v, r) |E|^{v - r}.$$ -/
theorem lambdaMoment_eq_sum_submatrixRankCount (F : Type*) {E ρ ι : Type*}
    [Field F] [Field E] [Fintype F] [Fintype E] [DecidableEq E] [Algebra F E]
    [Fintype ρ] [Fintype ι] {C : LinearCode E ι} {G : Matrix ρ ι E}
    (hG : C.IsGeneratorMatrix G) (hm : 1 < Module.finrank F E) :
    lambdaMoment F C =
      (((Fintype.card E : ℝ) - (Fintype.card F : ℝ)) / ((Fintype.card E : ℝ) - 1)) ^
          Fintype.card ι *
        ∑ v ∈ Finset.range (Fintype.card ι + 1),
          (((Fintype.card F : ℝ) - 1) / ((Fintype.card E : ℝ) - (Fintype.card F : ℝ))) ^ v *
            ∑ r ∈ Finset.range (v + 1),
              (submatrixRankCount G v r : ℝ) * (Fintype.card E : ℝ) ^ (v - r) := by
  let q : ℝ := Fintype.card F
  let Q : ℝ := Fintype.card E
  have hq_gt : 1 < q := by dsimp [q]; exact_mod_cast (Fintype.one_lt_card (α := F))
  have hQ_eq : Fintype.card E = Fintype.card F ^ Module.finrank F E := Module.card_eq_pow_finrank
  have hqQ : q < Q := by
    dsimp [q, Q]
    have hlt : Fintype.card F ^ 1 < Fintype.card F ^ Module.finrank F E :=
      Nat.pow_lt_pow_right (Fintype.one_lt_card (α := F)) hm
    rw [pow_one, ← hQ_eq] at hlt
    exact_mod_cast hlt
  have hQq_pos : 0 < Q - q := sub_pos.mpr hqQ
  have hQ1_pos : 0 < Q - 1 := by linarith
  let x : ℝ := (q - 1) / (Q - q)
  rw [sum_pow_mul_sum_submatrixRankCount_eq hG x, lambdaMoment_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs_le : s ≤ Fintype.card ι := Finset.mem_range_succ_iff.mp hs
  change (dualWeightDist C s : ℝ) * ((q - 1) / (Q - 1)) ^ s =
    ((Q - q) / (Q - 1)) ^ Fintype.card ι *
      ((dualWeightDist C s : ℝ) * x ^ s * (1 + x) ^ (Fintype.card ι - s))
  have hinv : ((Q - q) / (Q - 1)) * (1 + x) = 1 := by
    dsimp [x]; field_simp [hQq_pos.ne', hQ1_pos.ne']; ring
  have hx_div : ((Q - q) / (Q - 1)) * x = (q - 1) / (Q - 1) := by
    dsimp [x]; rw [mul_comm, div_mul_div_cancel₀ hQq_pos.ne']
  have hpow_split :
      ((Q - q) / (Q - 1)) ^ Fintype.card ι =
        ((Q - q) / (Q - 1)) ^ s * ((Q - q) / (Q - 1)) ^ (Fintype.card ι - s) := by
    rw [← pow_add, Nat.add_sub_of_le hs_le]
  calc (dualWeightDist C s : ℝ) * ((q - 1) / (Q - 1)) ^ s
      = (dualWeightDist C s : ℝ) * (((Q - q) / (Q - 1)) * x) ^ s *
          (((Q - q) / (Q - 1)) * (1 + x)) ^ (Fintype.card ι - s) := by
        rw [hx_div, hinv, one_pow, mul_one]
    _ = ((Q - q) / (Q - 1)) ^ s * ((Q - q) / (Q - 1)) ^ (Fintype.card ι - s) *
          ((dualWeightDist C s : ℝ) * x ^ s * (1 + x) ^ (Fintype.card ι - s)) := by
        rw [mul_pow, mul_pow]; ring
    _ = ((Q - q) / (Q - 1)) ^ Fintype.card ι *
          ((dualWeightDist C s : ℝ) * x ^ s * (1 + x) ^ (Fintype.card ι - s)) := by
        rw [← hpow_split]

end SubmatrixRankExpansion

/-! ### Submatrix rank bounds from Singleton defect and Theorem 1 (Sections 1 & 5) -/

section SingletonDefectBound

/-- For any generator matrix $G$ of $C$ and any coordinate subset $S \subseteq \iota$,
$\mathrm{rk}(G|_{\rho \times S}) \le \dim_E(C)$. -/
theorem rank_submatrix_le_finrank {E ρ ι : Type*} [Field E] [Fintype ρ] [Finite ι]
    {C : LinearCode E ι} {G : Matrix ρ ι E} (hG : C.IsGeneratorMatrix G) (S : Finset ι) :
    (G.submatrix id (Subtype.val : S → ι)).rank ≤ Module.finrank E C := by
  rw [rank_submatrix_eq_finrank_puncture hG S]
  exact TauCeti.finrank_puncture_le C (S : Set ι)

/-- If $C \ne \perp$ and $|S| \ge \dim_E(C) + h(C)$, then the only codeword of $C$ vanishing on $S$
is $0$. -/
private theorem eq_zero_of_forall_mem_eq_zero_of_ge {E ι : Type*}
    [Field E] [DecidableEq E] [Fintype ι] {C : LinearCode E ι} (hC : C ≠ ⊥)
    {S : Finset ι} (hS : Module.finrank E C + singletonDefect C ≤ S.card)
    {x : ι → E} (hxC : x ∈ C) (hxS : ∀ i ∈ S, x i = 0) : x = 0 := by
  have hsum := finrank_add_singletonDefect_add_hammingMinDist_eq hC
  have hcompl : ((S : Set ι)ᶜ).ncard < (C : Set (ι → E)).hammingMinDist := by
    have hnc := Set.ncard_add_ncard_compl (S : Set ι)
    rw [Nat.card_eq_fintype_card, Set.ncard_coe_finset] at hnc; omega
  have hinj := Set.injective_restrict_of_ncard_compl_lt_hammingMinDist hcompl
  exact congrArg Subtype.val (hinj (funext fun j ↦ hxS j.1 j.2) : (⟨x, hxC⟩ : C) = ⟨0, C.zero_mem⟩)

/-- If $C \ne \perp$ and $|S| \ge \dim_E(C) + h(C)$, then the column submatrix $G|_{\rho \times S}$
of any generator matrix $G$ of $C$ has full rank $\dim_E(C)$. -/
theorem rank_submatrix_eq_finrank_of_ge {E ρ ι : Type*}
    [Field E] [DecidableEq E] [Fintype ρ] [Fintype ι]
    {C : LinearCode E ι} (hC : C ≠ ⊥) {G : Matrix ρ ι E} (hG : C.IsGeneratorMatrix G)
    {S : Finset ι} (hS : Module.finrank E C + singletonDefect C ≤ S.card) :
    (G.submatrix id (Subtype.val : S → ι)).rank = Module.finrank E C := by
  rw [rank_submatrix_eq_finrank_puncture hG S]
  exact TauCeti.finrank_puncture_eq C (S : Set ι) fun x hxC hxS ↦
    eq_zero_of_forall_mem_eq_zero_of_ge hC hS hxC fun i hi ↦ hxS ⟨i, hi⟩

/-- If $C \ne \perp$ and $|S| \le \dim_E(C) + h(C)$, then the column submatrix $G|_{\rho \times S}$
of any generator matrix $G$ of $C$ satisfies $|S| \le \mathrm{rk}(G|_{\rho \times S}) + h(C)$. -/
theorem card_le_rank_submatrix_add_singletonDefect {E ρ ι : Type*}
    [Field E] [DecidableEq E] [Fintype ρ] [Fintype ι]
    {C : LinearCode E ι} (hC : C ≠ ⊥) {G : Matrix ρ ι E} (hG : C.IsGeneratorMatrix G)
    {S : Finset ι} (hS : S.card ≤ Module.finrank E C + singletonDefect C) :
    S.card ≤ (G.submatrix id (Subtype.val : S → ι)).rank + singletonDefect C := by
  classical
  obtain ⟨T, hST, hT⟩ :=
    Finset.exists_superset_card_eq hS (finrank_add_singletonDefect_le_card hC)
  rw [rank_submatrix_eq_finrank_puncture hG S]
  have hrn := TauCeti.finrank_puncture_add_finrank_shorten_compl C (S : Set ι)
  rw [TauCeti.finrank_shorten_eq, compl_compl] at hrn
  let V : Submodule E (ι → E) := C ⊓ Submodule.pi (S : Set ι) fun _ ↦ (⊥ : Submodule E E)
  let res : V →ₗ[E] (↥(T \ S) → E) :=
    (LinearMap.funLeft E E (Subtype.val : ↥(T \ S) → ι)).domRestrict V
  have hinj : Function.Injective res := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    ext i
    have hxT : ∀ j ∈ T, x.1 j = 0 := fun j hjT ↦
      if hjS : j ∈ S then Submodule.mem_pi.mp x.2.2 j hjS
      else congrFun hx ⟨j, Finset.mem_sdiff.mpr ⟨hjT, hjS⟩⟩
    exact congrFun (eq_zero_of_forall_mem_eq_zero_of_ge hC hT.ge x.2.1 hxT) i
  have hdimV : Module.finrank E V ≤ (T \ S).card := by
    calc Module.finrank E V
        = Module.finrank E (LinearMap.range res) := (LinearMap.finrank_range_of_inj hinj).symm
      _ ≤ Module.finrank E (↥(T \ S) → E) := Submodule.finrank_le _
      _ = (T \ S).card := by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  have hcard_sdiff : (T \ S).card + S.card = Module.finrank E C + singletonDefect C := by
    rw [Finset.card_sdiff_add_card_eq_card hST, hT]
  change Module.finrank E (TauCeti.puncture C (S : Set ι)) + Module.finrank E V =
    Module.finrank E C at hrn
  omega

/-- For $v \ge \dim_E(C) + h(C)$, every $v$-column submatrix of $G$ has rank $k = \dim_E(C)$, so
$$\sum_{r=0}^v N_G(v, r) |E|^{v - r} = \binom{|\iota|}{v} |E|^{v - k}.$$
(Equation (25) in Section 5.) -/
theorem sum_submatrixRankCount_mul_pow_eq_of_ge {E ρ ι : Type*}
    [Field E] [DecidableEq E] [Fintype ρ] [Fintype ι]
    {C : LinearCode E ι} (hC : C ≠ ⊥) {G : Matrix ρ ι E} (hG : C.IsGeneratorMatrix G)
    {v : ℕ} (hv : Module.finrank E C + singletonDefect C ≤ v)
    {R : Type*} [CommSemiring R] (qE : R) :
    ∑ r ∈ Finset.range (v + 1), (submatrixRankCount G v r : R) * qE ^ (v - r) =
      ((Fintype.card ι).choose v : R) * qE ^ (v - Module.finrank E C) := by
  have hk_le_v : Module.finrank E C ≤ v := by omega
  have hzero : ∀ r : ℕ, r ≠ Module.finrank E C → submatrixRankCount G v r = 0 := by
    intro r hr
    rw [submatrixRankCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro S - ⟨hcard, hrank⟩
    exact hr (hrank.symm.trans (rank_submatrix_eq_finrank_of_ge hC hG (hcard ▸ hv)))
  rw [Finset.sum_eq_single (Module.finrank E C)]
  · congr 2
    have hchoose := sum_submatrixRankCount_eq_choose G v
    rw [Finset.sum_eq_single (Module.finrank E C)] at hchoose
    · exact_mod_cast hchoose
    · exact fun r _ hr ↦ hzero r hr
    · exact fun hnot ↦ absurd (Finset.mem_range_succ_iff.mpr hk_le_v) hnot
  · intro r _ hr
    rw [hzero r hr, Nat.cast_zero, zero_mul]
  · exact fun hnot ↦ absurd (Finset.mem_range_succ_iff.mpr hk_le_v) hnot

/-- For $v \le \dim_E(C) + h(C)$ and $1 \le q_E$,
$$\sum_{r=0}^v N_G(v, r) q_E^{v - r} \le \binom{|\iota|}{v} q_E^{h(C)}.$$
(Equation (26) in Section 5.) -/
theorem sum_submatrixRankCount_mul_pow_le_of_lt {E ρ ι : Type*}
    [Field E] [DecidableEq E] [Fintype ρ] [Fintype ι]
    {C : LinearCode E ι} (hC : C ≠ ⊥) {G : Matrix ρ ι E} (hG : C.IsGeneratorMatrix G)
    {v : ℕ} (hv : v ≤ Module.finrank E C + singletonDefect C) {qE : ℝ} (hqE : 1 ≤ qE) :
    ∑ r ∈ Finset.range (v + 1), (submatrixRankCount G v r : ℝ) * qE ^ (v - r) ≤
      ((Fintype.card ι).choose v : ℝ) * qE ^ singletonDefect C := by
  calc ∑ r ∈ Finset.range (v + 1), (submatrixRankCount G v r : ℝ) * qE ^ (v - r)
      ≤ ∑ r ∈ Finset.range (v + 1), (submatrixRankCount G v r : ℝ) * qE ^ singletonDefect C := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        by_cases hcnt : submatrixRankCount G v r = 0
        · simp [hcnt]
        · obtain ⟨S, hS⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hcnt)
          rw [Finset.mem_filter] at hS
          have hle := card_le_rank_submatrix_add_singletonDefect hC hG (hS.2.1 ▸ hv)
          rw [hS.2.1, hS.2.2] at hle
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hqE (by omega)) (Nat.cast_nonneg _)
    _ = (∑ r ∈ Finset.range (v + 1), (submatrixRankCount G v r : ℝ)) *
          qE ^ singletonDefect C := (Finset.sum_mul _ _ _).symm
    _ = ((Fintype.card ι).choose v : ℝ) * qE ^ singletonDefect C := by
        congr 1; exact_mod_cast sum_submatrixRankCount_eq_choose G v

/-- **Singleton defect upper bound on $\lambda(C)$** (equation (27) in Section 5): for any nonzero
linear code $C \ne \perp$ over a proper extension $[E : F] > 1$,
$$\lambda(C) \le |F|^{|\iota| - [E : F] \dim_E(C)} +
  \left(|F|^{[E : F] h(C)} - |F|^{- [E : F] \dim_E(C)}\right).$$ -/
theorem lambdaMoment_le_pow_add_sub (F : Type*) {E ι : Type*}
    [Field F] [Field E] [Fintype F] [Fintype E] [DecidableEq E] [Algebra F E] [Fintype ι]
    {C : LinearCode E ι} (hC : C ≠ ⊥) (hm : 1 < Module.finrank F E) :
    lambdaMoment F C ≤
      (Fintype.card F : ℝ) ^
          ((Fintype.card ι : ℤ) - (Module.finrank F E * Module.finrank E C : ℤ)) +
        ((Fintype.card F : ℝ) ^ (Module.finrank F E * singletonDefect C : ℤ) -
          (Fintype.card F : ℝ) ^ (- (Module.finrank F E * Module.finrank E C : ℤ))) := by
  obtain ⟨G, hG, -⟩ := TauCeti.LinearCode.exists_isGeneratorMatrix C
  rw [lambdaMoment_eq_sum_submatrixRankCount F hG hm]
  let q : ℝ := Fintype.card F
  let Q : ℝ := Fintype.card E
  let m : ℕ := Module.finrank F E
  let k : ℕ := Module.finrank E C
  let h : ℕ := singletonDefect C
  let n : ℕ := Fintype.card ι
  have hq_gt : 1 < q := by dsimp [q]; exact_mod_cast (Fintype.one_lt_card (α := F))
  have hq_pos : 0 < q := by linarith
  have hQ_eq_nat : Fintype.card E = Fintype.card F ^ m := Module.card_eq_pow_finrank
  have hQ_eq : Q = q ^ m := by dsimp [Q, q]; exact_mod_cast hQ_eq_nat
  have hqQ : q < Q := by rw [hQ_eq]; simpa using pow_lt_pow_right₀ hq_gt hm
  have hQ1 : 1 ≤ Q := by linarith
  have hQ_pos : 0 < Q := by linarith
  have hQq_pos : 0 < Q - q := sub_pos.mpr hqQ
  have hQ1_pos : 0 < Q - 1 := by linarith
  let x : ℝ := (q - 1) / (Q - q)
  have hx_nonneg : 0 ≤ x := div_nonneg (by linarith) hQq_pos.le
  have hpt : ∀ v ∈ Finset.range (n + 1),
      ∑ r ∈ Finset.range (v + 1), (submatrixRankCount G v r : ℝ) * Q ^ (v - r) ≤
        (n.choose v : ℝ) * (Q ^ (- (k : ℤ)) * Q ^ v + (Q ^ (h : ℤ) - Q ^ (- (k : ℤ)))) := by
    intro v _
    by_cases hv : k + h ≤ v
    · rw [sum_submatrixRankCount_mul_pow_eq_of_ge hC hG hv Q]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have hvk : Q ^ (v - k) = Q ^ (- (k : ℤ)) * Q ^ v := by
        have hk_le : k ≤ v := by omega
        rw [← zpow_natCast Q (v - k), ← zpow_natCast Q v, ← zpow_add₀ hQ_pos.ne']
        congr 1; omega
      have hdiff_nonneg : 0 ≤ Q ^ (h : ℤ) - Q ^ (- (k : ℤ)) :=
        sub_nonneg.mpr (zpow_le_zpow_right₀ hQ1 (by omega))
      linarith
    · push Not at hv
      refine (sum_submatrixRankCount_mul_pow_le_of_lt hC hG hv.le hQ1).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      rw [zpow_natCast]
      have hle : Q ^ (- (k : ℤ)) * 1 ≤ Q ^ (- (k : ℤ)) * Q ^ v :=
        mul_le_mul_of_nonneg_left (one_le_pow₀ hQ1) (zpow_nonneg hQ_pos.le _)
      linarith
  have hsum_le :
      ∑ v ∈ Finset.range (n + 1),
        x ^ v * ∑ r ∈ Finset.range (v + 1), (submatrixRankCount G v r : ℝ) * Q ^ (v - r) ≤
      ∑ v ∈ Finset.range (n + 1),
        x ^ v * ((n.choose v : ℝ) * (Q ^ (- (k : ℤ)) * Q ^ v + (Q ^ (h : ℤ) - Q ^ (- (k : ℤ))))) :=
    Finset.sum_le_sum fun v hv ↦
      mul_le_mul_of_nonneg_left (hpt v hv) (pow_nonneg hx_nonneg v)
  have hbinom_x : ∑ v ∈ Finset.range (n + 1), (n.choose v : ℝ) * x ^ v = (1 + x) ^ n := by
    rw [add_comm (1 : ℝ), add_pow]; exact Finset.sum_congr rfl fun v _ ↦ by ring
  have hbinom_xQ :
      ∑ v ∈ Finset.range (n + 1), (n.choose v : ℝ) * (x * Q) ^ v = (1 + x * Q) ^ n := by
    rw [add_comm (1 : ℝ), add_pow]; exact Finset.sum_congr rfl fun v _ ↦ by ring
  have hrhs_eq :
      (∑ v ∈ Finset.range (n + 1),
        x ^ v *
          ((n.choose v : ℝ) * (Q ^ (- (k : ℤ)) * Q ^ v + (Q ^ (h : ℤ) - Q ^ (- (k : ℤ)))))) =
        Q ^ (- (k : ℤ)) * (1 + x * Q) ^ n + (Q ^ (h : ℤ) - Q ^ (- (k : ℤ))) * (1 + x) ^ n := by
    rw [← hbinom_xQ, ← hbinom_x, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [mul_pow]; ring
  rw [hrhs_eq] at hsum_le
  have h1x : ((Q - q) / (Q - 1)) * (1 + x) = 1 := by
    dsimp [x]; field_simp [hQq_pos.ne', hQ1_pos.ne']; ring
  have h1xQ : ((Q - q) / (Q - 1)) * (1 + x * Q) = q := by
    dsimp [x]; field_simp [hQq_pos.ne', hQ1_pos.ne']; ring
  have hpref_nonneg : 0 ≤ ((Q - q) / (Q - 1)) ^ n :=
    pow_nonneg (div_nonneg hQq_pos.le hQ1_pos.le) n
  have hprod_le := mul_le_mul_of_nonneg_left hsum_le hpref_nonneg
  have hprod_simp :
      ((Q - q) / (Q - 1)) ^ n *
        (Q ^ (- (k : ℤ)) * (1 + x * Q) ^ n + (Q ^ (h : ℤ) - Q ^ (- (k : ℤ))) * (1 + x) ^ n) =
      q ^ n * Q ^ (- (k : ℤ)) + (Q ^ (h : ℤ) - Q ^ (- (k : ℤ))) := by
    calc ((Q - q) / (Q - 1)) ^ n *
          (Q ^ (- (k : ℤ)) * (1 + x * Q) ^ n + (Q ^ (h : ℤ) - Q ^ (- (k : ℤ))) * (1 + x) ^ n)
        = (((Q - q) / (Q - 1)) * (1 + x * Q)) ^ n * Q ^ (- (k : ℤ)) +
            (Q ^ (h : ℤ) - Q ^ (- (k : ℤ))) * (((Q - q) / (Q - 1)) * (1 + x)) ^ n := by
          rw [mul_pow, mul_pow]; ring
      _ = q ^ n * Q ^ (- (k : ℤ)) + (Q ^ (h : ℤ) - Q ^ (- (k : ℤ))) := by
          rw [h1xQ, h1x, one_pow, mul_one]
  rw [hprod_simp] at hprod_le
  have hQ_neg_k : Q ^ (- (k : ℤ)) = q ^ (- (m * k : ℤ)) := by
    rw [hQ_eq, ← zpow_natCast q m, ← zpow_mul]; congr 1; ring
  have hQ_h : Q ^ (h : ℤ) = q ^ (m * h : ℤ) := by
    rw [hQ_eq, ← zpow_natCast q m, ← zpow_mul]
  have hqn_mul : q ^ n * q ^ (- (m * k : ℤ)) = q ^ ((n : ℤ) - (m * k : ℤ)) := by
    rw [← zpow_natCast q n, ← zpow_add₀ hq_pos.ne', sub_eq_add_neg]
  rw [hQ_neg_k, hQ_h, hqn_mul] at hprod_le
  exact hprod_le

/-- When $[E : F] = 1$, every linear code $C \le (\iota \to E)$ has maximum trace dimension over
$F$. -/
theorem hasMaxTraceDim_of_finrank_eq_one (F : Type*) {E ι : Type*}
    [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [Finite ι]
    (hm : Module.finrank F E = 1) (C : LinearCode E ι) : HasMaxTraceDim F C := by
  have hsurj : Function.Surjective (Algebra.linearMap F E) := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj (algebraMap F E).injective, Module.finrank_self, hm]
  rw [hasMaxTraceDim_iff_wordTraceMap_ne_zero]
  intro x _ hx0 htr
  refine hx0 (funext fun i ↦ ?_)
  obtain ⟨y, hy⟩ := hsurj (x i)
  have htri : wordTraceMap F E ι x i = 0 := congrFun htr i
  change algebraMap F E y = x i at hy
  rw [wordTraceMap_apply, ← hy, Algebra.trace_algebraMap, hm, one_smul] at htri
  rw [Pi.zero_apply, ← hy, htri, map_zero]

/-- When $[E : F] = 1$, every multiplier vector yields maximum trace dimension, so $P_C = 1$. -/
theorem maxTraceDimProb_eq_one_of_finrank_eq_one (F : Type*) {E ι : Type*}
    [Field F] [Field E] [Fintype E] [Algebra F E] [Fintype ι]
    (hm : Module.finrank F E = 1) (C : LinearCode E ι) : maxTraceDimProb F C = 1 := by
  rw [maxTraceDimProb_def]
  have hfilter : maxTraceDimMultipliers F C = Finset.univ := by
    rw [maxTraceDimMultipliers_def, Finset.filter_eq_self]
    exact fun a _ ↦ hasMaxTraceDim_of_finrank_eq_one F hm (multiplierCode C a)
  have hpos : (Fintype.card (ι → Eˣ) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [hfilter, Finset.card_univ, div_self hpos]

/-- **Theorem 1** (Singleton defect lower bound on the maximum trace dimension probability $P_C$):
for any nonzero linear code $C \le (\iota \to E)$ with dimension $k = \dim_E(C)$ and Singleton
defect $h = h(C) = |\iota| + 1 - k - d(C)$,
$$P_C \ge 1 - \frac{1 - |F|^{- [E : F] (h + k)}}{(|F| - 1) |F|^{|\iota| - [E : F] (h + k)}}.$$ -/
theorem maxTraceDimProb_ge_one_sub_of_singletonDefect (F : Type*) {E ι : Type*}
    [Field F] [Field E] [Fintype F] [Fintype E] [DecidableEq E] [Algebra F E] [Fintype ι]
    {C : LinearCode E ι} (hC : C ≠ ⊥) :
    1 - (1 - (Fintype.card F : ℝ) ^
          (- (Module.finrank F E * (singletonDefect C + Module.finrank E C) : ℤ))) /
        (((Fintype.card F : ℝ) - 1) *
          (Fintype.card F : ℝ) ^
            ((Fintype.card ι : ℤ) -
              (Module.finrank F E * (singletonDefect C + Module.finrank E C) : ℤ))) ≤
      maxTraceDimProb F C := by
  let q : ℝ := Fintype.card F
  let m : ℕ := Module.finrank F E
  let k : ℕ := Module.finrank E C
  let h : ℕ := singletonDefect C
  let n : ℕ := Fintype.card ι
  have hq_gt : 1 < q := by dsimp [q]; exact_mod_cast (Fintype.one_lt_card (α := F))
  have hq_pos : 0 < q := by linarith
  have hm_pos : 0 < m := Module.finrank_pos
  by_cases hm1 : m = 1
  · rw [maxTraceDimProb_eq_one_of_finrank_eq_one F hm1 C]
    have hnum_nonneg : 0 ≤ 1 - q ^ (- (m * (h + k) : ℤ)) := by
      have hneg : - (m * (h + k) : ℤ) ≤ 0 := neg_nonpos.mpr (by positivity)
      have hle : q ^ (- (m * (h + k) : ℤ)) ≤ q ^ (0 : ℤ) := zpow_le_zpow_right₀ hq_gt.le hneg
      rw [zpow_zero] at hle; linarith
    have hden_pos : 0 < (q - 1) * q ^ ((n : ℤ) - (m * (h + k) : ℤ)) :=
      mul_pos (by linarith) (zpow_pos hq_pos _)
    have hdiv_nonneg := div_nonneg hnum_nonneg hden_pos.le
    linarith
  · have hm_gt : 1 < m := by omega
    have hprop4 :=
      maxTraceDimProb_ge_of_lambdaMoment_le F C (lambdaMoment_le_pow_add_sub F hC hm_gt)
    refine le_trans ?_ hprop4
    have hqm_ne : q ^ (m * h : ℤ) ≠ 0 := (zpow_pos hq_pos _).ne'
    have hnum_eq :
        (1 - q ^ (- (m * (h + k) : ℤ))) * q ^ (m * h : ℤ) =
          q ^ (m * h : ℤ) - q ^ (- (m * k : ℤ)) := by
      rw [sub_mul, one_mul, ← zpow_add₀ hq_pos.ne']; congr 2; ring
    have hden_eq :
        ((q - 1) * q ^ ((n : ℤ) - (m * (h + k) : ℤ))) * q ^ (m * h : ℤ) =
          (q - 1) * q ^ ((n : ℤ) - (m * k : ℤ)) := by
      rw [mul_assoc, ← zpow_add₀ hq_pos.ne']; congr 2; ring
    have hfrac_eq :
        (1 - q ^ (- (m * (h + k) : ℤ))) / ((q - 1) * q ^ ((n : ℤ) - (m * (h + k) : ℤ))) =
          (q ^ (m * h : ℤ) - q ^ (- (m * k : ℤ))) / ((q - 1) * q ^ ((n : ℤ) - (m * k : ℤ))) := by
      rw [← mul_div_mul_right _ _ hqm_ne, hnum_eq, hden_eq]
    dsimp [q, m, k, h, n] at hfrac_eq; rw [hfrac_eq]

/-- **Theorem 1 positivity consequence**: if $C \ne \perp$ and
$[E : F] (\dim_E(C) + h(C)) \le |\iota|$, then $P_C > 0$. -/
theorem maxTraceDimProb_pos_of_mul_le_card (F : Type*) {E ι : Type*}
    [Field F] [Field E] [Finite F] [Fintype E] [DecidableEq E] [Algebra F E] [Fintype ι]
    {C : LinearCode E ι} (hC : C ≠ ⊥)
    (hle : Module.finrank F E * (Module.finrank E C + singletonDefect C) ≤ Fintype.card ι) :
    0 < maxTraceDimProb F C := by
  let _ : Fintype F := Fintype.ofFinite F
  have hmain := maxTraceDimProb_ge_one_sub_of_singletonDefect F hC
  refine lt_of_lt_of_le ?_ hmain
  have hq2 : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast (Fintype.one_lt_card (α := F))
  let q : ℝ := Fintype.card F
  let M : ℕ := Module.finrank F E * (singletonDefect C + Module.finrank E C)
  have hq1 : 1 ≤ q := by change 1 ≤ (Fintype.card F : ℝ); linarith
  have hq_gt : 1 < q := by change 1 < (Fintype.card F : ℝ); linarith
  have hq_pos : 0 < q := by linarith
  have hnt : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hC
  have hk_pos : 0 < Module.finrank E C := Module.finrank_pos
  have hM_pos : 0 < M := Nat.mul_pos Module.finrank_pos (by omega)
  have hpow_pos : 0 < q ^ (- (M : ℤ)) := zpow_pos hq_pos _
  have hpow_lt_one : q ^ (- (M : ℤ)) < 1 := by
    rw [← zpow_zero q]; exact zpow_lt_zpow_right₀ hq_gt (by omega)
  have hM_le : M ≤ Fintype.card ι := by simpa [M, add_comm] using hle
  have hden_ge_one : 1 ≤ (q - 1) * q ^ ((Fintype.card ι : ℤ) - (M : ℤ)) := by
    have h1 : 1 ≤ q - 1 := by change 1 ≤ (Fintype.card F : ℝ) - 1; linarith
    have h2 : 1 ≤ q ^ ((Fintype.card ι : ℤ) - (M : ℤ)) := by
      rw [← zpow_zero q]; exact zpow_le_zpow_right₀ hq1 (by omega)
    nlinarith
  have hden_pos : 0 < (q - 1) * q ^ ((Fintype.card ι : ℤ) - (M : ℤ)) := by linarith
  have hfrac_lt_one :
      (1 - q ^ (- (M : ℤ))) / ((q - 1) * q ^ ((Fintype.card ι : ℤ) - (M : ℤ))) < 1 := by
    rw [div_lt_iff₀ hden_pos]; linarith
  push_cast [M] at hfrac_lt_one
  dsimp [q] at hfrac_lt_one; linarith

/-- **Existence of a multiplier vector with maximum trace dimension**: if $C \ne \perp$ and
$[E : F] (\dim_E(C) + h(C)) \le |\iota|$, then there exists $\bm{a} : \iota \to E^\times$ such that
$C_{\bm{a}}$ has maximum trace dimension over $F$. -/
theorem exists_hasMaxTraceDim_of_mul_le_card (F : Type*) {E ι : Type*}
    [Field F] [Field E] [Finite F] [Finite E] [DecidableEq E] [Algebra F E] [Fintype ι]
    {C : LinearCode E ι} (hC : C ≠ ⊥)
    (hle : Module.finrank F E * (Module.finrank E C + singletonDefect C) ≤ Fintype.card ι) :
    ∃ a : ι → Eˣ, HasMaxTraceDim F (multiplierCode C a) := by
  let _ : Fintype E := Fintype.ofFinite E
  exact (maxTraceDimProb_pos_iff F C).mp (maxTraceDimProb_pos_of_mul_le_card F hC hle)

/-- Equivalence in Theorem 1: for a nonzero linear code $C \ne \perp$ over a finite field extension
$E / F$ of degree $m = [E : F]$, the condition $m (k + h) \le n$ is equivalent to the minimum
distance lower bound $d \ge n (1 - 1 / m) + 1$. -/
theorem mul_finrank_add_singletonDefect_le_iff_minDist (F : Type*) {E ι : Type*}
    [Field F] [Field E] [DecidableEq E] [Algebra F E] [FiniteDimensional F E] [Fintype ι]
    {C : LinearCode E ι} (hC : C ≠ ⊥) :
    Module.finrank F E * (Module.finrank E C + singletonDefect C) ≤ Fintype.card ι ↔
      (Fintype.card ι : ℝ) * (1 - 1 / (Module.finrank F E : ℝ)) + 1 ≤
        ((C : Set (ι → E)).hammingMinDist : ℝ) := by
  have hm_pos : (0 : ℝ) < (Module.finrank F E : ℝ) := by
    exact_mod_cast (Module.finrank_pos (R := F) (M := E))
  have hsum := finrank_add_singletonDefect_add_hammingMinDist_eq hC
  have hsum_real :
      (Module.finrank E C + singletonDefect C : ℝ) =
        (Fintype.card ι : ℝ) + 1 - ((C : Set (ι → E)).hammingMinDist : ℝ) := by
    have hcast :
        (Module.finrank E C : ℝ) + (singletonDefect C : ℝ) +
          ((C : Set (ι → E)).hammingMinDist : ℝ) = (Fintype.card ι : ℝ) + 1 := by
      exact_mod_cast hsum
    linarith
  have hiff_real :
      Module.finrank F E * (Module.finrank E C + singletonDefect C) ≤ Fintype.card ι ↔
        (Module.finrank F E : ℝ) * ((Module.finrank E C : ℝ) + (singletonDefect C : ℝ)) ≤
          (Fintype.card ι : ℝ) := by exact_mod_cast Iff.rfl
  rw [hiff_real, hsum_real]
  constructor <;> intro hle
  · have hdiv :
        (Fintype.card ι : ℝ) + 1 - ((C : Set (ι → E)).hammingMinDist : ℝ) ≤
          (Fintype.card ι : ℝ) / (Module.finrank F E : ℝ) := by
      rw [le_div_iff₀ hm_pos, mul_comm]; exact hle
    linarith [mul_sub_one (Fintype.card ι : ℝ) (1 / (Module.finrank F E : ℝ)),
      one_div_mul_eq_div (Module.finrank F E : ℝ) (Fintype.card ι : ℝ)]
  · have hdiv :
        (Fintype.card ι : ℝ) + 1 - ((C : Set (ι → E)).hammingMinDist : ℝ) ≤
          (Fintype.card ι : ℝ) / (Module.finrank F E : ℝ) := by
      linarith [mul_sub_one (Fintype.card ι : ℝ) (1 / (Module.finrank F E : ℝ)),
        one_div_mul_eq_div (Module.finrank F E : ℝ) (Fintype.card ι : ℝ)]
    rw [le_div_iff₀ hm_pos, mul_comm] at hdiv; exact hdiv

/-- **Effective Monte Carlo guarantee ($P_C \ge 1/2$)**: if $C \ne \perp$,
$[E : F] (\dim_E(C) + h(C)) \le |\iota|$, and
$(|F|, |\iota|) \ne (2, [E : F] (\dim_E(C) + h(C)))$, then $P_C \ge 1 / 2$. -/
theorem one_half_le_maxTraceDimProb (F : Type*) {E ι : Type*}
    [Field F] [Field E] [Fintype F] [Fintype E] [DecidableEq E] [Algebra F E] [Fintype ι]
    {C : LinearCode E ι} (hC : C ≠ ⊥)
    (hle : Module.finrank F E * (Module.finrank E C + singletonDefect C) ≤ Fintype.card ι)
    (hne :
      ¬ (Fintype.card F = 2 ∧
        Fintype.card ι = Module.finrank F E * (Module.finrank E C + singletonDefect C))) :
    (1 : ℝ) / 2 ≤ maxTraceDimProb F C := by
  have hmain := maxTraceDimProb_ge_one_sub_of_singletonDefect F hC
  refine le_trans ?_ hmain
  have hq2_nat : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq2 : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hq2_nat
  let q : ℝ := Fintype.card F
  let M : ℕ := Module.finrank F E * (singletonDefect C + Module.finrank E C)
  have hq1 : (1 : ℝ) ≤ q := by change 1 ≤ (Fintype.card F : ℝ); linarith
  have hq_pos : 0 < q := by linarith
  have hM_le : M ≤ Fintype.card ι := by simpa [M, add_comm] using hle
  have hpow_pos : 0 < q ^ (- (M : ℤ)) := zpow_pos hq_pos _
  have hnum_le_one : 1 - q ^ (- (M : ℤ)) ≤ 1 := by linarith
  have hden_ge_two : 2 ≤ (q - 1) * q ^ ((Fintype.card ι : ℤ) - (M : ℤ)) := by
    by_cases hq_eq : Fintype.card F = 2
    · have hn_ne : Fintype.card ι ≠ M := fun hEq ↦
        hne ⟨hq_eq, by simpa [M, add_comm] using hEq⟩
      have hq_val : q = 2 := by change (Fintype.card F : ℝ) = 2; exact_mod_cast hq_eq
      have hz_ge : (2 : ℝ) ^ (1 : ℤ) ≤ (2 : ℝ) ^ ((Fintype.card ι : ℤ) - (M : ℤ)) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      rw [zpow_one] at hz_ge; rw [hq_val]; linarith
    · have hq3_nat : 3 ≤ Fintype.card F := by omega
      have hq3 : (3 : ℝ) ≤ q := by change (3 : ℝ) ≤ (Fintype.card F : ℝ); exact_mod_cast hq3_nat
      have hz_ge : (1 : ℝ) ≤ q ^ ((Fintype.card ι : ℤ) - (M : ℤ)) := by
        rw [← zpow_zero q]; exact zpow_le_zpow_right₀ hq1 (by omega)
      nlinarith
  have hden_pos : 0 < (q - 1) * q ^ ((Fintype.card ι : ℤ) - (M : ℤ)) := by linarith
  have hfrac_le_half :
      (1 - q ^ (- (M : ℤ))) / ((q - 1) * q ^ ((Fintype.card ι : ℤ) - (M : ℤ))) ≤
        1 / 2 := by rw [div_le_iff₀ hden_pos]; linarith
  push_cast [M] at hfrac_le_half
  dsimp [q] at hfrac_le_half; linarith

end SingletonDefectBound

/-! ### Section 4: The dimension of random alternant codes (Definition 2 & Proposition 2) -/

section RandomAlternantCodes

/-- For a fixed support vector $\bm{x} : \iota \to E$ and degree bound $k$, the finite set of
multiplier vectors $\bm{a} \in (E^\times)^\iota$ for which the alternant code
$\mathcal{A}_k(\bm{x}, \bm{a})$ attains minimal dimension $|\iota| - [E : F] k$. -/
def alternantMinDimMultipliers (F : Type*) {E ι : Type*} [Field F] [Field E] [Fintype E]
    [Algebra F E] [Fintype ι] (x : ι → E) (k : ℕ) : Finset (ι → Eˣ) :=
  Finset.univ.filter fun a : ι → Eˣ ↦
    Module.finrank F (alternantCode F x a k) = Fintype.card ι - Module.finrank F E * k

/-- Defining equation for `alternantMinDimMultipliers`. -/
theorem alternantMinDimMultipliers_def (F : Type*) {E ι : Type*} [Field F] [Field E] [Fintype E]
    [Algebra F E] [Fintype ι] (x : ι → E) (k : ℕ) :
    alternantMinDimMultipliers F x k =
      Finset.univ.filter fun a : ι → Eˣ ↦
        Module.finrank F (alternantCode F x a k) = Fintype.card ι - Module.finrank F E * k := (rfl)

/-- When $\bm{x}$ is injective and $[E : F] k \le |\iota|$, the multiplier vectors giving
$\mathcal{A}_k(\bm{x}, \bm{a})$ minimal dimension $|\iota| - [E : F] k$ are precisely the multiplier
vectors giving the Reed–Solomon code $\mathrm{RS}_k(\bm{x})$ maximum trace dimension over $F$. -/
theorem alternantMinDimMultipliers_eq_maxTraceDimMultipliers (F : Type*) {E ι : Type*}
    [Field F] [Field E] [Fintype E] [Algebra F E] [Algebra.IsSeparable F E] [Fintype ι]
    {x : ι → E} (hx : Function.Injective x)
    {k : ℕ} (hmk : Module.finrank F E * k ≤ Fintype.card ι) :
    alternantMinDimMultipliers F x k =
      maxTraceDimMultipliers F (TauCeti.reedSolomonCode x k) := by
  ext a
  rw [alternantMinDimMultipliers_def, Finset.mem_filter, mem_maxTraceDimMultipliers,
    finrank_alternantCode_eq_card_sub_mul_iff F hx a hmk,
    grsCode_eq_multiplierCode_reedSolomonCode]
  simp

/-- For any fixed injective support vector $\bm{x} : \iota \to E$ and $1 \le k$ with
$[E : F] k \le |\iota|$, the proportion of multiplier vectors $\bm{a} \in (E^\times)^\iota$ for
which $\dim_F(\mathcal{A}_k(\bm{x}, \bm{a})) = |\iota| - [E : F] k$ equals
$P_{\mathrm{RS}_k(\bm{x})}$ and is at least
$$1 - \frac{1 - |F|^{- [E : F] k}}{(|F| - 1) |F|^{|\iota| - [E : F] k}}.$$ -/
theorem alternantMinDimMultipliers_prob_ge (F : Type*) {E ι : Type*}
    [Field F] [Field E] [Fintype F] [Fintype E] [Algebra F E] [Fintype ι]
    {x : ι → E} (hx : Function.Injective x)
    {k : ℕ} (hk1 : 1 ≤ k) (hmk : Module.finrank F E * k ≤ Fintype.card ι) :
    1 - (1 - (Fintype.card F : ℝ) ^ (- (Module.finrank F E * k : ℤ))) /
        (((Fintype.card F : ℝ) - 1) *
          (Fintype.card F : ℝ) ^ ((Fintype.card ι : ℤ) - (Module.finrank F E * k : ℤ))) ≤
      ((alternantMinDimMultipliers F x k).card : ℝ) / (Fintype.card (ι → Eˣ) : ℝ) := by
  classical
  have hk : k ≤ Fintype.card ι := (Nat.le_mul_of_pos_left k Module.finrank_pos).trans hmk
  rw [alternantMinDimMultipliers_eq_maxTraceDimMultipliers F hx hmk, ← maxTraceDimProb_def]
  have hmds : TauCeti.IsMDS (TauCeti.reedSolomonCode x k) :=
    TauCeti.isMDS_reedSolomonCode hx hk1 hk
  simpa [singletonDefect_eq_zero_of_isMDS hmds, TauCeti.finrank_reedSolomonCode hx hk] using
    maxTraceDimProb_ge_one_sub_of_singletonDefect F hmds.ne_bot

/-- `Fintype` instance on the space of injective support vectors
$\{\bm{x} : \iota \to E \mid \mathrm{Injective}(\bm{x})\}$ over a finite field $E$ and finite
coordinate set $\iota$. -/
instance instFintypeInjectiveSupport (E ι : Type*) [Fintype E]
    [Fintype ι] : Fintype {x : ι → E // Function.Injective x} :=
  Fintype.ofFinite {x : ι → E // Function.Injective x}

/-- The finite set of support-multiplier pairs
$(\bm{x}, \bm{a}) \in \{\bm{x} : \iota \to E \mid \mathrm{Injective}(\bm{x})\} \times
(E^\times)^\iota$ for which the random alternant code $\mathcal{A}_k(\bm{x}, \bm{a})$ has minimal
dimension $|\iota| - [E : F] k$. -/
def randomAlternantMinDimPairs (F E ι : Type*) [Field F] [Field E] [Fintype E]
    [Algebra F E] [Fintype ι] (k : ℕ) :
    Finset ({x : ι → E // Function.Injective x} × (ι → Eˣ)) :=
  Finset.univ.filter fun p : {x : ι → E // Function.Injective x} × (ι → Eˣ) ↦
    Module.finrank F (alternantCode F p.1.1 p.2 k) = Fintype.card ι - Module.finrank F E * k

/-- Defining equation for `randomAlternantMinDimPairs`. -/
theorem randomAlternantMinDimPairs_def (F E ι : Type*) [Field F] [Field E] [Fintype E]
    [Algebra F E] [Fintype ι] (k : ℕ) :
    randomAlternantMinDimPairs F E ι k =
      Finset.univ.filter fun p : {x : ι → E // Function.Injective x} × (ι → Eˣ) ↦
        Module.finrank F (alternantCode F p.1.1 p.2 k) =
          Fintype.card ι - Module.finrank F E * k := (rfl)

/-- **Probability that a random alternant code has minimal dimension $n - mk$** (Section 4,
Definition 2): the uniform proportion of pairs $(\bm{x}, \bm{a})$ of an injective support vector
$\bm{x} : \iota \to E$ and a multiplier vector $\bm{a} : \iota \to E^\times$ for which
$\dim_F(\mathcal{A}_k(\bm{x}, \bm{a})) = |\iota| - [E : F] k$. -/
def randomAlternantMinDimProb (F E ι : Type*) [Field F] [Field E] [Fintype E]
    [Algebra F E] [Fintype ι] (k : ℕ) : ℝ :=
  ((randomAlternantMinDimPairs F E ι k).card : ℝ) /
    (Fintype.card ({x : ι → E // Function.Injective x} × (ι → Eˣ)) : ℝ)

/-- Defining equation for `randomAlternantMinDimProb`. -/
theorem randomAlternantMinDimProb_def (F E ι : Type*) [Field F] [Field E] [Fintype E]
    [Algebra F E] [Fintype ι] (k : ℕ) :
    randomAlternantMinDimProb F E ι k =
      ((randomAlternantMinDimPairs F E ι k).card : ℝ) /
        (Fintype.card ({x : ι → E // Function.Injective x} × (ι → Eˣ)) : ℝ) := (rfl)

/-- **Proposition 2** (Section 4, lower bound on the probability that a random alternant code has
minimal dimension $n - mk$): for $1 \le k$ and $[E : F] k \le |\iota| \le |E|$,
$$\mathrm{Prob}\left(\dim_F(\mathcal{A}_k(\bm{x}, \bm{a})) = |\iota| - [E : F] k\right) \ge
  1 - \frac{1 - |F|^{- [E : F] k}}{(|F| - 1) |F|^{|\iota| - [E : F] k}}.$$ -/
theorem randomAlternantMinDimProb_ge (F E ι : Type*)
    [Field F] [Field E] [Fintype F] [Fintype E] [Algebra F E]
    [Fintype ι]
    {k : ℕ} (hk1 : 1 ≤ k) (hmk : Module.finrank F E * k ≤ Fintype.card ι)
    (hnE : Fintype.card ι ≤ Fintype.card E) :
    1 - (1 - (Fintype.card F : ℝ) ^ (- (Module.finrank F E * k : ℤ))) /
        (((Fintype.card F : ℝ) - 1) *
          (Fintype.card F : ℝ) ^ ((Fintype.card ι : ℤ) - (Module.finrank F E * k : ℤ))) ≤
      randomAlternantMinDimProb F E ι k := by
  let Supp := {x : ι → E // Function.Injective x}
  let Mult := ι → Eˣ
  let B : ℝ :=
    1 - (1 - (Fintype.card F : ℝ) ^ (- (Module.finrank F E * k : ℤ))) /
        (((Fintype.card F : ℝ) - 1) *
          (Fintype.card F : ℝ) ^ ((Fintype.card ι : ℤ) - (Module.finrank F E * k : ℤ)))
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hnE
  have hSupp_nonempty : Nonempty Supp := ⟨⟨emb, emb.injective⟩⟩
  have hSupp_pos : (0 : ℝ) < (Fintype.card Supp : ℝ) := by exact_mod_cast Fintype.card_pos
  have hMult_pos : (0 : ℝ) < (Fintype.card Mult : ℝ) := by exact_mod_cast Fintype.card_pos
  have hfiber_card :
      (randomAlternantMinDimPairs F E ι k).card =
        ∑ x : Supp, (alternantMinDimMultipliers F x.1 k).card := by
    rw [randomAlternantMinDimPairs_def, ← Finset.univ_product_univ, Finset.card_filter,
      Finset.sum_product]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [alternantMinDimMultipliers_def, Finset.card_filter]
  rw [randomAlternantMinDimProb_def]
  change B ≤ ((randomAlternantMinDimPairs F E ι k).card : ℝ) / (Fintype.card (Supp × Mult) : ℝ)
  rw [hfiber_card, Fintype.card_prod, Nat.cast_mul, Nat.cast_sum,
    le_div_iff₀ (mul_pos hSupp_pos hMult_pos)]
  calc B * ((Fintype.card Supp : ℝ) * (Fintype.card Mult : ℝ))
      = ∑ _x : Supp, B * (Fintype.card Mult : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    _ ≤ ∑ x : Supp, ((alternantMinDimMultipliers F x.1 k).card : ℝ) :=
        Finset.sum_le_sum fun x _ ↦
          (le_div_iff₀ hMult_pos).mp (alternantMinDimMultipliers_prob_ge F x.2 hk1 hmk)

end RandomAlternantCodes

end Papers.arxiv_2309_00687

end
