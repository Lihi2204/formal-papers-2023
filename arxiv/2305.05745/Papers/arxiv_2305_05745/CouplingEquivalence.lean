module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanina Y. Shkel, Anuj Kumar Yadav,
   "Information Spectrum Converse for Minimum Entropy Couplings and Functional Representations",
   arXiv:2305.05745 (v1), https://arxiv.org/abs/2305.05745v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.InformationSpectrum.Basic
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import TauCeti.MeasureTheory.OptimalTransport.MultiMarginal.Basic

import TauCeti.Probability.ProbabilityMassFunction.Marginal

/-!
# Minimum Entropy Couplings and Functional Representations

Formalization of conditional probability mass functions, functional representations, their
characterizations via vanishing conditional Shannon entropy $H(X \mid Y, Z) = 0$ and vanishing
mutual information $I(Y; Z) = 0$, discrete multi-marginal couplings, minimum base-$2$ Rényi
entropy functionals, the equivalence between minimum entropy functional representations and
minimum entropy couplings across all Rényi orders $\alpha \in [0, \infty)$ (including joint and
marginal Rényi entropy identities), and a correlated binary benchmark witness.

## Main declarations

- `Papers.arxiv_2305_05745.condPMF`, `Papers.arxiv_2305_05745.condPMF_def`,
  `Papers.arxiv_2305_05745.condPMF_apply`, `Papers.arxiv_2305_05745.mul_condPMF_apply`,
  `Papers.arxiv_2305_05745.tsum_snd_mul_condPMF_eq`.
- `Papers.arxiv_2305_05745.IsFunctionalRep`, `Papers.arxiv_2305_05745.isFunctionalRep_def`,
  `Papers.arxiv_2305_05745.isFunctionalRep_iff`,
  `Papers.arxiv_2305_05745.isFunctionalRep_iff_pointwise`,
  `Papers.arxiv_2305_05745.isFunctionalRep_condPMF_eq`,
  `Papers.arxiv_2305_05745.isFunctionalRep_iff_exists_jointPMF`.
- `Papers.arxiv_2305_05745.pmfCondShannonEntropy`,
  `Papers.arxiv_2305_05745.pmfCondShannonEntropy_def`,
  `Papers.arxiv_2305_05745.pmfCondShannonEntropy_eq_zero_iff`,
  `Papers.arxiv_2305_05745.condEntropyReal_toMeasure_eq_zero_iff`,
  `Papers.arxiv_2305_05745.mutualInfo_toMeasure_eq_zero_iff`,
  `Papers.arxiv_2305_05745.pmfCondShannonEntropy_and_mutualInfo_eq_zero_iff_isFunctionalRep`,
  `Papers.arxiv_2305_05745.condEntropyReal_and_mutualInfo_eq_zero_iff_isFunctionalRep`,
  `Papers.arxiv_2305_05745.minEntropyFunctionalRep`,
  `Papers.arxiv_2305_05745.minEntropyFunctionalRep_def`,
  `Papers.arxiv_2305_05745.minEntropyFunctionalRep_le_of_isFunctionalRep`,
  `Papers.arxiv_2305_05745.le_minEntropyFunctionalRep_iff`,
  `Papers.arxiv_2305_05745.minEntropyFunctionalRep_eq_sInf_jointPMF`,
  `Papers.arxiv_2305_05745.minEntropyFunctionalRep_eq_sInf_condEntropyReal_mutualInfo`.
- `Papers.arxiv_2305_05745.IsCoupling`, `Papers.arxiv_2305_05745.isCoupling_def`,
  `Papers.arxiv_2305_05745.isCoupling_iff`,
  `Papers.arxiv_2305_05745.isCoupling_iff_isMultiCoupling`,
  `Papers.arxiv_2305_05745.minEntropyCoupling`,
  `Papers.arxiv_2305_05745.minEntropyCoupling_def`,
  `Papers.arxiv_2305_05745.minEntropyCoupling_le_of_isCoupling`,
  `Papers.arxiv_2305_05745.le_minEntropyCoupling_iff`,
  `Papers.arxiv_2305_05745.minEntropyCoupling_congr_equiv`.
- `Papers.arxiv_2305_05745.pmfRenyiEntropyBits_fst_le`,
  `Papers.arxiv_2305_05745.pmfRenyiEntropyBits_snd_le`,
  `Papers.arxiv_2305_05745.pmfRenyiEntropyBits_graph_eq`,
  `Papers.arxiv_2305_05745.pmfRenyiEntropyBits_joint_functionalRep_eq`,
  `Papers.arxiv_2305_05745.pmfRenyiEntropyBits_functionalRep_tuple_le`,
  `Papers.arxiv_2305_05745.minEntropyFunctionalRep_eq_minEntropyCoupling`,
  `Papers.arxiv_2305_05745.minEntropyFunctionalRep_eq_minEntropyCoupling_of_support`,
  `Papers.arxiv_2305_05745.minEntropyFunctionalRep_eq_minEntropyCoupling_fin`,
  `Papers.arxiv_2305_05745.exists_nondegenerate_functionalRep_coupling`.

## Source correspondence

In `main.tex` (arXiv:2305.05745v1, Section II-B and Appendix A):
- Conditional distribution and product rule: `condPMF`, `condPMF_def`, `condPMF_apply`,
  `mul_condPMF_apply`, `tsum_snd_mul_condPMF_eq`.
- Functional representation, vanishing conditional Shannon entropy $H(X \mid Y, Z) = 0$
  (`\eqref{eq:frl1}`), vanishing mutual information $I(Y; Z) = 0$ (`\eqref{eq:frl2}`), and
  Definition 1:
  `IsFunctionalRep`, `isFunctionalRep_def`, `isFunctionalRep_iff`,
  `isFunctionalRep_iff_pointwise`, `isFunctionalRep_condPMF_eq`,
  `isFunctionalRep_iff_exists_jointPMF`, `pmfCondShannonEntropy`, `pmfCondShannonEntropy_def`,
  `pmfCondShannonEntropy_eq_zero_iff`, `condEntropyReal_toMeasure_eq_zero_iff`,
  `mutualInfo_toMeasure_eq_zero_iff`,
  `pmfCondShannonEntropy_and_mutualInfo_eq_zero_iff_isFunctionalRep`,
  `condEntropyReal_and_mutualInfo_eq_zero_iff_isFunctionalRep`, `minEntropyFunctionalRep`,
  `minEntropyFunctionalRep_def`, `minEntropyFunctionalRep_le_of_isFunctionalRep`,
  `le_minEntropyFunctionalRep_iff`, `minEntropyFunctionalRep_eq_sInf_jointPMF`,
  `minEntropyFunctionalRep_eq_sInf_condEntropyReal_mutualInfo`.
- Discrete couplings and Definition 2: `IsCoupling`, `isCoupling_def`,
  `isCoupling_iff`, `isCoupling_iff_isMultiCoupling`, `minEntropyCoupling`,
  `minEntropyCoupling_def`, `minEntropyCoupling_le_of_isCoupling`,
  `le_minEntropyCoupling_iff`, `minEntropyCoupling_congr_equiv`.
- Lemma 1, Remark 2, and non-vacuity witness:
  `pmfRenyiEntropyBits_fst_le`, `pmfRenyiEntropyBits_snd_le`, `pmfRenyiEntropyBits_graph_eq`,
  `pmfRenyiEntropyBits_joint_functionalRep_eq`, `pmfRenyiEntropyBits_functionalRep_tuple_le`,
  `minEntropyFunctionalRep_eq_minEntropyCoupling`,
  `minEntropyFunctionalRep_eq_minEntropyCoupling_of_support`,
  `minEntropyFunctionalRep_eq_minEntropyCoupling_fin`,
  `exists_nondegenerate_functionalRep_coupling`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory PaperLib.InformationTheory

universe u v w

namespace Papers.arxiv_2305_05745

/-! ### Conditional Distribution -/

section ConditionalPMF

variable {X Y : Type*}

/-- Conditional probability mass function $P_{X \mid Y = y}$ of the first coordinate given
$Y = y$, defined whenever the second marginal satisfies $P_Y(y) \ne 0$. -/
def condPMF (P : PMF (X × Y)) (y : Y) (hy : P.map Prod.snd y ≠ 0) : PMF X :=
  (P.fiberCond Prod.snd y hy).map Prod.fst

/-- Definitional unfolding of `condPMF`. -/
lemma condPMF_def (P : PMF (X × Y)) (y : Y) (hy : P.map Prod.snd y ≠ 0) :
    condPMF P y hy = (P.fiberCond Prod.snd y hy).map Prod.fst := rfl

/-- Pointwise evaluation $P_{X \mid Y = y}(x) = P(x, y) P_Y(y)^{-1}$. -/
@[simp, grind =]
lemma condPMF_apply (P : PMF (X × Y)) (y : Y) (hy : P.map Prod.snd y ≠ 0) (x : X) :
    condPMF P y hy x = P (x, y) * (P.map Prod.snd y)⁻¹ := by
  classical
  rw [condPMF_def, PMF.map_apply]
  refine (tsum_eq_single (x, y) fun z hz ↦ ?_).trans (by simp)
  by_cases hzx : x = z.1
  · have hzy : z.2 ≠ y := fun h ↦ hz (Prod.ext hzx.symm h)
    simp [hzx, hzy]
  · simp [hzx]

/-- Product rule $P_Y(y) P_{X \mid Y = y}(x) = P(x, y)$ whenever $P_Y(y) \ne 0$. -/
lemma mul_condPMF_apply (P : PMF (X × Y)) (y : Y) (hy : P.map Prod.snd y ≠ 0) (x : X) :
    P.map Prod.snd y * condPMF P y hy x = P (x, y) := by
  rw [condPMF_apply, mul_comm, mul_assoc,
    ENNReal.inv_mul_cancel hy ((P.map Prod.snd).apply_ne_top y), mul_one]

private lemma apply_eq_zero_of_map_snd_eq_zero (P : PMF (X × Y)) {y : Y}
    (hy : P.map Prod.snd y = 0) (x : X) : P (x, y) = 0 := by
  have hle : P (x, y) ≤ P.map Prod.snd y := by
    rw [PMF.map_snd_apply]
    exact le_tsum (fun x' ↦ P (x', y)) x
  exact le_antisymm (hle.trans_eq hy) zero_le

/-- Law of total probability: summing $P_Y(y) P_{X \mid Y = y}(x)$ over the support of $P_Y$
recovers the first marginal $P_X(x)$. -/
theorem tsum_snd_mul_condPMF_eq (P : PMF (X × Y)) (x : X) :
    (∑' y : {y : Y // P.map Prod.snd y ≠ 0}, P.map Prod.snd y.1 * condPMF P y.1 y.2 x) =
      P.map Prod.fst x := by
  rw [PMF.map_fst_apply]
  have hsub : (∑' y : {y : Y // P.map Prod.snd y ≠ 0}, P (x, y.1)) = ∑' y : Y, P (x, y) := by
    change (∑' y : ({y : Y | P.map Prod.snd y ≠ 0} : Set Y), P (x, y.1)) = ∑' y : Y, P (x, y)
    rw [tsum_subtype {y : Y | P.map Prod.snd y ≠ 0} (fun y ↦ P (x, y))]
    refine tsum_congr fun y ↦ ?_
    by_cases hy : P.map Prod.snd y = 0
    · simp only [Set.mem_ofPred_eq, not_not, hy, Set.indicator_of_notMem,
        apply_eq_zero_of_map_snd_eq_zero P hy x]
    · simp only [Set.mem_ofPred_eq, ne_eq, hy, not_false_eq_true, Set.indicator_of_mem]
  rw [← hsub]
  exact tsum_congr fun y ↦ mul_condPMF_apply P y.1 y.2 x

end ConditionalPMF

/-! ### Functional Representations -/

section FunctionalRepresentation

/-- A pair `(pZ, g)` with `pZ : PMF Z` and `g : Y → Z → X` is a functional representation of
`P : PMF (X × Y)` if pushing forward the independent product `(P.map Prod.snd).prod pZ` along
`(y, z) ↦ (g y z, y)` reproduces `P`. -/
def IsFunctionalRep {X Y Z : Type*} (P : PMF (X × Y)) (pZ : PMF Z) (g : Y → Z → X) : Prop :=
  ((P.map Prod.snd).prod pZ).map (fun yz ↦ (g yz.1 yz.2, yz.1)) = P

/-- Definitional unfolding of `IsFunctionalRep`. -/
lemma isFunctionalRep_def {X Y Z : Type*} (P : PMF (X × Y)) (pZ : PMF Z) (g : Y → Z → X) :
    IsFunctionalRep P pZ g =
      (((P.map Prod.snd).prod pZ).map (fun yz ↦ (g yz.1 yz.2, yz.1)) = P) := rfl

/-- Characterization of `IsFunctionalRep`. -/
@[simp, grind =]
lemma isFunctionalRep_iff {X Y Z : Type*} (P : PMF (X × Y)) (pZ : PMF Z) (g : Y → Z → X) :
    IsFunctionalRep P pZ g ↔
      ((P.map Prod.snd).prod pZ).map (fun yz ↦ (g yz.1 yz.2, yz.1)) = P := Iff.rfl

private lemma map_prod_snd_prod_apply {X Y Z : Type*} (P : PMF (X × Y)) (pZ : PMF Z)
    (g : Y → Z → X) (x : X) (y : Y) :
    ((P.map Prod.snd).prod pZ).map (fun yz ↦ (g yz.1 yz.2, yz.1)) (x, y) =
      P.map Prod.snd y * pZ.map (g y) x := by
  classical
  rw [PMF.map_apply, _root_.tsum_prod']
  dsimp only
  rw [tsum_eq_single y]
  · rw [PMF.map_apply (g y) pZ x, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun z ↦ ?_
    rw [PMF.prod_apply]
    by_cases hx : x = g y z <;> simp [hx]
  · intro y' hy'
    refine (tsum_congr fun z ↦ ?_).trans tsum_zero
    split_ifs with h
    · exact False.elim (hy' (congrArg Prod.snd h).symm)
    · rfl

/-- Pointwise product-rule characterization of a functional representation `IsFunctionalRep`. -/
lemma isFunctionalRep_iff_pointwise {X Y Z : Type*} (P : PMF (X × Y)) (pZ : PMF Z)
    (g : Y → Z → X) :
    IsFunctionalRep P pZ g ↔ ∀ x y, P.map Prod.snd y * pZ.map (g y) x = P (x, y) := by
  rw [isFunctionalRep_iff, PMF.ext_iff, Prod.forall]
  refine forall₂_congr fun x y ↦ ?_
  rw [map_prod_snd_prod_apply]

/-- In any functional representation `(pZ, g)` of `P`, the pushforward `pZ.map (g y)` coincides
with the conditional distribution `condPMF P y hy` whenever `P.map Prod.snd y ≠ 0`. -/
theorem isFunctionalRep_condPMF_eq {X Y Z : Type*} {P : PMF (X × Y)} {pZ : PMF Z}
    {g : Y → Z → X} (h : IsFunctionalRep P pZ g) {y : Y} (hy : P.map Prod.snd y ≠ 0) :
    pZ.map (g y) = condPMF P y hy := by
  ext x
  have h1 : P.map Prod.snd y * pZ.map (g y) x = P (x, y) :=
    (isFunctionalRep_iff_pointwise P pZ g).mp h x y
  have h2 : P.map Prod.snd y * condPMF P y hy x = P (x, y) :=
    mul_condPMF_apply P y hy x
  have hcancel := congrArg (fun t ↦ (P.map Prod.snd y)⁻¹ * t) (h1.trans h2.symm)
  rwa [← mul_assoc, ← mul_assoc,
    ENNReal.inv_mul_cancel hy ((P.map Prod.snd).apply_ne_top y), one_mul, one_mul] at hcancel

/-- A pair `(pZ, g)` is a functional representation of `P : PMF (X × Y)` if and only if there
exists a joint distribution `P_XYZ : PMF (X × Y × Z)` whose `(X, Y)`-marginal is `P`, whose
`(Y, Z)`-marginal is the independent product `(P.map Prod.snd).prod pZ`, and which satisfies
`P_XYZ (x, y, z) = if x = g y z then P.map Prod.snd y * pZ z else 0`. -/
theorem isFunctionalRep_iff_exists_jointPMF {X Y Z : Type*} [DecidableEq X]
    (P : PMF (X × Y)) (pZ : PMF Z) (g : Y → Z → X) :
    IsFunctionalRep P pZ g ↔
      ∃ P_XYZ : PMF (X × Y × Z),
        P_XYZ.map (fun xyz ↦ (xyz.1, xyz.2.1)) = P ∧
        P_XYZ.map (fun xyz ↦ (xyz.2.1, xyz.2.2)) = (P.map Prod.snd).prod pZ ∧
        ∀ x y z, P_XYZ (x, y, z) = if x = g y z then P.map Prod.snd y * pZ z else 0 := by
  classical
  constructor
  · intro hrep
    refine ⟨((P.map Prod.snd).prod pZ).map (fun yz ↦ (g yz.1 yz.2, yz.1, yz.2)), ?_, ?_, ?_⟩
    · rw [PMF.map_comp]
      exact hrep
    · rw [PMF.map_comp]
      exact PMF.map_id _
    · intro x y z
      rw [PMF.map_apply]
      refine (tsum_eq_single (y, z) fun yz hyz ↦ ?_).trans ?_
      · have hne : (x, y, z) ≠ (g yz.1 yz.2, yz.1, yz.2) := fun h ↦
          hyz (Prod.ext (congrArg (fun t ↦ t.2.1) h).symm (congrArg (fun t ↦ t.2.2) h).symm)
        simp [hne]
      · rw [PMF.prod_apply]
        by_cases hx : x = g y z <;> simp [hx]
  · rintro ⟨P_XYZ, hXY, hYZ, hdet⟩
    have hYZ' : P_XYZ.map Prod.snd = (P.map Prod.snd).prod pZ := hYZ
    rw [isFunctionalRep_iff, ← hYZ', PMF.map_comp, ← hXY]
    ext ⟨x, y⟩
    rw [PMF.map_apply, PMF.map_apply]
    refine tsum_congr fun ⟨x', y', z⟩ ↦ ?_
    by_cases hx' : x' = g y' z
    · simp [hx']
    · have h0 : P_XYZ (x', y', z) = 0 := by simp [hdet x' y' z, hx']
      simp [h0]

/-- Minimum base-2 Rényi entropy of a functional representation of `P : PMF (X × Y)` of order
`α`. -/
def minEntropyFunctionalRep {X : Type u} {Y : Type v} (α : ℝ) (P : PMF (X × Y)) : ℝ≥0∞ :=
  sInf { e : ℝ≥0∞ | ∃ (Z : Type (max u v)) (pZ : PMF Z) (g : Y → Z → X),
    IsFunctionalRep P pZ g ∧ e = pmfRenyiEntropyBits (ENNReal.ofReal α) pZ }

/-- Definitional unfolding of `minEntropyFunctionalRep`. -/
lemma minEntropyFunctionalRep_def {X : Type u} {Y : Type v} (α : ℝ) (P : PMF (X × Y)) :
    minEntropyFunctionalRep α P =
      sInf { e : ℝ≥0∞ | ∃ (Z : Type (max u v)) (pZ : PMF Z) (g : Y → Z → X),
        IsFunctionalRep P pZ g ∧ e = pmfRenyiEntropyBits (ENNReal.ofReal α) pZ } := rfl

/-- Any functional representation `(pZ', g')` of `P` on an arbitrary type `Z' : Type w`
upper-bounds `minEntropyFunctionalRep α P` by the base-2 Rényi entropy of `pZ'`. -/
theorem minEntropyFunctionalRep_le_of_isFunctionalRep {X : Type u} {Y : Type v} {Z' : Type w}
    (α : ℝ) {P : PMF (X × Y)} {pZ' : PMF Z'} {g' : Y → Z' → X}
    (h : IsFunctionalRep P pZ' g') :
    minEntropyFunctionalRep α P ≤ pmfRenyiEntropyBits (ENNReal.ofReal α) pZ' := by
  let pZ : PMF (Y → X) := pZ'.map (fun z y ↦ g' y z)
  let g : Y → (Y → X) → X := fun y f ↦ f y
  have hrep : IsFunctionalRep P pZ g := by
    rw [isFunctionalRep_iff_pointwise]
    intro x y
    have hcomp : pZ.map (g y) = pZ'.map (g' y) := by
      dsimp only [pZ, g]
      rw [PMF.map_comp]
      rfl
    rw [hcomp]
    exact (isFunctionalRep_iff_pointwise P pZ' g').mp h x y
  have hle_sInf : minEntropyFunctionalRep α P ≤ pmfRenyiEntropyBits (ENNReal.ofReal α) pZ :=
    sInf_le ⟨Y → X, pZ, g, hrep, rfl⟩
  exact hle_sInf.trans (pmfRenyiEntropyBits_map_le (ENNReal.ofReal α) pZ' (fun z y ↦ g' y z))

/-- Lower-bound characterization of `minEntropyFunctionalRep`. -/
theorem le_minEntropyFunctionalRep_iff {X : Type u} {Y : Type v} (α : ℝ) (P : PMF (X × Y))
    (b : ℝ≥0∞) :
    b ≤ minEntropyFunctionalRep α P ↔
      ∀ (Z : Type (max u v)) (pZ : PMF Z) (g : Y → Z → X),
        IsFunctionalRep P pZ g → b ≤ pmfRenyiEntropyBits (ENNReal.ofReal α) pZ := by
  rw [minEntropyFunctionalRep_def, le_sInf_iff]
  exact ⟨fun h Z pZ g hrep ↦ h _ ⟨Z, pZ, g, hrep, rfl⟩,
    fun h e ⟨Z, pZ, g, hrep, he⟩ ↦ he ▸ h Z pZ g hrep⟩

/-- Discrete conditional Shannon entropy $H(X \mid W) = \sum_{w : P_W(w) \ne 0} P_W(w)
H(P_{X \mid W = w})$ (in nats) of a joint probability mass function on $X \times W$. -/
def pmfCondShannonEntropy {X W : Type*} (ρ : PMF (X × W)) : ℝ≥0∞ :=
  ∑' w : {w : W // ρ.map Prod.snd w ≠ 0}, ρ.map Prod.snd w.1 * pmfShannonEntropy (condPMF ρ w.1 w.2)

/-- Definitional unfolding of `pmfCondShannonEntropy`. -/
lemma pmfCondShannonEntropy_def {X W : Type*} (ρ : PMF (X × W)) :
    pmfCondShannonEntropy ρ =
      ∑' w : {w : W // ρ.map Prod.snd w ≠ 0},
        ρ.map Prod.snd w.1 * pmfShannonEntropy (condPMF ρ w.1 w.2) := rfl

private lemma eq_pure_of_apply_eq_one {X : Type*} {q : PMF X} {x : X} (hx : q x = 1) :
    q = PMF.pure x := by
  classical
  ext z
  by_cases hzx : z = x
  · subst hzx
    simpa [PMF.pure_apply] using hx
  · simp only [PMF.pure_apply, hzx, ↓reduceIte]
    have hsum : q x + q z ≤ 1 := by
      have hle : ∑ a ∈ ({x, z} : Finset X), q a ≤ ∑' a : X, q a := sum_le_tsum ({x, z} : Finset X)
      rw [Finset.sum_pair (Ne.symm hzx), q.tsum_coe] at hle
      exact hle
    rw [hx] at hsum
    exact le_antisymm ((ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp
      (hsum.trans_eq (add_zero 1).symm)) zero_le

/-- Discrete conditional Shannon entropy vanishes if and only if every positive-mass conditioning
fiber concentrates on a single atom. -/
theorem pmfCondShannonEntropy_eq_zero_iff {X W : Type*} (ρ : PMF (X × W)) :
    pmfCondShannonEntropy ρ = 0 ↔
      ∀ w : W, ρ.map Prod.snd w ≠ 0 → ∃ x : X, ρ (x, w) = ρ.map Prod.snd w := by
  rw [pmfCondShannonEntropy_def, tsum_eq_zero_iff]
  constructor
  · intro h w hw
    have hw0 := h ⟨w, hw⟩
    rw [mul_eq_zero, or_iff_right hw, ← pmfRenyiEntropy_one, pmfRenyiEntropy_eq_zero_iff] at hw0
    obtain ⟨x, hx⟩ := hw0
    refine ⟨x, ?_⟩
    have h1 : condPMF ρ w hw x = 1 := by simp [hx]
    simpa [h1] using (mul_condPMF_apply ρ w hw x).symm
  · rintro h ⟨w, hw⟩
    obtain ⟨x, hx⟩ := h w hw
    have hpure : condPMF ρ w hw = PMF.pure x := by
      refine eq_pure_of_apply_eq_one ?_
      rw [condPMF_apply, hx, ENNReal.mul_inv_cancel hw ((ρ.map Prod.snd).apply_ne_top w)]
    rw [hpure, pmfShannonEntropy_pure, mul_zero]

/-- On finite alphabets with measurable singletons, vanishing of `InformationTheory.condEntropyReal`
coincides with vanishing of `pmfCondShannonEntropy`. -/
theorem condEntropyReal_toMeasure_eq_zero_iff {X W : Type*} [Fintype X] [Fintype W]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace W] [MeasurableSingletonClass W] (ρ : PMF (X × W)) :
    condEntropyReal ρ.toMeasure = 0 ↔ pmfCondShannonEntropy ρ = 0 := by
  have hsnd : ∀ w : W, ρ.toMeasure.snd {w} = ρ.map Prod.snd w := fun w ↦ by
    rw [Measure.snd, PMF.toMeasure_map Prod.snd ρ measurable_snd,
      (ρ.map Prod.snd).toMeasure_apply_singleton w (measurableSet_singleton w)]
  rw [condEntropyReal_eq_zero_iff, pmfCondShannonEntropy_eq_zero_iff]
  refine forall_congr' fun w ↦ ?_
  rw [hsnd w]
  refine imp_congr_right fun _ ↦ exists_congr fun x ↦ ?_
  rw [ρ.toMeasure_apply_singleton (x, w) (measurableSet_singleton (x, w))]

private lemma toMeasure_prod_eq {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    (p : PMF Y) (q : PMF Z) :
    (p.prod q).toMeasure = p.toMeasure.prod q.toMeasure := by
  symm
  refine Measure.prod_eq fun s t hs ht ↦ ?_
  rw [PMF.toMeasure_apply _ (hs.prod ht), PMF.toMeasure_apply _ hs, PMF.toMeasure_apply _ ht,
    _root_.tsum_prod', ← ENNReal.tsum_mul_right]
  refine tsum_congr fun y ↦ ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun z ↦ ?_
  by_cases hy : y ∈ s <;> by_cases hz : z ∈ t <;> simp [hy, hz, PMF.prod_apply]

/-- Mutual information `InformationTheory.mutualInfo r.toMeasure` of a discrete joint distribution
`r : PMF (Y × Z)` vanishes if and only if `r` equals the independent product of its marginals. -/
theorem mutualInfo_toMeasure_eq_zero_iff {Y Z : Type*}
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] (r : PMF (Y × Z)) :
    mutualInfo r.toMeasure = 0 ↔ r = (r.map Prod.fst).prod (r.map Prod.snd) := by
  have hfst : r.toMeasure.fst = (r.map Prod.fst).toMeasure :=
    PMF.toMeasure_map Prod.fst r measurable_fst
  have hsnd : r.toMeasure.snd = (r.map Prod.snd).toMeasure :=
    PMF.toMeasure_map Prod.snd r measurable_snd
  rw [mutualInfo_eq_zero_iff, hfst, hsnd, ← toMeasure_prod_eq, PMF.toMeasure_inj]

/-- Vanishing conditional Shannon entropy $H(X \mid Y, Z) = 0$ and vanishing mutual information
$I(Y; Z) = 0$ characterize functional representations on arbitrary alphabets with measurable
singletons. -/
theorem pmfCondShannonEntropy_and_mutualInfo_eq_zero_iff_isFunctionalRep {X Y Z : Type*}
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (P : PMF (X × Y)) (P_XYZ : PMF (X × Y × Z))
    (hXY : P_XYZ.map (fun xyz ↦ (xyz.1, xyz.2.1)) = P) :
    pmfCondShannonEntropy P_XYZ = 0 ∧ mutualInfo (P_XYZ.map Prod.snd).toMeasure = 0 ↔
      ∃ g : Y → Z → X,
        IsFunctionalRep P (P_XYZ.map (fun xyz ↦ xyz.2.2)) g ∧
        P_XYZ = ((P.map Prod.snd).prod (P_XYZ.map (fun xyz ↦ xyz.2.2))).map
          (fun yz ↦ (g yz.1 yz.2, yz.1, yz.2)) := by
  classical
  let pZ : PMF Z := P_XYZ.map (fun xyz ↦ xyz.2.2)
  have hfst_yz : (P_XYZ.map Prod.snd).map Prod.fst = P.map Prod.snd := by
    rw [← hXY, PMF.map_comp, PMF.map_comp]
    rfl
  have hsnd_yz : (P_XYZ.map Prod.snd).map Prod.snd = pZ := by
    dsimp only [pZ]
    rw [PMF.map_comp]
    rfl
  constructor
  · rintro ⟨hCond, hMI⟩
    rw [pmfCondShannonEntropy_eq_zero_iff] at hCond
    rw [mutualInfo_toMeasure_eq_zero_iff, hfst_yz, hsnd_yz] at hMI
    obtain ⟨⟨x₀, _⟩, _⟩ := P.support_nonempty
    let g : Y → Z → X := fun y z ↦
      if hyz : P_XYZ.map Prod.snd (y, z) ≠ 0 then Classical.choose (hCond (y, z) hyz) else x₀
    have hP_eq : P_XYZ =
        ((P.map Prod.snd).prod pZ).map (fun yz ↦ (g yz.1 yz.2, yz.1, yz.2)) := by
      rw [← hMI]
      ext ⟨x, y, z⟩
      have hmap_apply : (P_XYZ.map Prod.snd).map (fun yz ↦ (g yz.1 yz.2, yz.1, yz.2)) (x, y, z) =
          if x = g y z then P_XYZ.map Prod.snd (y, z) else 0 := by
        rw [PMF.map_apply]
        refine (tsum_eq_single (y, z) fun yz hyz ↦ ?_).trans ?_
        · have hne : (x, y, z) ≠ (g yz.1 yz.2, yz.1, yz.2) := fun h ↦
            hyz (Prod.ext (congrArg (fun t ↦ t.2.1) h).symm (congrArg (fun t ↦ t.2.2) h).symm)
          simp [hne]
        · by_cases hx : x = g y z <;> simp [hx]
      rw [hmap_apply]
      by_cases hyz : P_XYZ.map Prod.snd (y, z) = 0
      · rw [apply_eq_zero_of_map_snd_eq_zero P_XYZ hyz x]
        simp [hyz]
      · have hg_spec : P_XYZ (g y z, y, z) = P_XYZ.map Prod.snd (y, z) := by
          dsimp only [g]
          simp only [ne_eq, hyz, not_false_eq_true, ↓reduceDIte]
          exact Classical.choose_spec (hCond (y, z) hyz)
        by_cases hx : x = g y z
        · subst hx
          simp [hg_spec]
        · simp only [hx, ↓reduceIte]
          have hpair : P_XYZ (g y z, y, z) + P_XYZ (x, y, z) ≤ P_XYZ.map Prod.snd (y, z) := by
            rw [PMF.map_snd_apply]
            have hle : ∑ a ∈ ({g y z, x} : Finset X), P_XYZ (a, y, z) ≤
                ∑' a : X, P_XYZ (a, y, z) := sum_le_tsum ({g y z, x} : Finset X)
            rwa [Finset.sum_pair (Ne.symm hx)] at hle
          rw [hg_spec] at hpair
          exact le_antisymm ((ENNReal.add_le_add_iff_left
            ((P_XYZ.map Prod.snd).apply_ne_top (y, z))).mp
              (hpair.trans_eq (add_zero _).symm)) zero_le
    refine ⟨g, ?_, hP_eq⟩
    have hproj := congrArg (PMF.map (fun xyz ↦ (xyz.1, xyz.2.1))) hP_eq.symm
    rw [PMF.map_comp, hXY] at hproj
    exact hproj
  · rintro ⟨g, _, hP_eq⟩
    have hYZ : P_XYZ.map Prod.snd = (P.map Prod.snd).prod pZ := by
      rw [hP_eq, PMF.map_comp]
      exact PMF.map_id _
    refine ⟨?_, ?_⟩
    · rw [pmfCondShannonEntropy_eq_zero_iff]
      rintro ⟨y, z⟩ hyz
      refine ⟨g y z, ?_⟩
      rw [hYZ]
      conv_lhs => rw [hP_eq]
      rw [PMF.map_apply]
      refine (tsum_eq_single (y, z) fun yz' hyz' ↦ ?_).trans ?_
      · have hne : (g y z, y, z) ≠ (g yz'.1 yz'.2, yz'.1, yz'.2) := fun h ↦
          hyz' (Prod.ext (congrArg (fun t ↦ t.2.1) h).symm (congrArg (fun t ↦ t.2.2) h).symm)
        simp [hne]
      · dsimp only [pZ]
        simp [PMF.prod_apply]
    · rw [hYZ, toMeasure_prod_eq]
      exact mutualInfo_prod _ _

/-- Finite-alphabet bridge between `InformationTheory.condEntropyReal` ($H(X \mid Y, Z) = 0$),
`InformationTheory.mutualInfo` ($I(Y; Z) = 0$), and `IsFunctionalRep`. -/
theorem condEntropyReal_and_mutualInfo_eq_zero_iff_isFunctionalRep {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (P : PMF (X × Y)) (P_XYZ : PMF (X × Y × Z))
    (hXY : P_XYZ.map (fun xyz ↦ (xyz.1, xyz.2.1)) = P) :
    condEntropyReal P_XYZ.toMeasure = 0 ∧ mutualInfo (P_XYZ.map Prod.snd).toMeasure = 0 ↔
      ∃ g : Y → Z → X,
        IsFunctionalRep P (P_XYZ.map (fun xyz ↦ xyz.2.2)) g ∧
        P_XYZ = ((P.map Prod.snd).prod (P_XYZ.map (fun xyz ↦ xyz.2.2))).map
          (fun yz ↦ (g yz.1 yz.2, yz.1, yz.2)) := by
  rw [condEntropyReal_toMeasure_eq_zero_iff,
    pmfCondShannonEntropy_and_mutualInfo_eq_zero_iff_isFunctionalRep P P_XYZ hXY]

/-- Infimum equivalence characterizing `minEntropyFunctionalRep α P` over joint distributions
`P_XYZ : PMF (X × Y × Z)` satisfying $H(X \mid Y, Z) = 0$ and $I(Y; Z) = 0$. -/
theorem minEntropyFunctionalRep_eq_sInf_jointPMF {X : Type u} {Y : Type v}
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (α : ℝ) (P : PMF (X × Y)) :
    minEntropyFunctionalRep α P =
      sInf { e : ℝ≥0∞ | ∃ (Z : Type (max u v)) (hM : MeasurableSpace Z)
        (_ : @MeasurableSingletonClass Z hM) (P_XYZ : PMF (X × Y × Z)),
        let _ := hM
        P_XYZ.map (fun xyz ↦ (xyz.1, xyz.2.1)) = P ∧
        pmfCondShannonEntropy P_XYZ = 0 ∧
        mutualInfo (P_XYZ.map Prod.snd).toMeasure = 0 ∧
        e = pmfRenyiEntropyBits (ENNReal.ofReal α) (P_XYZ.map (fun xyz ↦ xyz.2.2)) } := by
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_
    rintro e ⟨Z, hM, hS, P_XYZ, hXY, hCond, hMI, rfl⟩
    let _ := hM
    let _ := hS
    obtain ⟨g, hrep, _⟩ :=
      (pmfCondShannonEntropy_and_mutualInfo_eq_zero_iff_isFunctionalRep P P_XYZ hXY).mp
        ⟨hCond, hMI⟩
    exact minEntropyFunctionalRep_le_of_isFunctionalRep α hrep
  · rw [le_minEntropyFunctionalRep_iff]
    intro Z pZ g hrep
    let hM : MeasurableSpace Z := ⊤
    let hS : @MeasurableSingletonClass Z hM := ⟨fun _ ↦ trivial⟩
    let _ := hM
    let _ := hS
    let P_XYZ : PMF (X × Y × Z) :=
      ((P.map Prod.snd).prod pZ).map (fun yz ↦ (g yz.1 yz.2, yz.1, yz.2))
    have hXY : P_XYZ.map (fun xyz ↦ (xyz.1, xyz.2.1)) = P := by
      dsimp only [P_XYZ]
      rw [PMF.map_comp]
      exact hrep
    have hpZ_eq : P_XYZ.map (fun xyz ↦ xyz.2.2) = pZ := by
      dsimp only [P_XYZ]
      rw [PMF.map_comp, show ((fun xyz : X × Y × Z ↦ xyz.2.2) ∘
          fun yz : Y × Z ↦ (g yz.1 yz.2, yz.1, yz.2)) = Prod.snd from rfl]
      ext z
      rw [PMF.map_snd_apply]
      simp_rw [PMF.prod_apply]
      rw [ENNReal.tsum_mul_right, (P.map Prod.snd).tsum_coe, one_mul]
    have hCondMI :
        pmfCondShannonEntropy P_XYZ = 0 ∧ mutualInfo (P_XYZ.map Prod.snd).toMeasure = 0 := by
      rw [pmfCondShannonEntropy_and_mutualInfo_eq_zero_iff_isFunctionalRep P P_XYZ hXY]
      exact ⟨g, hpZ_eq ▸ hrep, hpZ_eq.symm ▸ rfl⟩
    exact sInf_le ⟨Z, hM, hS, P_XYZ, hXY, hCondMI.1, hCondMI.2, hpZ_eq.symm ▸ rfl⟩

/-- Finite-alphabet infimum equivalence characterizing `minEntropyFunctionalRep α P` via
`InformationTheory.condEntropyReal` ($H(X \mid Y, Z) = 0$) and `InformationTheory.mutualInfo`
($I(Y; Z) = 0$). -/
theorem minEntropyFunctionalRep_eq_sInf_condEntropyReal_mutualInfo {X : Type u} {Y : Type v}
    [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (α : ℝ) (P : PMF (X × Y)) :
    minEntropyFunctionalRep α P =
      sInf { e : ℝ≥0∞ | ∃ (Z : Type (max u v)) (hF : Fintype Z) (hM : MeasurableSpace Z)
        (hS : @MeasurableSingletonClass Z hM) (P_XYZ : PMF (X × Y × Z)),
        let _ := hF; let _ := hM; let _ := hS
        P_XYZ.map (fun xyz ↦ (xyz.1, xyz.2.1)) = P ∧
        condEntropyReal P_XYZ.toMeasure = 0 ∧
        mutualInfo (P_XYZ.map Prod.snd).toMeasure = 0 ∧
        e = pmfRenyiEntropyBits (ENNReal.ofReal α) (P_XYZ.map (fun xyz ↦ xyz.2.2)) } := by
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_
    rintro e ⟨Z, hF, hM, hS, P_XYZ, hXY, hCond, hMI, rfl⟩
    let _ := hF; let _ := hM; let _ := hS
    obtain ⟨g, hrep, _⟩ :=
      (condEntropyReal_and_mutualInfo_eq_zero_iff_isFunctionalRep P P_XYZ hXY).mp ⟨hCond, hMI⟩
    exact minEntropyFunctionalRep_le_of_isFunctionalRep α hrep
  · rw [le_minEntropyFunctionalRep_iff]
    intro Z' pZ' g' hrep'
    let Z : Type (max u v) := Y → X
    let hF : Fintype Z := Fintype.ofFinite Z
    let hM : MeasurableSpace Z := ⊤
    let hS : @MeasurableSingletonClass Z hM := ⟨fun _ ↦ trivial⟩
    let _ := hF; let _ := hM; let _ := hS
    let pZ : PMF Z := pZ'.map (fun z y ↦ g' y z)
    let g : Y → Z → X := fun y f ↦ f y
    have hrep : IsFunctionalRep P pZ g := by
      rw [isFunctionalRep_iff_pointwise]
      intro x y
      have hcomp : pZ.map (g y) = pZ'.map (g' y) := by
        dsimp only [pZ, g]
        rw [PMF.map_comp]
        rfl
      rw [hcomp]
      exact (isFunctionalRep_iff_pointwise P pZ' g').mp hrep' x y
    let P_XYZ : PMF (X × Y × Z) :=
      ((P.map Prod.snd).prod pZ).map (fun yz ↦ (g yz.1 yz.2, yz.1, yz.2))
    have hXY : P_XYZ.map (fun xyz ↦ (xyz.1, xyz.2.1)) = P := by
      dsimp only [P_XYZ]
      rw [PMF.map_comp]
      exact hrep
    have hpZ_eq : P_XYZ.map (fun xyz ↦ xyz.2.2) = pZ := by
      dsimp only [P_XYZ]
      rw [PMF.map_comp, show ((fun xyz : X × Y × Z ↦ xyz.2.2) ∘
          fun yz : Y × Z ↦ (g yz.1 yz.2, yz.1, yz.2)) = Prod.snd from rfl]
      ext z
      rw [PMF.map_snd_apply]
      simp_rw [PMF.prod_apply]
      rw [ENNReal.tsum_mul_right, (P.map Prod.snd).tsum_coe, one_mul]
    have hCondMI :
        condEntropyReal P_XYZ.toMeasure = 0 ∧ mutualInfo (P_XYZ.map Prod.snd).toMeasure = 0 := by
      rw [condEntropyReal_and_mutualInfo_eq_zero_iff_isFunctionalRep P P_XYZ hXY]
      exact ⟨g, hpZ_eq ▸ hrep, hpZ_eq.symm ▸ rfl⟩
    refine le_trans (sInf_le ⟨Z, hF, hM, hS, P_XYZ, hXY, hCondMI.1, hCondMI.2, hpZ_eq.symm ▸ rfl⟩)
      (pmfRenyiEntropyBits_map_le (ENNReal.ofReal α) pZ' (fun z y ↦ g' y z))

end FunctionalRepresentation

/-! ### Discrete Couplings -/

section DiscreteCoupling

/-- A probability mass function `π : PMF (ι → X)` is a coupling of `P_marg : ι → PMF X` if its
`i`-th coordinate pushforward equals `P_marg i` for every `i : ι`. -/
def IsCoupling {X : Type*} {ι : Type*} (P_marg : ι → PMF X) (π : PMF (ι → X)) : Prop :=
  ∀ i, π.map (Function.eval i) = P_marg i

/-- Definitional unfolding of `IsCoupling`. -/
lemma isCoupling_def {X : Type*} {ι : Type*} (P_marg : ι → PMF X) (π : PMF (ι → X)) :
    IsCoupling P_marg π = ∀ i, π.map (Function.eval i) = P_marg i := rfl

/-- Characterization of `IsCoupling`. -/
@[simp, grind =]
lemma isCoupling_iff {X : Type*} {ι : Type*} (P_marg : ι → PMF X) (π : PMF (ι → X)) :
    IsCoupling P_marg π ↔ ∀ i, π.map (Function.eval i) = P_marg i := Iff.rfl

/-- Bridge between discrete couplings `IsCoupling` and measure-theoretic multi-marginal
couplings `TauCeti.Measure.IsMultiCoupling`. -/
theorem isCoupling_iff_isMultiCoupling {X : Type*} {ι : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (P_marg : ι → PMF X) (π : PMF (ι → X)) :
    IsCoupling P_marg π ↔
      TauCeti.Measure.IsMultiCoupling π.toMeasure (fun i ↦ (P_marg i).toMeasure) := by
  rw [isCoupling_iff]
  refine ⟨fun h ↦ ⟨fun i ↦ ?_⟩, fun h i ↦ ?_⟩
  · exact (PMF.toMeasure_map (Function.eval i) π (measurable_pi_apply i)).trans
      (congrArg PMF.toMeasure (h i))
  · exact (PMF.toMeasure_inj (p := π.map (Function.eval i)) (q := P_marg i)).mp
      ((PMF.toMeasure_map (Function.eval i) π (measurable_pi_apply i)).symm.trans
        (h.marginal_eq i))

/-- Minimum base-2 Rényi entropy of a discrete coupling of `P_marg : ι → PMF X` of order `α`. -/
def minEntropyCoupling {X : Type*} {ι : Type*} (α : ℝ) (P_marg : ι → PMF X) : ℝ≥0∞ :=
  sInf { e : ℝ≥0∞ | ∃ π : PMF (ι → X),
    IsCoupling P_marg π ∧ e = pmfRenyiEntropyBits (ENNReal.ofReal α) π }

/-- Definitional unfolding of `minEntropyCoupling`. -/
lemma minEntropyCoupling_def {X : Type*} {ι : Type*} (α : ℝ) (P_marg : ι → PMF X) :
    minEntropyCoupling α P_marg =
      sInf { e : ℝ≥0∞ | ∃ π : PMF (ι → X),
        IsCoupling P_marg π ∧ e = pmfRenyiEntropyBits (ENNReal.ofReal α) π } := rfl

/-- Any coupling `π` of `P_marg` upper-bounds `minEntropyCoupling α P_marg`. -/
theorem minEntropyCoupling_le_of_isCoupling {X : Type*} {ι : Type*} (α : ℝ)
    {P_marg : ι → PMF X} {π : PMF (ι → X)} (h : IsCoupling P_marg π) :
    minEntropyCoupling α P_marg ≤ pmfRenyiEntropyBits (ENNReal.ofReal α) π :=
  sInf_le ⟨π, h, rfl⟩

/-- Lower-bound characterization of `minEntropyCoupling`. -/
theorem le_minEntropyCoupling_iff {X : Type*} {ι : Type*} (α : ℝ) (P_marg : ι → PMF X)
    (b : ℝ≥0∞) :
    b ≤ minEntropyCoupling α P_marg ↔
      ∀ π : PMF (ι → X), IsCoupling P_marg π →
        b ≤ pmfRenyiEntropyBits (ENNReal.ofReal α) π := by
  rw [minEntropyCoupling_def, le_sInf_iff]
  exact ⟨fun h π hπ ↦ h _ ⟨π, hπ, rfl⟩, fun h e ⟨π, hπ, he⟩ ↦ he ▸ h π hπ⟩

/-- Invariance of `minEntropyCoupling` under reindexing by an equivalence `e : ι ≃ κ`. -/
theorem minEntropyCoupling_congr_equiv {X : Type u} {ι : Type v} {κ : Type w} (α : ℝ)
    (e : ι ≃ κ) (P_marg : κ → PMF X) :
    minEntropyCoupling α (fun i ↦ P_marg (e i)) = minEntropyCoupling α P_marg := by
  let Φ : (ι → X) ≃ (κ → X) :=
    { toFun := fun f k ↦ f (e.symm k)
      invFun := fun g i ↦ g (e i)
      left_inv := fun f ↦ funext fun i ↦ by simp
      right_inv := fun g ↦ funext fun k ↦ by simp }
  refine le_antisymm ?_ ?_
  · rw [le_minEntropyCoupling_iff]
    intro π' hπ'
    let π : PMF (ι → X) := π'.map Φ.symm
    have hπ : IsCoupling (fun i ↦ P_marg (e i)) π := by
      intro i
      dsimp only [π]
      rw [PMF.map_comp]
      exact hπ' (e i)
    exact (minEntropyCoupling_le_of_isCoupling α hπ).trans_eq
      (pmfRenyiEntropyBits_map_equiv Φ.symm (ENNReal.ofReal α) π')
  · rw [le_minEntropyCoupling_iff]
    intro π hπ
    let π' : PMF (κ → X) := π.map Φ
    have hπ' : IsCoupling P_marg π' := by
      intro k
      dsimp only [π']
      rw [PMF.map_comp]
      have heval : (Function.eval k ∘ ⇑Φ) = Function.eval (e.symm k) := rfl
      rw [heval, hπ (e.symm k)]
      exact congrArg P_marg (e.apply_symm_apply k)
    exact (minEntropyCoupling_le_of_isCoupling α hπ').trans_eq
      (pmfRenyiEntropyBits_map_equiv Φ (ENNReal.ofReal α) π)

end DiscreteCoupling

/-! ### Equivalence of Minimum Entropy Functional Representation and Coupling -/

section Equivalence

private lemma minEntropyFunctionalRep_eq_minEntropyCoupling_nnreal {X : Type u} {Y : Type v}
    (β : ℝ≥0) (P : PMF (X × Y)) :
    sInf { e : ℝ≥0∞ | ∃ (Z : Type (max u v)) (pZ : PMF Z) (g : Y → Z → X),
      IsFunctionalRep P pZ g ∧ e = pmfRenyiEntropyBits (β : ℝ≥0∞) pZ } =
    sInf { e : ℝ≥0∞ | ∃ π : PMF ({y : Y // P.map Prod.snd y ≠ 0} → X),
      IsCoupling (fun y : {y : Y // P.map Prod.snd y ≠ 0} ↦ condPMF P y.1 y.2) π ∧
        e = pmfRenyiEntropyBits (β : ℝ≥0∞) π } := by
  let Ypos := {y : Y // P.map Prod.snd y ≠ 0}
  let P_cond : Ypos → PMF X := fun y ↦ condPMF P y.1 y.2
  refine le_antisymm ?_ ?_
  · rw [le_sInf_iff]
    rintro e ⟨π, hπ, rfl⟩
    obtain ⟨⟨x₀, _⟩, _⟩ := P.support_nonempty
    let g : Y → (Ypos → X) → X := fun y z ↦
      if hy : P.map Prod.snd y ≠ 0 then z ⟨y, hy⟩ else x₀
    have hrep : IsFunctionalRep P π g := by
      rw [isFunctionalRep_iff_pointwise]
      intro x y
      by_cases hy : P.map Prod.snd y = 0
      · rw [hy, zero_mul, apply_eq_zero_of_map_snd_eq_zero P hy x]
      · have hgy : g y = Function.eval ⟨y, hy⟩ := funext fun z ↦ by
          dsimp only [g]
          split_ifs with h
          · rfl
          · exact False.elim (h hy)
        rw [hgy, hπ ⟨y, hy⟩]
        exact mul_condPMF_apply P y hy x
    exact sInf_le ⟨Ypos → X, π, g, hrep, rfl⟩
  · rw [le_sInf_iff]
    rintro e ⟨Z, pZ, g, hrep, rfl⟩
    let φ : Z → (Ypos → X) := fun z y ↦ g y.1 z
    let π : PMF (Ypos → X) := pZ.map φ
    have hπ : IsCoupling P_cond π := by
      intro y
      dsimp only [π, φ, P_cond]
      rw [PMF.map_comp]
      exact isFunctionalRep_condPMF_eq hrep y.2
    refine le_trans (sInf_le ⟨π, hπ, rfl⟩) (pmfRenyiEntropyBits_map_le (β : ℝ≥0∞) pZ φ)

/-- Equivalence between minimum entropy functional representation of `P` and minimum entropy
coupling of its conditional distributions `{P_{X \mid Y = y}}` across all orders
$\alpha \in [0, \infty)$. -/
theorem minEntropyFunctionalRep_eq_minEntropyCoupling {X : Type u} {Y : Type v}
    (α : ℝ) (hα : 0 ≤ α) (P : PMF (X × Y)) :
    minEntropyFunctionalRep α P =
      minEntropyCoupling α (fun y : {y : Y // P.map Prod.snd y ≠ 0} ↦ condPMF P y.1 y.2) := by
  lift α to ℝ≥0 using hα
  rw [minEntropyFunctionalRep_def, minEntropyCoupling_def, ENNReal.ofReal_coe_nnreal]
  exact minEntropyFunctionalRep_eq_minEntropyCoupling_nnreal α P

/-- Full-support variant of `minEntropyFunctionalRep_eq_minEntropyCoupling` when every $y \in Y$
has positive marginal mass $P_Y(y) \ne 0$. -/
theorem minEntropyFunctionalRep_eq_minEntropyCoupling_of_support {X : Type u} {Y : Type v}
    (α : ℝ) (hα : 0 ≤ α) (P : PMF (X × Y)) (hY : ∀ y : Y, P.map Prod.snd y ≠ 0) :
    minEntropyFunctionalRep α P =
      minEntropyCoupling α (fun y : Y ↦ condPMF P y (hY y)) := by
  rw [minEntropyFunctionalRep_eq_minEntropyCoupling α hα P]
  let e : {y : Y // P.map Prod.snd y ≠ 0} ≃ Y :=
    { toFun := Subtype.val
      invFun := fun y ↦ ⟨y, hY y⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact minEntropyCoupling_congr_equiv α e (fun y : Y ↦ condPMF P y (hY y))

/-- Finite-alphabet indexed variant of `minEntropyFunctionalRep_eq_minEntropyCoupling` along
`e : Fin m ≃ Y` when every $y \in Y$ has positive marginal mass $P_Y(y) \ne 0$. -/
theorem minEntropyFunctionalRep_eq_minEntropyCoupling_fin {X : Type u} {Y : Type v} {m : ℕ}
    (α : ℝ) (hα : 0 ≤ α) (P : PMF (X × Y)) (e : Fin m ≃ Y)
    (hY : ∀ y : Y, P.map Prod.snd y ≠ 0) :
    minEntropyFunctionalRep α P =
      minEntropyCoupling α (fun i : Fin m ↦ condPMF P (e i) (hY (e i))) := by
  rw [minEntropyFunctionalRep_eq_minEntropyCoupling_of_support α hα P hY,
    minEntropyCoupling_congr_equiv α e (fun y : Y ↦ condPMF P y (hY y))]

/-- First-marginal monotonicity $H_\alpha^{\mathrm{bits}}(P_X) \le H_\alpha^{\mathrm{bits}}(P_{XY})$
for every joint distribution `pXY : PMF (X × Y)` and order $\alpha \in [0, \infty]$. -/
theorem pmfRenyiEntropyBits_fst_le {X Y : Type*} (α : ℝ≥0∞) (pXY : PMF (X × Y)) :
    pmfRenyiEntropyBits α (pXY.map Prod.fst) ≤ pmfRenyiEntropyBits α pXY :=
  pmfRenyiEntropyBits_map_le α pXY Prod.fst

/-- Second-marginal monotonicity
$H_\alpha^{\mathrm{bits}}(P_Y) \le H_\alpha^{\mathrm{bits}}(P_{XY})$ for every joint distribution
`pXY : PMF (X × Y)` and order $\alpha \in [0, \infty]$. -/
theorem pmfRenyiEntropyBits_snd_le {X Y : Type*} (α : ℝ≥0∞) (pXY : PMF (X × Y)) :
    pmfRenyiEntropyBits α (pXY.map Prod.snd) ≤ pmfRenyiEntropyBits α pXY :=
  pmfRenyiEntropyBits_map_le α pXY Prod.snd

/-- Deterministic graph invariance: if $Y = f(X)$, then the joint base-$2$ Rényi entropy of
$(X, f(X))$ equals $H_\alpha^{\mathrm{bits}}(X)$ across all orders $\alpha \in [0, \infty]$. -/
theorem pmfRenyiEntropyBits_graph_eq {X Y : Type*} (α : ℝ≥0∞) (pX : PMF X) (f : X → Y) :
    pmfRenyiEntropyBits α (pX.map (fun x ↦ (x, f x))) = pmfRenyiEntropyBits α pX := by
  refine le_antisymm (pmfRenyiEntropyBits_map_le α pX (fun x ↦ (x, f x))) ?_
  have hfst : (pX.map (fun x ↦ (x, f x))).map Prod.fst = pX := by
    rw [PMF.map_comp]
    exact PMF.map_id pX
  simpa [hfst] using pmfRenyiEntropyBits_fst_le α (pX.map (fun x ↦ (x, f x)))

/-- Joint Rényi entropy invariance $H_\alpha^{\mathrm{bits}}(Z, (g_y(Z))_{y \in Y}) =
H_\alpha^{\mathrm{bits}}(Z)$ for any latent law `pZ : PMF Z` and family of deterministic maps
`g : Y → Z → X`. -/
theorem pmfRenyiEntropyBits_joint_functionalRep_eq {X Y Z : Type*} (α : ℝ≥0∞) (pZ : PMF Z)
    (g : Y → Z → X) :
    pmfRenyiEntropyBits α (pZ.map (fun z ↦ (z, fun y ↦ g y z))) = pmfRenyiEntropyBits α pZ :=
  pmfRenyiEntropyBits_graph_eq α pZ (fun z y ↦ g y z)

/-- Tuple pushforward Rényi entropy bound
$H_\alpha^{\mathrm{bits}}((g_y(Z))_{y \in Y}) \le H_\alpha^{\mathrm{bits}}(Z)$ for any latent law
`pZ : PMF Z` and family of deterministic maps `g : Y → Z → X`. -/
theorem pmfRenyiEntropyBits_functionalRep_tuple_le {X Y Z : Type*} (α : ℝ≥0∞) (pZ : PMF Z)
    (g : Y → Z → X) :
    pmfRenyiEntropyBits α (pZ.map (fun z y ↦ g y z)) ≤ pmfRenyiEntropyBits α pZ := by
  rw [← pmfRenyiEntropyBits_joint_functionalRep_eq α pZ g]
  have hsnd : (pZ.map (fun z ↦ (z, fun y ↦ g y z))).map Prod.snd = pZ.map (fun z y ↦ g y z) := by
    rw [PMF.map_comp]
    rfl
  simpa [hsnd] using pmfRenyiEntropyBits_snd_le α (pZ.map (fun z ↦ (z, fun y ↦ g y z)))

end Equivalence

/-! ### Intended-Domain Non-Vacuity Witness -/

section NonVacuityWitness

/-- Intended-domain non-vacuity witness: there exist a correlated joint distribution `P` on
`Bool × Bool` with full `Y`-marginal support and distinct conditional distributions
$P_{X \mid Y = \mathrm{true}} \ne P_{X \mid Y = \mathrm{false}}$, together with an explicit coupling
$\pi$ satisfying $0 < H_1^\star(P_{XY}) \le H_1^{\mathrm{bits}}(\pi) < \infty$. -/
theorem exists_nondegenerate_functionalRep_coupling :
    ∃ (P : PMF (Bool × Bool)) (hY : ∀ y : Bool, P.map Prod.snd y ≠ 0)
      (π : PMF (Bool → Bool)),
      condPMF P true (hY true) ≠ condPMF P false (hY false) ∧
        IsCoupling (fun y : Bool ↦ condPMF P y (hY y)) π ∧
        0 < minEntropyFunctionalRep 1 P ∧
        minEntropyFunctionalRep 1 P ≤ pmfRenyiEntropyBits 1 π ∧
        pmfRenyiEntropyBits 1 π < ∞ := by
  let w : Bool × Bool → ℝ≥0∞
    | (true, true) => ENNReal.ofReal (1 / 2)
    | (false, true) => ENNReal.ofReal 0
    | (true, false) => ENNReal.ofReal (1 / 4)
    | (false, false) => ENNReal.ofReal (1 / 4)
  have hw_sum : ∑ xy : Bool × Bool, w xy = 1 := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    dsimp only [w]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  let P : PMF (Bool × Bool) := PMF.ofFintype w hw_sum
  have hP_snd : ∀ y : Bool, P.map Prod.snd y = ENNReal.ofReal (1 / 2) := by
    intro y
    rw [PMF.map_snd_apply, tsum_fintype, Fintype.sum_bool]
    cases y <;> dsimp only [P, w] <;> simp only [PMF.ofFintype_apply]
    · rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    · rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
  have hY : ∀ y : Bool, P.map Prod.snd y ≠ 0 := by
    intro y
    rw [hP_snd y]
    exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have hcond_true : condPMF P true (hY true) = PMF.pure true := by
    ext x
    rw [condPMF_apply, hP_snd true, ← ENNReal.ofReal_inv_of_pos (by norm_num)]
    cases x <;> dsimp only [P, w] <;> simp only [PMF.ofFintype_apply, PMF.pure_apply]
    · rw [← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    · rw [← ENNReal.ofReal_mul (by norm_num)]
      norm_num
  let uBool : PMF Bool := PMF.ofFintype (Function.const Bool 2⁻¹)
    (by rw [Fintype.sum_bool]; exact ENNReal.inv_two_add_inv_two)
  have hcond_false : condPMF P false (hY false) = uBool := by
    ext x
    rw [condPMF_apply, hP_snd false, ← ENNReal.ofReal_inv_of_pos (by norm_num)]
    have h2 : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num
    cases x <;> dsimp only [P, w, uBool, Function.const] <;>
      simp only [PMF.ofFintype_apply, h2]
    · rw [← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    · rw [← ENNReal.ofReal_mul (by norm_num)]
      norm_num
  have hcond_ne : condPMF P true (hY true) ≠ condPMF P false (hY false) := by
    intro heq
    have h0 := DFunLike.congr_fun heq false
    rw [hcond_true, hcond_false] at h0
    dsimp only [uBool, Function.const] at h0
    simp only [PMF.pure_apply, Bool.false_eq_true, ↓reduceIte, PMF.ofFintype_apply] at h0
    exact ENNReal.inv_ne_zero.mpr (by norm_num) h0.symm
  let φ : Bool → (Bool → Bool) := fun b y ↦ cond b true y
  let π : PMF (Bool → Bool) := uBool.map φ
  have hπ_coup : IsCoupling (fun y : Bool ↦ condPMF P y (hY y)) π := by
    intro y
    dsimp only [π]
    rw [PMF.map_comp]
    cases y
    · have hid : (Function.eval false ∘ φ) = id := by
        funext b
        cases b <;> rfl
      rw [hid, PMF.map_id, hcond_false]
    · have hconst : (Function.eval true ∘ φ) = fun _ ↦ true := by
        funext b
        cases b <;> rfl
      rw [hconst, hcond_true]
      ext x
      rw [PMF.map_apply]
      cases x
      · simp [PMF.pure_apply]
      · simpa [PMF.pure_apply] using uBool.tsum_coe
  have h_eq : minEntropyFunctionalRep 1 P =
      minEntropyCoupling 1 (fun y : Bool ↦ condPMF P y (hY y)) :=
    minEntropyFunctionalRep_eq_minEntropyCoupling_of_support 1 zero_le_one P hY
  have h_one_le : (1 : ℝ≥0∞) ≤ minEntropyFunctionalRep 1 P := by
    rw [h_eq, le_minEntropyCoupling_iff]
    intro π' hπ'
    have h1_eq : (1 : ℝ≥0∞) = pmfRenyiEntropyBits (ENNReal.ofReal 1) uBool := by
      rw [ENNReal.ofReal_one]
      exact (pmfRenyiEntropyBits_uniform_bool 1).symm
    have hfalse : π'.map (Function.eval false) = condPMF P false (hY false) := hπ' false
    rw [h1_eq, ← hcond_false, ← hfalse]
    exact pmfRenyiEntropyBits_map_le (ENNReal.ofReal 1) π' (Function.eval false)
  have h_pos : 0 < minEntropyFunctionalRep 1 P :=
    zero_lt_one.trans_le h_one_le
  have h_le_pi : minEntropyFunctionalRep 1 P ≤ pmfRenyiEntropyBits 1 π := by
    rw [h_eq, ← ENNReal.ofReal_one]
    exact minEntropyCoupling_le_of_isCoupling 1 hπ_coup
  have h_pi_lt_top : pmfRenyiEntropyBits 1 π < ∞ := by
    have hle1 : pmfRenyiEntropyBits 1 π ≤ 1 :=
      (pmfRenyiEntropyBits_map_le 1 uBool φ).trans_eq (pmfRenyiEntropyBits_uniform_bool 1)
    exact hle1.trans_lt ENNReal.one_lt_top
  exact ⟨P, hY, π, hcond_ne, hπ_coup, h_pos, h_le_pi, h_pi_lt_top⟩

end NonVacuityWitness

end Papers.arxiv_2305_05745

end
