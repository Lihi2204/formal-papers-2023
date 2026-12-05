module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Batya Kenig, "Approximate Implication for
   Probabilistic Graphical Models", arXiv:2310.13942 (v1), https://arxiv.org/abs/2310.13942v1,
   DOI: https://doi.org/10.1613/jair.1.16467. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.IMeasure
public import PaperLib.InformationTheory.Entropy.SourceCoding

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Counterexample to Approximate Relaxation of the Intersection Axiom

Formalization of Section 4, Section 5
(`IntersectionAxiomDoesNotRelax.tex`), and Appendix A (`IntersectionAxiomMissingProofs.tex`)
of Batya Kenig, *Approximate Implication for Probabilistic Graphical Models*
(`arXiv:2310.13942v1`), under standard Lean axioms.

For any $\lambda > 0$, we construct a strictly positive joint probability distribution over
twelve binary random variables grouped into $A = (A_2, A_{6,1}, A_{7,1}, A_{5,1})$,
$B = (A_3, A_{6,2}, A_{7,2}, A_{4,1})$, and $C = (A_1, A_{5,2}, A_{7,3}, A_{4,2})$ from seven
mutually independent components $A_1, \dots, A_7$ parameterized by $x \in (0, 1/3)$ and
$y \in (0, 1/6)$, such that
$$\lambda\bigl(I(A; B \mid C) + I(A; C \mid B)\bigr) < I(A; B) \le I(A; BC).$$

## Main declarations

- Domains, variable index sets, and component/joint distributions:
  `Papers.arxiv_2310_13942.DomA`, `Papers.arxiv_2310_13942.DomB`,
  `Papers.arxiv_2310_13942.DomC`, `Papers.arxiv_2310_13942.varsA`,
  `Papers.arxiv_2310_13942.varsB`, `Papers.arxiv_2310_13942.varsC`,
  `Papers.arxiv_2310_13942.pmfBinUniform`, `Papers.arxiv_2310_13942.pairWeight`,
  `Papers.arxiv_2310_13942.pmfPair`, `Papers.arxiv_2310_13942.tripleWeight`,
  `Papers.arxiv_2310_13942.pmfTriple`, `Papers.arxiv_2310_13942.CompType`,
  `Papers.arxiv_2310_13942.compPMF`, `Papers.arxiv_2310_13942.jointComponents`,
  `Papers.arxiv_2310_13942.compEquivABC`, `Papers.arxiv_2310_13942.abcEquivFin12`,
  `Papers.arxiv_2310_13942.jointABC`, `Papers.arxiv_2310_13942.joint12`.
- Strict positivity:
  `Papers.arxiv_2310_13942.jointABC_pos_and_lt_one`,
  `Papers.arxiv_2310_13942.joint12_pos_and_lt_one`,
  `Papers.arxiv_2310_13942.joint12_pos`.
- Auxiliary entropy functions and boundary limits:
  `Papers.arxiv_2310_13942.delta1`, `Papers.arxiv_2310_13942.delta2`,
  `Papers.arxiv_2310_13942.f1`, `Papers.arxiv_2310_13942.f2`,
  `Papers.arxiv_2310_13942.tendsto_delta1`, `Papers.arxiv_2310_13942.tendsto_delta2`,
  `Papers.arxiv_2310_13942.tendsto_f1`, `Papers.arxiv_2310_13942.tendsto_f2`,
  `Papers.arxiv_2310_13942.intersection_limits`.
- Component and joint entropy identities:
  `Papers.arxiv_2310_13942.a7Coord`,
  `Papers.arxiv_2310_13942.technicalLemmaEntropy`,
  `Papers.arxiv_2310_13942.abcTuple`, `Papers.arxiv_2310_13942.abcEntropyBase2`,
  `Papers.arxiv_2310_13942.subsetEntropyBase2`,
  `Papers.arxiv_2310_13942.mainTechnicalLemmaIntersection`,
  `Papers.arxiv_2310_13942.condMutualInfo_abcEntropyBase2_eq`,
  `Papers.arxiv_2310_13942.mutualInfo_abcEntropyBase2_eq`,
  `Papers.arxiv_2310_13942.mutualInfo_joint_abcEntropyBase2_eq`,
  `Papers.arxiv_2310_13942.mutualInfo_subsetEntropyBase2_eq`.
- Non-relaxation of the intersection axiom:
  `Papers.arxiv_2310_13942.intersection_axiom_does_not_relax_base2`,
  `Papers.arxiv_2310_13942.intersection_axiom_does_not_relax_joint_base2`,
  `Papers.arxiv_2310_13942.intersection_axiom_does_not_relax`,
  `Papers.arxiv_2310_13942.intersection_axiom_does_not_relax_subsetEntropyReal`,
  `Papers.arxiv_2310_13942.intersection_axiom_does_not_relax_subsetEntropyBase2`.

## Source correspondence

In `arXiv:2310.13942v1`:
- `\label{thm:intersection}` (Section 4, `FormalStatementOfResults.tex`; Section 5,
  `IntersectionAxiomDoesNotRelax.tex`): `intersection_axiom_does_not_relax_base2`,
  `intersection_axiom_does_not_relax_joint_base2`, `intersection_axiom_does_not_relax`,
  `intersection_axiom_does_not_relax_subsetEntropyReal`,
  `intersection_axiom_does_not_relax_subsetEntropyBase2`.
- `\label{eq:A}`–`\label{eq:C}` and Tables 2–3 (`\label{tab:A7}`,
  `IntersectionAxiomDoesNotRelax.tex`): `DomA`, `DomB`, `DomC`, `varsA`, `varsB`, `varsC`,
  `pmfBinUniform`, `pairWeight`, `pmfPair`, `tripleWeight`, `pmfTriple`, `CompType`, `compPMF`,
  `jointComponents`, `compEquivABC`, `abcEquivFin12`, `jointABC`, `joint12`.
- `\label{lem:positive}` (Section 5, `IntersectionAxiomDoesNotRelax.tex`):
  `jointABC_pos_and_lt_one`, `joint12_pos_and_lt_one`, `joint12_pos`.
- `\label{eq:delta1}`–`\label{eq:f2}` and `\label{lem:limits}` (Section 5,
  `IntersectionAxiomDoesNotRelax.tex`): `delta1`, `delta2`, `f1`, `f2`, `tendsto_delta1`,
  `tendsto_delta2`, `tendsto_f1`, `tendsto_f2`, `intersection_limits`.
- `\label{lem:technicalLemmaEntropy}` (Section 5, `IntersectionAxiomDoesNotRelax.tex`;
  Appendix A, `IntersectionAxiomMissingProofs.tex`): `a7Coord`,
  `pmfEntropyBase_pmfBinUniform`, `pmfEntropyBase_pmfPair`, `pmfEntropyBase_pmfPair_fst`,
  `pmfEntropyBase_pmfPair_snd`, `pmfEntropyBase_pmfTriple_coord`,
  `pmfEntropyBase_pmfTriple_pair`, `pmfEntropyBase_pmfTriple`, `technicalLemmaEntropy`.
- `\label{lem:mainTechnicalLemmaIntersection}`, and `\label{eq:IAB}`
  (Section 5, `IntersectionAxiomDoesNotRelax.tex`; Appendix A,
  `IntersectionAxiomMissingProofs.tex`): `abcTuple`, `abcEntropyBase2`, `subsetEntropyBase2`,
  `mainTechnicalLemmaIntersection`, `condMutualInfo_abcEntropyBase2_eq`,
  `mutualInfo_abcEntropyBase2_eq`, `mutualInfo_joint_abcEntropyBase2_eq`,
  `mutualInfo_subsetEntropyBase2_eq`.

## Formalization Notes

None. (Note: in `IntersectionAxiomDoesNotRelax.tex`, the displayed statement of
`\label{lem:limits}` contains a minor typographical slip writing `\lim_{y \to 0} f_2(x) = 1`
in place of `\lim_{y \to 0} f_2(y) = 1`; the proof immediately following states and proves
`\lim_{y \to 0} f_2(y) = 1`.)
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal Topology
open Filter MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2310_13942

/-! ### Domains, component distributions, and joint product laws -/

section Distributions

/-- Domain $\mathcal{D}(A) = \{0,1\}^4$ for $A = (A_2, A_{6,1}, A_{7,1}, A_{5,1})$. -/
abbrev DomA : Type := Bool × Bool × Bool × Bool

/-- Domain $\mathcal{D}(B) = \{0,1\}^4$ for $B = (A_3, A_{6,2}, A_{7,2}, A_{4,1})$. -/
abbrev DomB : Type := Bool × Bool × Bool × Bool

/-- Domain $\mathcal{D}(C) = \{0,1\}^4$ for $C = (A_1, A_{5,2}, A_{7,3}, A_{4,2})$. -/
abbrev DomC : Type := Bool × Bool × Bool × Bool

/-- Coordinate indices of $A = (A_2, A_{6,1}, A_{7,1}, A_{5,1})$ in the twelve-variable space. -/
def varsA : Finset (Fin 12) := {0, 1, 2, 3}

/-- Definitional unfolding of `varsA`. -/
lemma varsA_def : varsA = ({0, 1, 2, 3} : Finset (Fin 12)) := rfl

/-- Coordinate indices of $B = (A_3, A_{6,2}, A_{7,2}, A_{4,1})$ in the twelve-variable space. -/
def varsB : Finset (Fin 12) := {4, 5, 6, 7}

/-- Definitional unfolding of `varsB`. -/
lemma varsB_def : varsB = ({4, 5, 6, 7} : Finset (Fin 12)) := rfl

/-- Coordinate indices of $C = (A_1, A_{5,2}, A_{7,3}, A_{4,2})$ in the twelve-variable space. -/
def varsC : Finset (Fin 12) := {8, 9, 10, 11}

/-- Definitional unfolding of `varsC`. -/
lemma varsC_def : varsC = ({8, 9, 10, 11} : Finset (Fin 12)) := rfl

/-- Fair coin distribution on `Bool` with mass $1/2$ on each outcome, modeling $A_1, A_2, A_3$. -/
def pmfBinUniform : PMF Bool := PMF.uniformFintype Bool

/-- Definitional unfolding of `pmfBinUniform`. -/
lemma pmfBinUniform_def : pmfBinUniform = PMF.uniformFintype Bool := rfl

/-- Pointwise evaluation of `pmfBinUniform`. -/
lemma pmfBinUniform_apply (b : Bool) : pmfBinUniform b = (2 : ℝ≥0∞)⁻¹ := by
  simp [pmfBinUniform_def]

/-- Real-valued probability mass of `pmfBinUniform` at `b : Bool`. -/
@[simp]
lemma pmfBinUniform_toReal (b : Bool) : (pmfBinUniform b).toReal = 1 / 2 := by
  simp [pmfBinUniform_apply]

/-- Probability mass table for each binary pair $A_i = (A_{i,1}, A_{i,2})$ ($i \in \{4, 5, 6\}$):
$(0, 0) \mapsto 1 - 3x$ and $(0, 1), (1, 0), (1, 1) \mapsto x$. -/
def pairWeight (x : ℝ) (p : Bool × Bool) : ℝ :=
  if p = (false, false) then 1 - 3 * x else x

/-- Definitional unfolding of `pairWeight`. -/
lemma pairWeight_def (x : ℝ) (p : Bool × Bool) :
    pairWeight x p = if p = (false, false) then 1 - 3 * x else x := rfl

private lemma pairWeight_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1 / 3) (p : Bool × Bool) :
    0 < pairWeight x p := by rw [pairWeight_def]; split_ifs <;> linarith

private lemma pairWeight_nonneg {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1 / 3) (p : Bool × Bool) :
    0 ≤ pairWeight x p := (pairWeight_pos hx0 hx1 p).le

private lemma pairWeight_lt_one {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1 / 3) (p : Bool × Bool) :
    pairWeight x p < 1 := by rw [pairWeight_def]; split_ifs <;> linarith

private lemma sum_pairWeight (x : ℝ) : ∑ p : Bool × Bool, pairWeight x p = 1 := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool]
  simp only [pairWeight_def]; norm_num; ring

/-- Joint probability mass function of $A_i = (A_{i,1}, A_{i,2})$ ($i \in \{4, 5, 6\}$) on
`Bool × Bool` for $x \in (0, 1/3)$. -/
def pmfPair (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1 / 3) : PMF (Bool × Bool) :=
  PMF.ofFintype (fun p ↦ ENNReal.ofReal (pairWeight x p)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ ↦ pairWeight_nonneg hx0 hx1 p),
      sum_pairWeight, ENNReal.ofReal_one])

/-- Definitional unfolding of `pmfPair`. -/
lemma pmfPair_def (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1 / 3) :
    pmfPair x hx0 hx1 = PMF.ofFintype (fun p ↦ ENNReal.ofReal (pairWeight x p)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ ↦ pairWeight_nonneg hx0 hx1 p),
        sum_pairWeight, ENNReal.ofReal_one]) := rfl

/-- Pointwise evaluation of `pmfPair x hx0 hx1` in `ℝ≥0∞`. -/
lemma pmfPair_apply (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1 / 3) (p : Bool × Bool) :
    pmfPair x hx0 hx1 p = ENNReal.ofReal (pairWeight x p) := by
  rw [pmfPair_def, PMF.ofFintype_apply]

/-- Real-valued probability mass of `pmfPair x hx0 hx1` at `p : Bool × Bool`. -/
@[simp]
lemma pmfPair_toReal (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1 / 3) (p : Bool × Bool) :
    (pmfPair x hx0 hx1 p).toReal = pairWeight x p := by
  rw [pmfPair_apply, ENNReal.toReal_ofReal (pairWeight_nonneg hx0 hx1 p)]

/-- Probability mass table for the binary triple $A_7 = (A_{7,1}, A_{7,2}, A_{7,3})$:
$(0, 0, 0), (1, 1, 1) \mapsto \tfrac{1}{2} - 3y$ and the remaining six outcomes $\mapsto y$. -/
def tripleWeight (y : ℝ) (t : Bool × Bool × Bool) : ℝ :=
  if t = (false, false, false) ∨ t = (true, true, true) then 1 / 2 - 3 * y else y

/-- Definitional unfolding of `tripleWeight`. -/
lemma tripleWeight_def (y : ℝ) (t : Bool × Bool × Bool) :
    tripleWeight y t =
      if t = (false, false, false) ∨ t = (true, true, true) then 1 / 2 - 3 * y else y := rfl

private lemma tripleWeight_pos {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1 / 6) (t : Bool × Bool × Bool) :
    0 < tripleWeight y t := by rw [tripleWeight_def]; split_ifs <;> linarith

private lemma tripleWeight_nonneg {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1 / 6)
    (t : Bool × Bool × Bool) : 0 ≤ tripleWeight y t := (tripleWeight_pos hy0 hy1 t).le

private lemma tripleWeight_lt_one {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1 / 6)
    (t : Bool × Bool × Bool) : tripleWeight y t < 1 := by
  rw [tripleWeight_def]; split_ifs <;> linarith

private lemma sum_tripleWeight (y : ℝ) : ∑ t : Bool × Bool × Bool, tripleWeight y t = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [tripleWeight_def]; norm_num; ring

/-- Joint probability mass function of $A_7 = (A_{7,1}, A_{7,2}, A_{7,3})$ on
`Bool × Bool × Bool` for $y \in (0, 1/6)$. -/
def pmfTriple (y : ℝ) (hy0 : 0 < y) (hy1 : y < 1 / 6) : PMF (Bool × Bool × Bool) :=
  PMF.ofFintype (fun t ↦ ENNReal.ofReal (tripleWeight y t)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun t _ ↦ tripleWeight_nonneg hy0 hy1 t),
      sum_tripleWeight, ENNReal.ofReal_one])

/-- Definitional unfolding of `pmfTriple`. -/
lemma pmfTriple_def (y : ℝ) (hy0 : 0 < y) (hy1 : y < 1 / 6) :
    pmfTriple y hy0 hy1 = PMF.ofFintype (fun t ↦ ENNReal.ofReal (tripleWeight y t)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun t _ ↦ tripleWeight_nonneg hy0 hy1 t),
        sum_tripleWeight, ENNReal.ofReal_one]) := rfl

/-- Pointwise evaluation of `pmfTriple y hy0 hy1` in `ℝ≥0∞`. -/
lemma pmfTriple_apply (y : ℝ) (hy0 : 0 < y) (hy1 : y < 1 / 6) (t : Bool × Bool × Bool) :
    pmfTriple y hy0 hy1 t = ENNReal.ofReal (tripleWeight y t) := by
  rw [pmfTriple_def, PMF.ofFintype_apply]

/-- Real-valued probability mass of `pmfTriple y hy0 hy1` at `t : Bool × Bool × Bool`. -/
@[simp]
lemma pmfTriple_toReal (y : ℝ) (hy0 : 0 < y) (hy1 : y < 1 / 6) (t : Bool × Bool × Bool) :
    (pmfTriple y hy0 hy1 t).toReal = tripleWeight y t := by
  rw [pmfTriple_apply, ENNReal.toReal_ofReal (tripleWeight_nonneg hy0 hy1 t)]

/-- Component sample spaces for the seven mutually independent random variables
$A_1, A_2, A_3 \in \{0,1\}$, $A_4, A_5, A_6 \in \{0,1\}^2$, and $A_7 \in \{0,1\}^3$. -/
def CompType : Fin 7 → Type
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => Bool
  | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ => Bool × Bool
  | ⟨6, _⟩ => Bool × Bool × Bool

/-- Canonical `Fintype` instance on each component sample space `CompType i`. -/
instance instFintypeCompType : ∀ i : Fin 7, Fintype (CompType i)
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => inferInstanceAs (Fintype Bool)
  | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ => inferInstanceAs (Fintype (Bool × Bool))
  | ⟨6, _⟩ => inferInstanceAs (Fintype (Bool × Bool × Bool))

/-- Family of marginal `PMF`s for the seven independent components $A_1, \dots, A_7$. -/
def compPMF (x y : ℝ) (hx0 : 0 < x) (hx1 : x < 1 / 3) (hy0 : 0 < y) (hy1 : y < 1 / 6) :
    ∀ i : Fin 7, PMF (CompType i)
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => pmfBinUniform
  | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ => pmfPair x hx0 hx1
  | ⟨6, _⟩ => pmfTriple y hy0 hy1

/-- Independent product distribution `PMF.pi` of $A_1, \dots, A_7$. -/
def jointComponents (x y : ℝ) (hx0 : 0 < x) (hx1 : x < 1 / 3) (hy0 : 0 < y) (hy1 : y < 1 / 6) :
    PMF (∀ i : Fin 7, CompType i) :=
  PMF.pi (compPMF x y hx0 hx1 hy0 hy1)

/-- Definitional unfolding of `jointComponents`. -/
lemma jointComponents_def (x y : ℝ) (hx0 : 0 < x) (hx1 : x < 1 / 3)
    (hy0 : 0 < y) (hy1 : y < 1 / 6) :
    jointComponents x y hx0 hx1 hy0 hy1 = PMF.pi (compPMF x y hx0 hx1 hy0 hy1) := rfl

/-- Pointwise evaluation of `jointComponents`. -/
lemma jointComponents_apply (x y : ℝ) (hx0 : 0 < x) (hx1 : x < 1 / 3)
    (hy0 : 0 < y) (hy1 : y < 1 / 6) (ω : ∀ i : Fin 7, CompType i) :
    jointComponents x y hx0 hx1 hy0 hy1 ω = ∏ i : Fin 7, compPMF x y hx0 hx1 hy0 hy1 i (ω i) := by
  rw [jointComponents_def, PMF.pi_apply]

/-- Equivalence regrouping the seven independent component variables $(A_1, \dots, A_7)$ into
$A = (A_2, A_{6,1}, A_{7,1}, A_{5,1})$, $B = (A_3, A_{6,2}, A_{7,2}, A_{4,1})$, and
$C = (A_1, A_{5,2}, A_{7,3}, A_{4,2})$. -/
def compEquivABC : (∀ i : Fin 7, CompType i) ≃ DomA × DomB × DomC where
  toFun ω :=
    ((ω 1, (ω 5).1, (ω 6).1, (ω 4).1),
     (ω 2, (ω 5).2, (ω 6).2.1, (ω 3).1),
     (ω 0, (ω 4).2, (ω 6).2.2, (ω 3).2))
  invFun abc i :=
    match i with
    | ⟨0, _⟩ => abc.2.2.1
    | ⟨1, _⟩ => abc.1.1
    | ⟨2, _⟩ => abc.2.1.1
    | ⟨3, _⟩ => (abc.2.1.2.2.2, abc.2.2.2.2.2)
    | ⟨4, _⟩ => (abc.1.2.2.2, abc.2.2.2.1)
    | ⟨5, _⟩ => (abc.1.2.1, abc.2.1.2.1)
    | ⟨6, _⟩ => (abc.1.2.2.1, abc.2.1.2.2.1, abc.2.2.2.2.1)
  left_inv ω := by ext i; fin_cases i <;> rfl
  right_inv := by rintro ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩; rfl

/-- Equivalence identifying $\mathcal{D}(A) \times \mathcal{D}(B) \times \mathcal{D}(C)$ with the
twelve-bit sample space `Fin 12 → Bool`. -/
def abcEquivFin12 : DomA × DomB × DomC ≃ (Fin 12 → Bool) where
  toFun abc i :=
    match i with
    | ⟨0, _⟩ => abc.1.1 | ⟨1, _⟩ => abc.1.2.1 | ⟨2, _⟩ => abc.1.2.2.1 | ⟨3, _⟩ => abc.1.2.2.2
    | ⟨4, _⟩ => abc.2.1.1 | ⟨5, _⟩ => abc.2.1.2.1 | ⟨6, _⟩ => abc.2.1.2.2.1
    | ⟨7, _⟩ => abc.2.1.2.2.2 | ⟨8, _⟩ => abc.2.2.1 | ⟨9, _⟩ => abc.2.2.2.1
    | ⟨10, _⟩ => abc.2.2.2.2.1 | ⟨11, _⟩ => abc.2.2.2.2.2
  invFun ω := ((ω 0, ω 1, ω 2, ω 3), (ω 4, ω 5, ω 6, ω 7), (ω 8, ω 9, ω 10, ω 11))
  left_inv := by rintro ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩; rfl
  right_inv ω := by ext i; fin_cases i <;> rfl

/-- Joint probability mass function $p(A, B, C)$ on
$\mathcal{D}(A) \times \mathcal{D}(B) \times \mathcal{D}(C)$. -/
def jointABC (x y : ℝ) (hx0 : 0 < x) (hx1 : x < 1 / 3) (hy0 : 0 < y) (hy1 : y < 1 / 6) :
    PMF (DomA × DomB × DomC) :=
  (jointComponents x y hx0 hx1 hy0 hy1).map compEquivABC

/-- Definitional unfolding of `jointABC`. -/
lemma jointABC_def (x y : ℝ) (hx0 : 0 < x) (hx1 : x < 1 / 3) (hy0 : 0 < y) (hy1 : y < 1 / 6) :
    jointABC x y hx0 hx1 hy0 hy1 = (jointComponents x y hx0 hx1 hy0 hy1).map compEquivABC := rfl

/-- Joint probability mass function on the twelve binary random variables `Fin 12 → Bool`. -/
def joint12 (x y : ℝ) (hx0 : 0 < x) (hx1 : x < 1 / 3) (hy0 : 0 < y) (hy1 : y < 1 / 6) :
    PMF (Fin 12 → Bool) :=
  (jointABC x y hx0 hx1 hy0 hy1).map abcEquivFin12

/-- Definitional unfolding of `joint12`. -/
lemma joint12_def (x y : ℝ) (hx0 : 0 < x) (hx1 : x < 1 / 3) (hy0 : 0 < y) (hy1 : y < 1 / 6) :
    joint12 x y hx0 hx1 hy0 hy1 = (jointABC x y hx0 hx1 hy0 hy1).map abcEquivFin12 := rfl

private lemma pmf_map_equiv_apply {α β : Type*} (e : α ≃ β) (p : PMF α) (b : β) :
    p.map e b = p (e.symm b) := by
  rw [PMF.map_apply, tsum_eq_single (e.symm b)]
  · simp
  · intro a ha
    have hne : b ≠ e a := fun h ↦ ha (e.symm_apply_eq.mpr h).symm
    simp [hne]

/-- Pointwise evaluation of `jointABC` in terms of `jointComponents`. -/
lemma jointABC_apply (x y : ℝ) (hx0 : 0 < x) (hx1 : x < 1 / 3) (hy0 : 0 < y) (hy1 : y < 1 / 6)
    (abc : DomA × DomB × DomC) :
    jointABC x y hx0 hx1 hy0 hy1 abc =
      jointComponents x y hx0 hx1 hy0 hy1 (compEquivABC.symm abc) := by
  rw [jointABC_def, pmf_map_equiv_apply]

/-- Pointwise evaluation of `joint12` in terms of `jointABC`. -/
lemma joint12_apply (x y : ℝ) (hx0 : 0 < x) (hx1 : x < 1 / 3) (hy0 : 0 < y) (hy1 : y < 1 / 6)
    (ω : Fin 12 → Bool) :
    joint12 x y hx0 hx1 hy0 hy1 ω = jointABC x y hx0 hx1 hy0 hy1 (abcEquivFin12.symm ω) := by
  rw [joint12_def, pmf_map_equiv_apply]

end Distributions

/-! ### Strict positivity of the joint distribution -/

section Positivity

private lemma mul_pos_lt_one {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    0 < a * b ∧ a * b < 1 :=
  ⟨mul_pos ha0 hb0, by nlinarith⟩

/-- Strict positivity of the joint distribution $p(A, B, C)$ on
$\mathcal{D}(A) \times \mathcal{D}(B) \times \mathcal{D}(C)$ for $x \in (0, 1/3)$ and
$y \in (0, 1/6)$: $0 < p(a, b, c) < 1$ for every outcome $(a, b, c)$. -/
theorem jointABC_pos_and_lt_one (x y : ℝ) (hx0 : 0 < x) (hx1 : x < 1 / 3)
    (hy0 : 0 < y) (hy1 : y < 1 / 6) (abc : DomA × DomB × DomC) :
    0 < (jointABC x y hx0 hx1 hy0 hy1 abc).toReal ∧
      (jointABC x y hx0 hx1 hy0 hy1 abc).toReal < 1 := by
  rw [jointABC_apply, jointComponents_apply, ENNReal.toReal_prod]
  have hprod : ∏ i : Fin 7, (compPMF x y hx0 hx1 hy0 hy1 i (compEquivABC.symm abc i)).toReal =
      (pmfBinUniform abc.2.2.1).toReal * (pmfBinUniform abc.1.1).toReal *
      (pmfBinUniform abc.2.1.1).toReal *
      (pmfPair x hx0 hx1 (abc.2.1.2.2.2, abc.2.2.2.2.2)).toReal *
      (pmfPair x hx0 hx1 (abc.1.2.2.2, abc.2.2.2.1)).toReal *
      (pmfPair x hx0 hx1 (abc.1.2.1, abc.2.1.2.1)).toReal *
      (pmfTriple y hy0 hy1 (abc.1.2.2.1, abc.2.1.2.2.1, abc.2.2.2.2.1)).toReal := by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
      Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_one]
    change (pmfBinUniform abc.2.2.1).toReal * ((pmfBinUniform abc.1.1).toReal *
      ((pmfBinUniform abc.2.1.1).toReal *
      ((pmfPair x hx0 hx1 (abc.2.1.2.2.2, abc.2.2.2.2.2)).toReal *
      ((pmfPair x hx0 hx1 (abc.1.2.2.2, abc.2.2.2.1)).toReal *
      ((pmfPair x hx0 hx1 (abc.1.2.1, abc.2.1.2.1)).toReal *
      (pmfTriple y hy0 hy1 (abc.1.2.2.1, abc.2.1.2.2.1, abc.2.2.2.2.1)).toReal))))) = _
    ring
  rw [hprod, pmfBinUniform_toReal, pmfBinUniform_toReal, pmfBinUniform_toReal,
    pmfPair_toReal, pmfPair_toReal, pmfPair_toReal, pmfTriple_toReal]
  have b1 := mul_pos_lt_one (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have b2 := mul_pos_lt_one b1.1 b1.2 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have b3 := mul_pos_lt_one b2.1 b2.2
    (pairWeight_pos hx0 hx1 (abc.2.1.2.2.2, abc.2.2.2.2.2))
    (pairWeight_lt_one hx0 hx1 (abc.2.1.2.2.2, abc.2.2.2.2.2))
  have b4 := mul_pos_lt_one b3.1 b3.2
    (pairWeight_pos hx0 hx1 (abc.1.2.2.2, abc.2.2.2.1))
    (pairWeight_lt_one hx0 hx1 (abc.1.2.2.2, abc.2.2.2.1))
  have b5 := mul_pos_lt_one b4.1 b4.2
    (pairWeight_pos hx0 hx1 (abc.1.2.1, abc.2.1.2.1))
    (pairWeight_lt_one hx0 hx1 (abc.1.2.1, abc.2.1.2.1))
  exact mul_pos_lt_one b5.1 b5.2
    (tripleWeight_pos hy0 hy1 (abc.1.2.2.1, abc.2.1.2.2.1, abc.2.2.2.2.1))
    (tripleWeight_lt_one hy0 hy1 (abc.1.2.2.1, abc.2.1.2.2.1, abc.2.2.2.2.1))

/-- Strict positivity and sub-unit bound of `joint12 x y hx0 hx1 hy0 hy1` at every binary
assignment $\omega \in \{0,1\}^{12}$. -/
theorem joint12_pos_and_lt_one (x y : ℝ) (hx0 : 0 < x) (hx1 : x < 1 / 3)
    (hy0 : 0 < y) (hy1 : y < 1 / 6) (ω : Fin 12 → Bool) :
    0 < (joint12 x y hx0 hx1 hy0 hy1 ω).toReal ∧
      (joint12 x y hx0 hx1 hy0 hy1 ω).toReal < 1 := by
  rw [joint12_apply]
  exact jointABC_pos_and_lt_one x y hx0 hx1 hy0 hy1 (abcEquivFin12.symm ω)

/-- Strict positivity of `joint12 x y hx0 hx1 hy0 hy1` at every binary assignment
$\omega \in \{0,1\}^{12}$. -/
theorem joint12_pos (x y : ℝ) (hx0 : 0 < x) (hx1 : x < 1 / 3)
    (hy0 : 0 < y) (hy1 : y < 1 / 6) (ω : Fin 12 → Bool) :
    0 < (joint12 x y hx0 hx1 hy0 hy1 ω).toReal :=
  (joint12_pos_and_lt_one x y hx0 hx1 hy0 hy1 ω).1

end Positivity

/-! ### Auxiliary entropy functions and boundary limits -/

section Limits

/-- Base-2 joint entropy $\delta_1(x) = -\bigl((1 - 3x)\log_2(1 - 3x) + 3x\log_2 x\bigr)$
of $A_4, A_5, A_6$. -/
def delta1 (x : ℝ) : ℝ :=
  -((1 - 3 * x) * (Real.log (1 - 3 * x) / Real.log 2) + 3 * x * (Real.log x / Real.log 2))

/-- Definitional unfolding of `delta1`. -/
lemma delta1_def (x : ℝ) :
    delta1 x =
      -((1 - 3 * x) * (Real.log (1 - 3 * x) / Real.log 2) +
        3 * x * (Real.log x / Real.log 2)) := rfl

/-- Base-2 marginal entropy $\delta_2(x) = -\bigl((1 - 2x)\log_2(1 - 2x) + 2x\log_2(2x)\bigr)$
of $A_{i,j}$ for $i \in \{4, 5, 6\}$ and $j \in \{1, 2\}$. -/
def delta2 (x : ℝ) : ℝ :=
  -((1 - 2 * x) * (Real.log (1 - 2 * x) / Real.log 2) +
    2 * x * (Real.log (2 * x) / Real.log 2))

/-- Definitional unfolding of `delta2`. -/
lemma delta2_def (x : ℝ) :
    delta2 x =
      -((1 - 2 * x) * (Real.log (1 - 2 * x) / Real.log 2) +
        2 * x * (Real.log (2 * x) / Real.log 2)) := rfl

/-- Base-2 joint entropy $f_1(y) = -\bigl(2(\tfrac{1}{2} - 3y)\log_2(\tfrac{1}{2} - 3y) +
6y\log_2 y\bigr)$ of $A_7$. -/
def f1 (y : ℝ) : ℝ :=
  -(2 * (1 / 2 - 3 * y) * (Real.log (1 / 2 - 3 * y) / Real.log 2) +
    6 * y * (Real.log y / Real.log 2))

/-- Definitional unfolding of `f1`. -/
lemma f1_def (y : ℝ) :
    f1 y =
      -(2 * (1 / 2 - 3 * y) * (Real.log (1 / 2 - 3 * y) / Real.log 2) +
        6 * y * (Real.log y / Real.log 2)) := rfl

/-- Base-2 pairwise marginal entropy
$f_2(y) = -\bigl(2(\tfrac{1}{2} - 2y)\log_2(\tfrac{1}{2} - 2y) + 4y\log_2(2y)\bigr)$
of $(A_{7,j}, A_{7,k})$ for $j \ne k$. -/
def f2 (y : ℝ) : ℝ :=
  -(2 * (1 / 2 - 2 * y) * (Real.log (1 / 2 - 2 * y) / Real.log 2) +
    4 * y * (Real.log (2 * y) / Real.log 2))

/-- Definitional unfolding of `f2`. -/
lemma f2_def (y : ℝ) :
    f2 y =
      -(2 * (1 / 2 - 2 * y) * (Real.log (1 / 2 - 2 * y) / Real.log 2) +
        4 * y * (Real.log (2 * y) / Real.log 2)) := rfl

private lemma continuous_mul_log_div_comp {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous fun t : ℝ ↦ g t * (Real.log (g t) / Real.log 2) := by
  have heq : (fun t : ℝ ↦ g t * (Real.log (g t) / Real.log 2)) =
      fun t : ℝ ↦ (g t * Real.log (g t)) / Real.log 2 := funext fun t ↦ by ring
  rw [heq]
  exact (Real.continuous_mul_log.comp hg).div_const _

private lemma continuous_delta1 : Continuous delta1 := by
  have h1 := continuous_mul_log_div_comp (by fun_prop : Continuous fun x : ℝ ↦ 1 - 3 * x)
  have h2 := (continuous_mul_log_div_comp continuous_id).const_mul (3 : ℝ)
  rw [show delta1 = fun x ↦ -((1 - 3 * x) * (Real.log (1 - 3 * x) / Real.log 2) +
      3 * (x * (Real.log x / Real.log 2))) from funext fun x ↦ by rw [delta1_def]; ring]
  exact (h1.add h2).neg

private lemma continuous_delta2 : Continuous delta2 := by
  have h1 := continuous_mul_log_div_comp (by fun_prop : Continuous fun x : ℝ ↦ 1 - 2 * x)
  have h2 := continuous_mul_log_div_comp (by fun_prop : Continuous fun x : ℝ ↦ 2 * x)
  exact (h1.add h2).neg

private lemma continuous_f1 : Continuous f1 := by
  have h1 := (continuous_mul_log_div_comp
    (by fun_prop : Continuous fun y : ℝ ↦ 1 / 2 - 3 * y)).const_mul (2 : ℝ)
  have h2 := (continuous_mul_log_div_comp continuous_id).const_mul (6 : ℝ)
  rw [show f1 = fun y ↦ -(2 * ((1 / 2 - 3 * y) * (Real.log (1 / 2 - 3 * y) / Real.log 2)) +
      6 * (y * (Real.log y / Real.log 2))) from funext fun y ↦ by rw [f1_def]; ring]
  exact (h1.add h2).neg

private lemma continuous_f2 : Continuous f2 := by
  have h1 := (continuous_mul_log_div_comp
    (by fun_prop : Continuous fun y : ℝ ↦ 1 / 2 - 2 * y)).const_mul (2 : ℝ)
  have h2 := (continuous_mul_log_div_comp
    (by fun_prop : Continuous fun y : ℝ ↦ 2 * y)).const_mul (2 : ℝ)
  rw [show f2 = fun y ↦ -(2 * ((1 / 2 - 2 * y) * (Real.log (1 / 2 - 2 * y) / Real.log 2)) +
      2 * ((2 * y) * (Real.log (2 * y) / Real.log 2))) from funext fun y ↦ by rw [f2_def]; ring]
  exact (h1.add h2).neg

private lemma half_log_half_eq_one :
    -(2 * (1 / 2 - 0) * (Real.log (1 / 2 - 0) / Real.log 2) + 0) = 1 := by
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [sub_zero, one_div, Real.log_inv, neg_div, div_self hlog2]
  norm_num

/-- Right-hand limit $\lim_{x \to 0^+} \delta_1(x) = 0$. -/
theorem tendsto_delta1 : Tendsto delta1 (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have h := continuous_delta1.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi 0))
  have h0 : delta1 0 = 0 := by simp [delta1_def]
  rwa [h0] at h

/-- Right-hand limit $\lim_{x \to 0^+} \delta_2(x) = 0$. -/
theorem tendsto_delta2 : Tendsto delta2 (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have h := continuous_delta2.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi 0))
  have h0 : delta2 0 = 0 := by simp [delta2_def]
  rwa [h0] at h

/-- Right-hand limit $\lim_{y \to 0^+} f_1(y) = 1$. -/
theorem tendsto_f1 : Tendsto f1 (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have h := continuous_f1.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi 0))
  have h1 : f1 0 = 1 := by simpa [f1_def] using half_log_half_eq_one
  rwa [h1] at h

/-- Right-hand limit $\lim_{y \to 0^+} f_2(y) = 1$. -/
theorem tendsto_f2 : Tendsto f2 (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have h := continuous_f2.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi 0))
  have h1 : f2 0 = 1 := by simpa [f2_def] using half_log_half_eq_one
  rwa [h1] at h

/-- Combined boundary limit identities for $\delta_1, \delta_2, f_1, f_2$ as the parameter
approaches $0$ from above. -/
theorem intersection_limits :
    Tendsto delta1 (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      Tendsto delta2 (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      Tendsto f1 (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) ∧
      Tendsto f2 (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) :=
  ⟨tendsto_delta1, tendsto_delta2, tendsto_f1, tendsto_f2⟩

end Limits

/-! ### Component and marginal entropy identities -/

section ComponentEntropies

private lemma negMulLog_div_log_two (t : ℝ) :
    Real.negMulLog t / Real.log 2 = -(t * (Real.log t / Real.log 2)) := by
  rw [Real.negMulLog_def]; ring

private lemma pmfEntropyBase_eq_div {α : Type*} [Fintype α] (D : ℕ) (p : PMF α) :
    pmfEntropyBase D p = pmfShannonEntropyReal p / Real.log D := by
  rw [pmfEntropyBase_def, pmfShannonEntropyReal_def]

private lemma pmfEntropyBase_map_of_injective {α β : Type*} [Fintype α] [Fintype β]
    (D : ℕ) (p : PMF α) {f : α → β} (hf : Function.Injective f) :
    pmfEntropyBase D (p.map f) = pmfEntropyBase D p := by
  rw [pmfEntropyBase_eq_div, pmfEntropyBase_eq_div, pmfShannonEntropyReal_map_of_injective p hf]

private lemma pmfEntropyBase_subsingleton {α : Type*} [Fintype α] [Subsingleton α]
    (D : ℕ) (p : PMF α) : pmfEntropyBase D p = 0 := by
  rcases isEmpty_or_nonempty α with hempty | ⟨⟨a₀⟩⟩
  · have hsum := p.sum_toReal_eq_one
    rw [Finset.univ_eq_empty, Finset.sum_empty] at hsum
    exact False.elim (zero_ne_one hsum)
  · have ha1 : (p a₀).toReal = 1 := by
      have hsum := p.sum_toReal_eq_one
      rw [Finset.sum_eq_single a₀] at hsum
      · exact hsum
      · intro a _ ha; exact False.elim (ha (Subsingleton.elim a a₀))
      · intro ha; exact False.elim (ha (Finset.mem_univ a₀))
    rw [pmfEntropyBase_def, Finset.sum_eq_single a₀]
    · simp [ha1]
    · intro a _ ha; exact False.elim (ha (Subsingleton.elim a a₀))
    · intro ha; exact False.elim (ha (Finset.mem_univ a₀))

private lemma pmf_map_apply_toReal {α β : Type*} [Fintype α] [DecidableEq β]
    (p : PMF α) (f : α → β) (y : β) :
    (p.map f y).toReal = ∑ x : α, if f x = y then (p x).toReal else 0 := by
  have h1 : p.map f y = ∑ x : α, if f x = y then p x else 0 := by
    rw [PMF.map_apply, tsum_fintype]
    exact Finset.sum_congr rfl fun x _ ↦ by
      by_cases h : f x = y <;> [simp [h]; simp [h, Ne.symm h]]
  rw [h1, ENNReal.toReal_sum fun x _ ↦ by split_ifs <;> [exact p.apply_ne_top x; simp]]
  exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp

/-- Base-2 Shannon entropy of each fair binary component $A_1, A_2, A_3$ equals $1$. -/
theorem pmfEntropyBase_pmfBinUniform : pmfEntropyBase 2 pmfBinUniform = 1 := by
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [pmfEntropyBase_eq_div, pmfBinUniform_def]
  have hsh : pmfShannonEntropyReal (PMF.uniformFintype Bool) = Real.log 2 := by
    simpa [Fintype.card_bool] using
      (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype Bool)).2 rfl
  rw [hsh, Nat.cast_ofNat, div_self hlog2]

/-- Base-2 joint entropy of each pair $A_i = (A_{i,1}, A_{i,2})$ ($i \in \{4, 5, 6\}$) equals
$\delta_1(x)$. -/
theorem pmfEntropyBase_pmfPair (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1 / 3) :
    pmfEntropyBase 2 (pmfPair x hx0 hx1) = delta1 x := by
  rw [pmfEntropyBase_def, Nat.cast_ofNat, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool, pmfPair_toReal, pairWeight_def]
  simp only [Prod.mk.injEq, Bool.true_eq_false, and_self, ↓reduceIte, and_true, true_and,
    add_div, negMulLog_div_log_two, delta1_def]
  ring

private lemma pmfPair_map_fst_toReal (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1 / 3) (b : Bool) :
    ((pmfPair x hx0 hx1).map Prod.fst b).toReal = if b then 2 * x else 1 - 2 * x := by
  rw [PMF.map_fst_apply_fintype,
    ENNReal.toReal_sum fun b₂ _ ↦ (pmfPair x hx0 hx1).apply_ne_top (b, b₂), Fintype.sum_bool]
  simp only [pmfPair_toReal, pairWeight_def]
  cases b <;> simp <;> ring

private lemma pmfPair_map_snd_toReal (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1 / 3) (b : Bool) :
    ((pmfPair x hx0 hx1).map Prod.snd b).toReal = if b then 2 * x else 1 - 2 * x := by
  rw [PMF.map_snd_apply_fintype,
    ENNReal.toReal_sum fun b₁ _ ↦ (pmfPair x hx0 hx1).apply_ne_top (b₁, b), Fintype.sum_bool]
  simp only [pmfPair_toReal, pairWeight_def]
  cases b <;> simp <;> ring

/-- Base-2 marginal Shannon entropy of $A_{i,1}$ ($i \in \{4, 5, 6\}$) equals $\delta_2(x)$. -/
theorem pmfEntropyBase_pmfPair_fst (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1 / 3) :
    pmfEntropyBase 2 ((pmfPair x hx0 hx1).map Prod.fst) = delta2 x := by
  rw [pmfEntropyBase_def, Nat.cast_ofNat, Fintype.sum_bool]
  simp only [pmfPair_map_fst_toReal, Bool.false_eq_true, ↓reduceIte,
    add_div, negMulLog_div_log_two, delta2_def]
  ring

/-- Base-2 marginal Shannon entropy of $A_{i,2}$ ($i \in \{4, 5, 6\}$) equals $\delta_2(x)$. -/
theorem pmfEntropyBase_pmfPair_snd (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1 / 3) :
    pmfEntropyBase 2 ((pmfPair x hx0 hx1).map Prod.snd) = delta2 x := by
  rw [pmfEntropyBase_def, Nat.cast_ofNat, Fintype.sum_bool]
  simp only [pmfPair_map_snd_toReal, Bool.false_eq_true, ↓reduceIte,
    add_div, negMulLog_div_log_two, delta2_def]
  ring

/-- Coordinate projection $A_{7,j}$ ($j \in \{0, 1, 2\}$) of the binary triple $A_7$. -/
def a7Coord : Fin 3 → (Bool × Bool × Bool) → Bool
  | ⟨0, _⟩ => fun t ↦ t.1
  | ⟨1, _⟩ => fun t ↦ t.2.1
  | ⟨2, _⟩ => fun t ↦ t.2.2

/-- Definitional unfolding of `a7Coord`. -/
lemma a7Coord_def (j : Fin 3) :
    a7Coord j = match j with
      | ⟨0, _⟩ => fun t : Bool × Bool × Bool ↦ t.1
      | ⟨1, _⟩ => fun t : Bool × Bool × Bool ↦ t.2.1
      | ⟨2, _⟩ => fun t : Bool × Bool × Bool ↦ t.2.2 := by
  fin_cases j <;> rfl

private lemma pmfTriple_map_coord_eq_uniform (y : ℝ) (hy0 : 0 < y) (hy1 : y < 1 / 6)
    (j : Fin 3) :
    (pmfTriple y hy0 hy1).map (a7Coord j) = pmfBinUniform := by
  ext b
  have hreal : ((pmfTriple y hy0 hy1).map (a7Coord j) b).toReal = (pmfBinUniform b).toReal := by
    rw [pmf_map_apply_toReal, pmfBinUniform_toReal, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [pmfTriple_toReal, tripleWeight_def]
    fin_cases j <;> cases b <;> simp [a7Coord] <;> ring
  exact (ENNReal.toReal_eq_toReal_iff'
    (((pmfTriple y hy0 hy1).map (a7Coord j)).apply_ne_top b)
    (pmfBinUniform.apply_ne_top b)).mp hreal

/-- Base-2 marginal Shannon entropy of each $A_{7,j}$ ($j \in \{0, 1, 2\}$) equals $1$. -/
theorem pmfEntropyBase_pmfTriple_coord (y : ℝ) (hy0 : 0 < y) (hy1 : y < 1 / 6) (j : Fin 3) :
    pmfEntropyBase 2 ((pmfTriple y hy0 hy1).map (a7Coord j)) = 1 := by
  rw [pmfTriple_map_coord_eq_uniform, pmfEntropyBase_pmfBinUniform]

private lemma pmfTriple_map_pair_toReal (y : ℝ) (hy0 : 0 < y) (hy1 : y < 1 / 6)
    {j k : Fin 3} (hjk : j ≠ k) (a b : Bool) :
    ((pmfTriple y hy0 hy1).map (fun t ↦ (a7Coord j t, a7Coord k t)) (a, b)).toReal =
      if a = b then 1 / 2 - 2 * y else 2 * y := by
  rw [pmf_map_apply_toReal, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [pmfTriple_toReal, tripleWeight_def]
  fin_cases j <;> fin_cases k <;>
    first | exact False.elim (hjk rfl) | (cases a <;> cases b <;> simp [a7Coord] <;> ring)

/-- Base-2 pairwise marginal Shannon entropy of $(A_{7,j}, A_{7,k})$ ($j \ne k$) equals $f_2(y)$. -/
theorem pmfEntropyBase_pmfTriple_pair (y : ℝ) (hy0 : 0 < y) (hy1 : y < 1 / 6)
    {j k : Fin 3} (hjk : j ≠ k) :
    pmfEntropyBase 2 ((pmfTriple y hy0 hy1).map (fun t ↦ (a7Coord j t, a7Coord k t))) = f2 y := by
  rw [pmfEntropyBase_def, Nat.cast_ofNat, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool, pmfTriple_map_pair_toReal y hy0 hy1 hjk]
  simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte,
    add_div, negMulLog_div_log_two, f2_def]
  ring

/-- Base-2 joint Shannon entropy of $A_7 = (A_{7,1}, A_{7,2}, A_{7,3})$ equals $f_1(y)$. -/
theorem pmfEntropyBase_pmfTriple (y : ℝ) (hy0 : 0 < y) (hy1 : y < 1 / 6) :
    pmfEntropyBase 2 (pmfTriple y hy0 hy1) = f1 y := by
  rw [pmfEntropyBase_def, Nat.cast_ofNat, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Fintype.sum_bool, pmfTriple_toReal, tripleWeight_def]
  simp only [Prod.mk.injEq, Bool.true_eq_false, Bool.false_eq_true, false_and, true_and,
    and_self, false_or, true_or, ↓reduceIte, add_div, negMulLog_div_log_two, f1_def]
  ring

/-- Summary of all six component and marginal base-2 Shannon entropy identities for
$A_1, \dots, A_7$ when $x \in (0, 1/3)$ and $y \in (0, 1/6)$. -/
theorem technicalLemmaEntropy (x y : ℝ) (hx0 : 0 < x) (hx1 : x < 1 / 3)
    (hy0 : 0 < y) (hy1 : y < 1 / 6) :
    pmfEntropyBase 2 pmfBinUniform = 1 ∧
      pmfEntropyBase 2 (pmfPair x hx0 hx1) = delta1 x ∧
      (pmfEntropyBase 2 ((pmfPair x hx0 hx1).map Prod.fst) = delta2 x ∧
        pmfEntropyBase 2 ((pmfPair x hx0 hx1).map Prod.snd) = delta2 x) ∧
      (∀ j : Fin 3, pmfEntropyBase 2 ((pmfTriple y hy0 hy1).map (a7Coord j)) = 1) ∧
      (∀ j k : Fin 3, j ≠ k →
        pmfEntropyBase 2 ((pmfTriple y hy0 hy1).map (fun t ↦ (a7Coord j t, a7Coord k t))) =
          f2 y) ∧
      pmfEntropyBase 2 (pmfTriple y hy0 hy1) = f1 y :=
  ⟨pmfEntropyBase_pmfBinUniform,
   pmfEntropyBase_pmfPair x hx0 hx1,
   ⟨pmfEntropyBase_pmfPair_fst x hx0 hx1, pmfEntropyBase_pmfPair_snd x hx0 hx1⟩,
   pmfEntropyBase_pmfTriple_coord y hy0 hy1,
   fun _ _ hjk ↦ pmfEntropyBase_pmfTriple_pair y hy0 hy1 hjk,
   pmfEntropyBase_pmfTriple y hy0 hy1⟩

end ComponentEntropies

/-! ### Joint and marginal entropies of $(A, B, C)$
-/

section JointEntropies

private lemma pmf_pi_map_pi {ι : Type*} [Fintype ι]
    {α β : ι → Type*} [∀ i, Finite (α i)]
    (p : ∀ i, PMF (α i)) (f : ∀ i, α i → β i) :
    (PMF.pi p).map (fun ω i ↦ f i (ω i)) = PMF.pi (fun i ↦ (p i).map (f i)) := by
  classical
  let _ : ∀ i, Fintype (α i) := fun i ↦ Fintype.ofFinite (α i)
  ext g
  rw [PMF.map_apply, PMF.pi_apply, tsum_fintype]
  rw [Finset.sum_congr rfl (g := fun ω ↦ ∏ i : ι, (if g i = f i (ω i) then p i (ω i) else 0))]
  · have hprod := (Finset.prod_univ_sum (fun _ : ι ↦ (Finset.univ : Finset _))
      (fun i a ↦ if g i = f i a then p i a else 0)).symm
    rw [Fintype.piFinset_univ] at hprod
    refine hprod.trans (Finset.prod_congr rfl fun i _ ↦ ?_)
    rw [PMF.map_apply, tsum_fintype]
  · intro ω _
    rw [PMF.pi_apply]
    by_cases hg : g = fun i ↦ f i (ω i)
    · subst hg; simp only [↓reduceIte]
    · have hex : ∃ i, g i ≠ f i (ω i) := by
        by_contra hall; push Not at hall; exact hg (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      simp only [hg, ↓reduceIte]
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀)
        (ite_eq_right_iff.mpr fun h ↦ False.elim (hi₀ h))).symm

private lemma sum_fin_seven (g : Fin 7 → ℝ) :
    ∑ i : Fin 7, g i = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  change g 0 + (g 1 + (g 2 + (g 3 + (g 4 + (g 5 + g 6))))) = _
  ring

private abbrev Fin7Type (β0 β1 β2 β3 β4 β5 β6 : Type) : Fin 7 → Type
  | ⟨0, _⟩ => β0 | ⟨1, _⟩ => β1 | ⟨2, _⟩ => β2 | ⟨3, _⟩ => β3
  | ⟨4, _⟩ => β4 | ⟨5, _⟩ => β5 | ⟨6, _⟩ => β6

@[instance_reducible]
private instance instFintypeFin7Type {β0 β1 β2 β3 β4 β5 β6 : Type}
    [Fintype β0] [Fintype β1] [Fintype β2] [Fintype β3] [Fintype β4] [Fintype β5] [Fintype β6] :
    ∀ i : Fin 7, Fintype (Fin7Type β0 β1 β2 β3 β4 β5 β6 i)
  | ⟨0, _⟩ => inferInstance | ⟨1, _⟩ => inferInstance | ⟨2, _⟩ => inferInstance
  | ⟨3, _⟩ => inferInstance | ⟨4, _⟩ => inferInstance | ⟨5, _⟩ => inferInstance
  | ⟨6, _⟩ => inferInstance

private def mkEquiv7 {β : Fin 7 → Type} {γ : Type*}
    (toFun : (∀ i, β i) → γ) (invFun : γ → (∀ i, β i))
    (hleft : ∀ g i, invFun (toFun g) i = g i) (hright : ∀ c, toFun (invFun c) = c) :
    (∀ i, β i) ≃ γ :=
  ⟨toFun, invFun, fun g ↦ funext (hleft g), hright⟩

private lemma pmfEntropyBase_comp_factor {γ β0 β1 β2 β3 β4 β5 β6 : Type}
    [Fintype γ] [Fintype β0] [Fintype β1] [Fintype β2] [Fintype β3]
    [Fintype β4] [Fintype β5] [Fintype β6]
    (x y : ℝ) (hx0 : 0 < x) (hx1 : x < 1 / 3) (hy0 : 0 < y) (hy1 : y < 1 / 6)
    (proj : DomA × DomB × DomC → γ)
    (f0 : Bool → β0) (f1 : Bool → β1) (f2 : Bool → β2)
    (f3 : Bool × Bool → β3) (f4 : Bool × Bool → β4) (f5 : Bool × Bool → β5)
    (f6 : Bool × Bool × Bool → β6)
    (e : (∀ i, Fin7Type β0 β1 β2 β3 β4 β5 β6 i) ≃ γ)
    (hfac : ∀ ω : ∀ i, CompType i,
      proj (compEquivABC ω) = e (fun i ↦ match i with
        | ⟨0, _⟩ => f0 (ω 0) | ⟨1, _⟩ => f1 (ω 1) | ⟨2, _⟩ => f2 (ω 2)
        | ⟨3, _⟩ => f3 (ω 3) | ⟨4, _⟩ => f4 (ω 4) | ⟨5, _⟩ => f5 (ω 5)
        | ⟨6, _⟩ => f6 (ω 6))) :
    pmfEntropyBase 2 ((jointABC x y hx0 hx1 hy0 hy1).map proj) =
      pmfEntropyBase 2 (pmfBinUniform.map f0) +
      pmfEntropyBase 2 (pmfBinUniform.map f1) +
      pmfEntropyBase 2 (pmfBinUniform.map f2) +
      pmfEntropyBase 2 ((pmfPair x hx0 hx1).map f3) +
      pmfEntropyBase 2 ((pmfPair x hx0 hx1).map f4) +
      pmfEntropyBase 2 ((pmfPair x hx0 hx1).map f5) +
      pmfEntropyBase 2 ((pmfTriple y hy0 hy1).map f6) := by
  let f : ∀ i, CompType i → Fin7Type β0 β1 β2 β3 β4 β5 β6 i := fun i ↦
    match i with
    | ⟨0, _⟩ => f0 | ⟨1, _⟩ => f1 | ⟨2, _⟩ => f2
    | ⟨3, _⟩ => f3 | ⟨4, _⟩ => f4 | ⟨5, _⟩ => f5 | ⟨6, _⟩ => f6
  have hmap : (jointABC x y hx0 hx1 hy0 hy1).map proj =
      (PMF.pi (fun i ↦ (compPMF x y hx0 hx1 hy0 hy1 i).map (f i))).map e := by
    rw [jointABC_def, PMF.map_comp, ← pmf_pi_map_pi, PMF.map_comp]
    congr 1; ext ω
    refine (hfac ω).trans (congrArg e (funext fun i ↦ ?_))
    fin_cases i <;> rfl
  rw [hmap, pmfEntropyBase_map_of_injective 2 _ e.injective, pmfEntropyBase_pi, sum_fin_seven]
  dsimp only [f]
  rfl

private lemma pmf_map_id {α : Type*} (p : PMF α) : p.map id = p := by ext a; simp

private lemma pmfEntropyBase_const_unit {α : Type*} (p : PMF α) :
    pmfEntropyBase 2 (p.map (fun _ : α ↦ ())) = 0 :=
  pmfEntropyBase_subsingleton 2 _

private lemma entropyBase2_A (x y : ℝ) (hx0 : 0 < x) (hx1 : x < 1 / 3)
    (hy0 : 0 < y) (hy1 : y < 1 / 6) :
    pmfEntropyBase 2 ((jointABC x y hx0 hx1 hy0 hy1).map Prod.fst) = 2 + 2 * delta2 x := by
  rw [pmfEntropyBase_comp_factor x y hx0 hx1 hy0 hy1 Prod.fst
    (fun _ ↦ ()) id (fun _ ↦ ()) (fun _ ↦ ()) Prod.fst Prod.fst (a7Coord 0)
    (mkEquiv7 (fun g ↦ (g 1, g 5, g 6, g 4))
      (fun a i ↦ match i with
        | ⟨0, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => () | ⟨1, _⟩ => a.1
        | ⟨4, _⟩ => a.2.2.2 | ⟨5, _⟩ => a.2.1 | ⟨6, _⟩ => a.2.2.1)
      (fun _ i ↦ by fin_cases i <;> rfl) (by rintro ⟨_, _, _, _⟩; rfl))
    (fun _ ↦ rfl)]
  simp only [pmfEntropyBase_const_unit, pmf_map_id, pmfEntropyBase_pmfBinUniform,
    pmfEntropyBase_pmfPair_fst, pmfEntropyBase_pmfTriple_coord]
  ring

private lemma entropyBase2_B (x y : ℝ) (hx0 : 0 < x) (hx1 : x < 1 / 3)
    (hy0 : 0 < y) (hy1 : y < 1 / 6) :
    pmfEntropyBase 2 ((jointABC x y hx0 hx1 hy0 hy1).map fun abc ↦ abc.2.1) =
      2 + 2 * delta2 x := by
  rw [pmfEntropyBase_comp_factor x y hx0 hx1 hy0 hy1 (fun abc ↦ abc.2.1)
    (fun _ ↦ ()) (fun _ ↦ ()) id Prod.fst (fun _ ↦ ()) Prod.snd (a7Coord 1)
    (mkEquiv7 (fun g ↦ (g 2, g 5, g 6, g 3))
      (fun b i ↦ match i with
        | ⟨0, _⟩ | ⟨1, _⟩ | ⟨4, _⟩ => () | ⟨2, _⟩ => b.1
        | ⟨3, _⟩ => b.2.2.2 | ⟨5, _⟩ => b.2.1 | ⟨6, _⟩ => b.2.2.1)
      (fun _ i ↦ by fin_cases i <;> rfl) (by rintro ⟨_, _, _, _⟩; rfl))
    (fun _ ↦ rfl)]
  simp only [pmfEntropyBase_const_unit, pmf_map_id, pmfEntropyBase_pmfBinUniform,
    pmfEntropyBase_pmfPair_fst, pmfEntropyBase_pmfPair_snd, pmfEntropyBase_pmfTriple_coord]
  ring

private lemma entropyBase2_C (x y : ℝ) (hx0 : 0 < x) (hx1 : x < 1 / 3)
    (hy0 : 0 < y) (hy1 : y < 1 / 6) :
    pmfEntropyBase 2 ((jointABC x y hx0 hx1 hy0 hy1).map fun abc ↦ abc.2.2) =
      2 + 2 * delta2 x := by
  rw [pmfEntropyBase_comp_factor x y hx0 hx1 hy0 hy1 (fun abc ↦ abc.2.2)
    id (fun _ ↦ ()) (fun _ ↦ ()) Prod.snd Prod.snd (fun _ ↦ ()) (a7Coord 2)
    (mkEquiv7 (fun g ↦ (g 0, g 4, g 6, g 3))
      (fun c i ↦ match i with
        | ⟨1, _⟩ | ⟨2, _⟩ | ⟨5, _⟩ => () | ⟨0, _⟩ => c.1
        | ⟨3, _⟩ => c.2.2.2 | ⟨4, _⟩ => c.2.1 | ⟨6, _⟩ => c.2.2.1)
      (fun _ i ↦ by fin_cases i <;> rfl) (by rintro ⟨_, _, _, _⟩; rfl))
    (fun _ ↦ rfl)]
  simp only [pmfEntropyBase_const_unit, pmf_map_id, pmfEntropyBase_pmfBinUniform,
    pmfEntropyBase_pmfPair_snd, pmfEntropyBase_pmfTriple_coord]
  ring

private lemma entropyBase2_AC (x y : ℝ) (hx0 : 0 < x) (hx1 : x < 1 / 3)
    (hy0 : 0 < y) (hy1 : y < 1 / 6) :
    pmfEntropyBase 2 ((jointABC x y hx0 hx1 hy0 hy1).map fun abc ↦ (abc.1, abc.2.2)) =
      2 + delta1 x + 2 * delta2 x + f2 y := by
  rw [pmfEntropyBase_comp_factor x y hx0 hx1 hy0 hy1 (fun abc ↦ (abc.1, abc.2.2))
    id id (fun _ ↦ ()) Prod.snd id Prod.fst (fun t ↦ (a7Coord 0 t, a7Coord 2 t))
    (mkEquiv7 (fun g ↦ ((g 1, g 5, (g 6).1, (g 4).1), (g 0, (g 4).2, (g 6).2, g 3)))
      (fun ac i ↦ match i with
        | ⟨0, _⟩ => ac.2.1 | ⟨1, _⟩ => ac.1.1 | ⟨2, _⟩ => () | ⟨3, _⟩ => ac.2.2.2.2
        | ⟨4, _⟩ => (ac.1.2.2.2, ac.2.2.1) | ⟨5, _⟩ => ac.1.2.1
        | ⟨6, _⟩ => (ac.1.2.2.1, ac.2.2.2.1))
      (fun _ i ↦ by fin_cases i <;> rfl) (by rintro ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩; rfl))
    (fun _ ↦ rfl),
    pmfEntropyBase_pmfTriple_pair y hy0 hy1 (by decide : (0 : Fin 3) ≠ 2)]
  simp only [pmfEntropyBase_const_unit, pmf_map_id, pmfEntropyBase_pmfBinUniform,
    pmfEntropyBase_pmfPair_snd, pmfEntropyBase_pmfPair, pmfEntropyBase_pmfPair_fst]
  ring

private lemma entropyBase2_AB (x y : ℝ) (hx0 : 0 < x) (hx1 : x < 1 / 3)
    (hy0 : 0 < y) (hy1 : y < 1 / 6) :
    pmfEntropyBase 2 ((jointABC x y hx0 hx1 hy0 hy1).map fun abc ↦ (abc.1, abc.2.1)) =
      2 + delta1 x + 2 * delta2 x + f2 y := by
  rw [pmfEntropyBase_comp_factor x y hx0 hx1 hy0 hy1 (fun abc ↦ (abc.1, abc.2.1))
    (fun _ ↦ ()) id id Prod.fst Prod.fst id (fun t ↦ (a7Coord 0 t, a7Coord 1 t))
    (mkEquiv7 (fun g ↦ ((g 1, (g 5).1, (g 6).1, g 4), (g 2, (g 5).2, (g 6).2, g 3)))
      (fun ab i ↦ match i with
        | ⟨0, _⟩ => () | ⟨1, _⟩ => ab.1.1 | ⟨2, _⟩ => ab.2.1 | ⟨3, _⟩ => ab.2.2.2.2
        | ⟨4, _⟩ => ab.1.2.2.2 | ⟨5, _⟩ => (ab.1.2.1, ab.2.2.1)
        | ⟨6, _⟩ => (ab.1.2.2.1, ab.2.2.2.1))
      (fun _ i ↦ by fin_cases i <;> rfl) (by rintro ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩; rfl))
    (fun _ ↦ rfl),
    pmfEntropyBase_pmfTriple_pair y hy0 hy1 (by decide : (0 : Fin 3) ≠ 1)]
  simp only [pmfEntropyBase_const_unit, pmf_map_id, pmfEntropyBase_pmfBinUniform,
    pmfEntropyBase_pmfPair_fst, pmfEntropyBase_pmfPair]
  ring

private lemma entropyBase2_BC (x y : ℝ) (hx0 : 0 < x) (hx1 : x < 1 / 3)
    (hy0 : 0 < y) (hy1 : y < 1 / 6) :
    pmfEntropyBase 2 ((jointABC x y hx0 hx1 hy0 hy1).map fun abc ↦ (abc.2.1, abc.2.2)) =
      2 + delta1 x + 2 * delta2 x + f2 y := by
  rw [pmfEntropyBase_comp_factor x y hx0 hx1 hy0 hy1 (fun abc ↦ (abc.2.1, abc.2.2))
    id (fun _ ↦ ()) id id Prod.snd Prod.snd (fun t ↦ (a7Coord 1 t, a7Coord 2 t))
    (mkEquiv7 (fun g ↦ ((g 2, g 5, (g 6).1, (g 3).1), (g 0, g 4, (g 6).2, (g 3).2)))
      (fun bc i ↦ match i with
        | ⟨0, _⟩ => bc.2.1 | ⟨1, _⟩ => () | ⟨2, _⟩ => bc.1.1
        | ⟨3, _⟩ => (bc.1.2.2.2, bc.2.2.2.2) | ⟨4, _⟩ => bc.2.2.1 | ⟨5, _⟩ => bc.1.2.1
        | ⟨6, _⟩ => (bc.1.2.2.1, bc.2.2.2.1))
      (fun _ i ↦ by fin_cases i <;> rfl) (by rintro ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩; rfl))
    (fun _ ↦ rfl),
    pmfEntropyBase_pmfTriple_pair y hy0 hy1 (by decide : (1 : Fin 3) ≠ 2)]
  simp only [pmfEntropyBase_const_unit, pmf_map_id, pmfEntropyBase_pmfBinUniform,
    pmfEntropyBase_pmfPair, pmfEntropyBase_pmfPair_snd]
  ring

private lemma entropyBase2_ABC (x y : ℝ) (hx0 : 0 < x) (hx1 : x < 1 / 3)
    (hy0 : 0 < y) (hy1 : y < 1 / 6) :
    pmfEntropyBase 2 (jointABC x y hx0 hx1 hy0 hy1) = 3 + 3 * delta1 x + f1 y := by
  rw [jointABC_def, pmfEntropyBase_map_of_injective 2 _ compEquivABC.injective,
    jointComponents_def, pmfEntropyBase_pi, sum_fin_seven]
  change pmfEntropyBase 2 pmfBinUniform + pmfEntropyBase 2 pmfBinUniform +
    pmfEntropyBase 2 pmfBinUniform + pmfEntropyBase 2 (pmfPair x hx0 hx1) +
    pmfEntropyBase 2 (pmfPair x hx0 hx1) + pmfEntropyBase 2 (pmfPair x hx0 hx1) +
    pmfEntropyBase 2 (pmfTriple y hy0 hy1) = _
  rw [pmfEntropyBase_pmfBinUniform, pmfEntropyBase_pmfPair, pmfEntropyBase_pmfTriple]
  ring

/-- Indexing of $(A, B, C) \in \mathcal{D}(A) \times \mathcal{D}(B) \times \mathcal{D}(C)$
by `Fin 3` ($0 \mapsto A$, $1 \mapsto B$, $2 \mapsto C$). -/
def abcTuple (abc : DomA × DomB × DomC) : Fin 3 → (Bool × Bool × Bool × Bool)
  | ⟨0, _⟩ => abc.1
  | ⟨1, _⟩ => abc.2.1
  | ⟨2, _⟩ => abc.2.2

/-- Base-2 subset entropy function $h_2(S)$ ($S \subseteq \{0, 1, 2\}$) associated to a joint
distribution $p$ on $\mathcal{D}(A) \times \mathcal{D}(B) \times \mathcal{D}(C)$. -/
def abcEntropyBase2 (p : PMF (DomA × DomB × DomC)) (S : Finset (Fin 3)) : ℝ :=
  pmfEntropyBase 2 (p.map (S.restrict ∘ abcTuple))

/-- Definitional unfolding of `abcEntropyBase2`. -/
lemma abcEntropyBase2_def (p : PMF (DomA × DomB × DomC)) (S : Finset (Fin 3)) :
    abcEntropyBase2 p S = pmfEntropyBase 2 (p.map (S.restrict ∘ abcTuple)) := rfl

/-- Base-2 subset entropy vanishes on the empty subset: `abcEntropyBase2 p ∅ = 0`. -/
@[simp]
lemma abcEntropyBase2_empty (p : PMF (DomA × DomB × DomC)) :
    abcEntropyBase2 p ∅ = 0 := by
  rw [abcEntropyBase2_def]
  exact pmfEntropyBase_subsingleton 2 _

private lemma abcEntropyBase2_eq_map {γ : Type*} [Fintype γ] (p : PMF (DomA × DomB × DomC))
    (S : Finset (Fin 3)) (proj : DomA × DomB × DomC → γ)
    (e : (↥S → Bool × Bool × Bool × Bool) ≃ γ)
    (hcomm : ∀ abc, e (S.restrict (abcTuple abc)) = proj abc) :
    abcEntropyBase2 p S = pmfEntropyBase 2 (p.map proj) := by
  rw [abcEntropyBase2_def, ← pmfEntropyBase_map_of_injective 2 _ e.injective, PMF.map_comp,
    show (⇑e ∘ S.restrict ∘ abcTuple) = proj from funext hcomm]

private def equivFin3Singleton (k : Fin 3) :
    (↥({k} : Finset (Fin 3)) → Bool × Bool × Bool × Bool) ≃ Bool × Bool × Bool × Bool where
  toFun f := f ⟨k, Finset.mem_singleton_self k⟩
  invFun v _ := v
  left_inv f := by
    funext ⟨i, hi⟩
    have hik : i = k := Finset.mem_singleton.mp hi
    subst hik; rfl
  right_inv _ := rfl

private def equivFin3Pair {j k : Fin 3} (hjk : j ≠ k) :
    (↥({j, k} : Finset (Fin 3)) → Bool × Bool × Bool × Bool) ≃
      (Bool × Bool × Bool × Bool) × (Bool × Bool × Bool × Bool) where
  toFun f :=
    (f ⟨j, Finset.mem_insert_self j {k}⟩,
     f ⟨k, Finset.mem_insert_of_mem (Finset.mem_singleton_self k)⟩)
  invFun vw i := if i.1 = j then vw.1 else vw.2
  left_inv f := by
    funext ⟨i, hi⟩
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · simp
    · have hik : i = k := Finset.mem_singleton.mp hi'
      subst hik; simp [hjk.symm]
  right_inv vw := by ext <;> simp [hjk.symm]

private def equivFin3Univ :
    (↥({0, 1, 2} : Finset (Fin 3)) → Bool × Bool × Bool × Bool) ≃ DomA × DomB × DomC where
  toFun f := (f ⟨0, by decide⟩, f ⟨1, by decide⟩, f ⟨2, by decide⟩)
  invFun abc i := match i with
    | ⟨⟨0, _⟩, _⟩ => abc.1 | ⟨⟨1, _⟩, _⟩ => abc.2.1 | ⟨⟨2, _⟩, _⟩ => abc.2.2
  left_inv f := by funext ⟨i, hi⟩; fin_cases i <;> rfl
  right_inv := by rintro ⟨_, _, _⟩; rfl

/-- Joint and marginal base-2 Shannon entropies of $(A, B, C)$ for $x \in (0, 1/3)$ and
$y \in (0, 1/6)$:
1. $H_2(A) = H_2(B) = H_2(C) = 2 + 2\delta_2(x)$,
2. $H_2(AC) = H_2(AB) = H_2(BC) = 2 + \delta_1(x) + 2\delta_2(x) + f_2(y)$,
3. $H_2(ABC) = 3 + 3\delta_1(x) + f_1(y)$. -/
theorem mainTechnicalLemmaIntersection (x y : ℝ) (hx0 : 0 < x) (hx1 : x < 1 / 3)
    (hy0 : 0 < y) (hy1 : y < 1 / 6) :
    let p := jointABC x y hx0 hx1 hy0 hy1
    (abcEntropyBase2 p {0} = 2 + 2 * delta2 x ∧
      abcEntropyBase2 p {1} = 2 + 2 * delta2 x ∧
      abcEntropyBase2 p {2} = 2 + 2 * delta2 x) ∧
    (abcEntropyBase2 p ({0} ∪ {2}) = 2 + delta1 x + 2 * delta2 x + f2 y ∧
      abcEntropyBase2 p ({0} ∪ {1}) = 2 + delta1 x + 2 * delta2 x + f2 y ∧
      abcEntropyBase2 p ({1} ∪ {2}) = 2 + delta1 x + 2 * delta2 x + f2 y) ∧
    abcEntropyBase2 p ({0} ∪ {1} ∪ {2}) = 3 + 3 * delta1 x + f1 y := by
  dsimp only
  have h02 : ({0} ∪ {2} : Finset (Fin 3)) = {0, 2} := by ext i; simp
  have h01 : ({0} ∪ {1} : Finset (Fin 3)) = {0, 1} := by ext i; simp
  have h12 : ({1} ∪ {2} : Finset (Fin 3)) = {1, 2} := by ext i; simp
  have h012 : ({0} ∪ {1} ∪ {2} : Finset (Fin 3)) = {0, 1, 2} := by ext i; simp
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [abcEntropyBase2_eq_map _ {0} Prod.fst (equivFin3Singleton 0) (fun _ ↦ rfl)]
    exact entropyBase2_A x y hx0 hx1 hy0 hy1
  · rw [abcEntropyBase2_eq_map _ {1} (fun abc ↦ abc.2.1) (equivFin3Singleton 1) (fun _ ↦ rfl)]
    exact entropyBase2_B x y hx0 hx1 hy0 hy1
  · rw [abcEntropyBase2_eq_map _ {2} (fun abc ↦ abc.2.2) (equivFin3Singleton 2) (fun _ ↦ rfl)]
    exact entropyBase2_C x y hx0 hx1 hy0 hy1
  · rw [h02, abcEntropyBase2_eq_map _ {0, 2} (fun abc ↦ (abc.1, abc.2.2))
      (equivFin3Pair (by decide : (0 : Fin 3) ≠ 2)) (fun _ ↦ rfl)]
    exact entropyBase2_AC x y hx0 hx1 hy0 hy1
  · rw [h01, abcEntropyBase2_eq_map _ {0, 1} (fun abc ↦ (abc.1, abc.2.1))
      (equivFin3Pair (by decide : (0 : Fin 3) ≠ 1)) (fun _ ↦ rfl)]
    exact entropyBase2_AB x y hx0 hx1 hy0 hy1
  · rw [h12, abcEntropyBase2_eq_map _ {1, 2} (fun abc ↦ (abc.2.1, abc.2.2))
      (equivFin3Pair (by decide : (1 : Fin 3) ≠ 2)) (fun _ ↦ rfl)]
    exact entropyBase2_BC x y hx0 hx1 hy0 hy1
  · rw [h012, abcEntropyBase2_eq_map _ {0, 1, 2} id equivFin3Univ (fun _ ↦ rfl), pmf_map_id]
    exact entropyBase2_ABC x y hx0 hx1 hy0 hy1

/-- Exact conditional mutual information identities for $(A, B, C)$ in base 2:
$I_2(A; B \mid C) = I_2(A; C \mid B) = I_2(B; C \mid A) =
2\delta_2(x) - \delta_1(x) + 2f_2(y) - f_1(y) - 1$. -/
theorem condMutualInfo_abcEntropyBase2_eq (x y : ℝ) (hx0 : 0 < x) (hx1 : x < 1 / 3)
    (hy0 : 0 < y) (hy1 : y < 1 / 6) :
    let h := abcEntropyBase2 (jointABC x y hx0 hx1 hy0 hy1)
    condMutualInfo h {0} {1} {2} = 2 * delta2 x - delta1 x + 2 * f2 y - f1 y - 1 ∧
      condMutualInfo h {0} {2} {1} = 2 * delta2 x - delta1 x + 2 * f2 y - f1 y - 1 ∧
      condMutualInfo h {1} {2} {0} = 2 * delta2 x - delta1 x + 2 * f2 y - f1 y - 1 := by
  dsimp only
  obtain ⟨⟨hA, hB, hC⟩, ⟨hAC, hAB, hBC⟩, hABC⟩ :=
    mainTechnicalLemmaIntersection x y hx0 hx1 hy0 hy1
  have hu021 : ({0} ∪ {2} ∪ {1} : Finset (Fin 3)) = {0} ∪ {1} ∪ {2} := by decide
  have hu120 : ({1} ∪ {2} ∪ {0} : Finset (Fin 3)) = {0} ∪ {1} ∪ {2} := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [condMutualInfo_def, hAC, hBC, hABC, hC]; ring
  · rw [condMutualInfo_def, Finset.union_comm {2} {1}, hu021, hAB, hBC, hABC, hB]; ring
  · rw [condMutualInfo_def, Finset.union_comm {1} {0}, Finset.union_comm {2} {0}, hu120,
      hAB, hAC, hABC, hA]; ring

/-- Exact pairwise mutual information identities for $(A, B, C)$ in base 2:
$I_2(A; B) = I_2(A; C) = I_2(B; C) = 2\delta_2(x) - \delta_1(x) - f_2(y) + 2$. -/
theorem mutualInfo_abcEntropyBase2_eq (x y : ℝ) (hx0 : 0 < x) (hx1 : x < 1 / 3)
    (hy0 : 0 < y) (hy1 : y < 1 / 6) :
    let h := abcEntropyBase2 (jointABC x y hx0 hx1 hy0 hy1)
    condMutualInfo h {0} {1} ∅ = 2 * delta2 x - delta1 x - f2 y + 2 ∧
      condMutualInfo h {0} {2} ∅ = 2 * delta2 x - delta1 x - f2 y + 2 ∧
      condMutualInfo h {1} {2} ∅ = 2 * delta2 x - delta1 x - f2 y + 2 := by
  dsimp only
  obtain ⟨⟨hA, hB, hC⟩, ⟨hAC, hAB, hBC⟩, _⟩ :=
    mainTechnicalLemmaIntersection x y hx0 hx1 hy0 hy1
  have h0 := abcEntropyBase2_empty (jointABC x y hx0 hx1 hy0 hy1)
  refine ⟨?_, ?_, ?_⟩
  · rw [condMutualInfo_def, Finset.union_empty, Finset.union_empty, Finset.union_empty,
      hA, hB, hAB, h0]; ring
  · rw [condMutualInfo_def, Finset.union_empty, Finset.union_empty, Finset.union_empty,
      hA, hC, hAC, h0]; ring
  · rw [condMutualInfo_def, Finset.union_empty, Finset.union_empty, Finset.union_empty,
      hB, hC, hBC, h0]; ring

/-- Exact joint mutual information $I_2(A; BC) = 1 + 4\delta_2(x) - 2\delta_1(x) + f_2(y) - f_1(y)$
for $(A, B, C)$ in base 2. -/
theorem mutualInfo_joint_abcEntropyBase2_eq (x y : ℝ) (hx0 : 0 < x) (hx1 : x < 1 / 3)
    (hy0 : 0 < y) (hy1 : y < 1 / 6) :
    condMutualInfo (abcEntropyBase2 (jointABC x y hx0 hx1 hy0 hy1)) {0} ({1} ∪ {2}) ∅ =
      1 + 4 * delta2 x - 2 * delta1 x + f2 y - f1 y := by
  obtain ⟨⟨hA, _, _⟩, ⟨_, _, hBC⟩, hABC⟩ :=
    mainTechnicalLemmaIntersection x y hx0 hx1 hy0 hy1
  have h0 := abcEntropyBase2_empty (jointABC x y hx0 hx1 hy0 hy1)
  have hu : ({0} ∪ ({1} ∪ {2}) ∪ ∅ : Finset (Fin 3)) = {0} ∪ {1} ∪ {2} := by decide
  rw [condMutualInfo_def, Finset.union_empty, Finset.union_empty, hu, hA, hBC, hABC, h0]; ring

end JointEntropies

/-! ### Twelve-variable subset entropy bridge and counterexample -/

section TwelveVariableBridge

/-- Base-2 subset entropy $h_{\mu,2}(S) = H_\mu(S) / \log 2$ for a measure $\mu$ on twelve
binary variables `Fin 12 → Bool`. -/
def subsetEntropyBase2 (μ : Measure (Fin 12 → Bool)) (S : Finset (Fin 12)) : ℝ :=
  subsetEntropyReal μ S / Real.log 2

/-- Definitional unfolding of `subsetEntropyBase2`. -/
lemma subsetEntropyBase2_def (μ : Measure (Fin 12 → Bool)) (S : Finset (Fin 12)) :
    subsetEntropyBase2 μ S = subsetEntropyReal μ S / Real.log 2 := rfl

private def equivVarsA : (↥varsA → Bool) ≃ DomA where
  toFun f := (f ⟨0, by decide⟩, f ⟨1, by decide⟩, f ⟨2, by decide⟩, f ⟨3, by decide⟩)
  invFun a i :=
    if i.1 = 0 then a.1 else if i.1 = 1 then a.2.1 else if i.1 = 2 then a.2.2.1 else a.2.2.2
  left_inv f := by funext ⟨i, hi⟩; fin_cases i <;> simp [varsA] at hi ⊢
  right_inv := by rintro ⟨_, _, _, _⟩; simp

private def equivVarsB : (↥varsB → Bool) ≃ DomB where
  toFun f := (f ⟨4, by decide⟩, f ⟨5, by decide⟩, f ⟨6, by decide⟩, f ⟨7, by decide⟩)
  invFun b i :=
    if i.1 = 4 then b.1 else if i.1 = 5 then b.2.1 else if i.1 = 6 then b.2.2.1 else b.2.2.2
  left_inv f := by funext ⟨i, hi⟩; fin_cases i <;> simp [varsB] at hi ⊢
  right_inv := by rintro ⟨_, _, _, _⟩; simp

private def equivVarsC : (↥varsC → Bool) ≃ DomC where
  toFun f := (f ⟨8, by decide⟩, f ⟨9, by decide⟩, f ⟨10, by decide⟩, f ⟨11, by decide⟩)
  invFun c i :=
    if i.1 = 8 then c.1 else if i.1 = 9 then c.2.1 else if i.1 = 10 then c.2.2.1 else c.2.2.2
  left_inv f := by funext ⟨i, hi⟩; fin_cases i <;> simp [varsC] at hi ⊢
  right_inv := by rintro ⟨_, _, _, _⟩; simp

private def equivRestrictUnion {n : ℕ} {S T : Finset (Fin n)} (hST : Disjoint S T)
    {α β : Type*} (eS : (↥S → Bool) ≃ α) (eT : (↥T → Bool) ≃ β) :
    (↥(S ∪ T) → Bool) ≃ α × β where
  toFun f :=
    (eS (fun i ↦ f ⟨i.1, Finset.mem_union_left T i.2⟩),
     eT (fun i ↦ f ⟨i.1, Finset.mem_union_right S i.2⟩))
  invFun ab i :=
    if hi : i.1 ∈ S then eS.symm ab.1 ⟨i.1, hi⟩
    else eT.symm ab.2 ⟨i.1, (Finset.mem_union.mp i.2).resolve_left hi⟩
  left_inv f := by
    funext ⟨i, hi⟩; dsimp only; split_ifs with hiS
    · exact congrFun (eS.symm_apply_apply _) ⟨i, hiS⟩
    · exact congrFun (eT.symm_apply_apply _) ⟨i, (Finset.mem_union.mp hi).resolve_left hiS⟩
  right_inv := by
    rintro ⟨a, b⟩; apply Prod.ext
    · dsimp only; conv_rhs => rw [← eS.apply_symm_apply a]
      congr 1; funext ⟨i, hi⟩; simp [hi]
    · dsimp only; conv_rhs => rw [← eT.apply_symm_apply b]
      congr 1; funext ⟨i, hi⟩; have hiS : i ∉ S := Finset.disjoint_right.mp hST hi; simp [hiS]

private lemma subsetEntropyReal_joint12_eq {γ : Type*} [Fintype γ]
    (x y : ℝ) (hx0 : 0 < x) (hx1 : x < 1 / 3) (hy0 : 0 < y) (hy1 : y < 1 / 6)
    (S : Finset (Fin 12))
    (proj : DomA × DomB × DomC → γ)
    (e : (↥S → Bool) ≃ γ)
    (hcomm : ∀ ω : Fin 12 → Bool, e (S.restrict ω) = proj (abcEquivFin12.symm ω)) :
    subsetEntropyReal (joint12 x y hx0 hx1 hy0 hy1).toMeasure S =
      Real.log 2 * pmfEntropyBase 2 ((jointABC x y hx0 hx1 hy0 hy1).map proj) := by
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  rw [subsetEntropyReal_eq_shannonEntropyReal,
    PMF.toMeasure_map S.restrict (joint12 x y hx0 hx1 hy0 hy1) Measurable.of_discrete,
    shannonEntropyReal_toMeasure,
    ← pmfShannonEntropyReal_map_of_injective _ e.injective,
    PMF.map_comp,
    show e ∘ S.restrict = proj ∘ abcEquivFin12.symm from funext hcomm,
    joint12_def, PMF.map_comp]
  have hcomp : (proj ∘ abcEquivFin12.symm) ∘ abcEquivFin12 = proj := by ext abc; simp
  rw [hcomp, pmfEntropyBase_eq_div, Nat.cast_ofNat, mul_div_cancel₀ _ hlog2]

private lemma subsetEntropyBase2_joint12_eq {γ : Type*} [Fintype γ]
    (x y : ℝ) (hx0 : 0 < x) (hx1 : x < 1 / 3) (hy0 : 0 < y) (hy1 : y < 1 / 6)
    (S : Finset (Fin 12))
    (proj : DomA × DomB × DomC → γ)
    (e : (↥S → Bool) ≃ γ)
    (hcomm : ∀ ω : Fin 12 → Bool, e (S.restrict ω) = proj (abcEquivFin12.symm ω)) :
    subsetEntropyBase2 (joint12 x y hx0 hx1 hy0 hy1).toMeasure S =
      pmfEntropyBase 2 ((jointABC x y hx0 hx1 hy0 hy1).map proj) := by
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  rw [subsetEntropyBase2_def, subsetEntropyReal_joint12_eq x y hx0 hx1 hy0 hy1 S proj e hcomm,
    mul_div_cancel_left₀ _ hlog2]

private lemma subsetEntropyBase2_joint12_values (x y : ℝ) (hx0 : 0 < x) (hx1 : x < 1 / 3)
    (hy0 : 0 < y) (hy1 : y < 1 / 6) :
    let h := subsetEntropyBase2 (joint12 x y hx0 hx1 hy0 hy1).toMeasure
    h varsA = 2 + 2 * delta2 x ∧
      h varsB = 2 + 2 * delta2 x ∧
      h varsC = 2 + 2 * delta2 x ∧
      h (varsA ∪ varsC) = 2 + delta1 x + 2 * delta2 x + f2 y ∧
      h (varsA ∪ varsB) = 2 + delta1 x + 2 * delta2 x + f2 y ∧
      h (varsB ∪ varsC) = 2 + delta1 x + 2 * delta2 x + f2 y ∧
      h (varsA ∪ varsB ∪ varsC) = 3 + 3 * delta1 x + f1 y := by
  dsimp only
  have hDisjAC : Disjoint varsA varsC := by decide
  have hDisjAB : Disjoint varsA varsB := by decide
  have hDisjBC : Disjoint varsB varsC := by decide
  have hDisjABC : Disjoint (varsA ∪ varsB) varsC := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [subsetEntropyBase2_joint12_eq x y hx0 hx1 hy0 hy1 varsA Prod.fst equivVarsA
      (fun _ ↦ rfl)]
    exact entropyBase2_A x y hx0 hx1 hy0 hy1
  · rw [subsetEntropyBase2_joint12_eq x y hx0 hx1 hy0 hy1 varsB (fun abc ↦ abc.2.1) equivVarsB
      (fun _ ↦ rfl)]
    exact entropyBase2_B x y hx0 hx1 hy0 hy1
  · rw [subsetEntropyBase2_joint12_eq x y hx0 hx1 hy0 hy1 varsC (fun abc ↦ abc.2.2) equivVarsC
      (fun _ ↦ rfl)]
    exact entropyBase2_C x y hx0 hx1 hy0 hy1
  · rw [subsetEntropyBase2_joint12_eq x y hx0 hx1 hy0 hy1 (varsA ∪ varsC)
      (fun abc ↦ (abc.1, abc.2.2)) (equivRestrictUnion hDisjAC equivVarsA equivVarsC)
      (fun _ ↦ rfl)]
    exact entropyBase2_AC x y hx0 hx1 hy0 hy1
  · rw [subsetEntropyBase2_joint12_eq x y hx0 hx1 hy0 hy1 (varsA ∪ varsB)
      (fun abc ↦ (abc.1, abc.2.1)) (equivRestrictUnion hDisjAB equivVarsA equivVarsB)
      (fun _ ↦ rfl)]
    exact entropyBase2_AB x y hx0 hx1 hy0 hy1
  · rw [subsetEntropyBase2_joint12_eq x y hx0 hx1 hy0 hy1 (varsB ∪ varsC)
      (fun abc ↦ (abc.2.1, abc.2.2)) (equivRestrictUnion hDisjBC equivVarsB equivVarsC)
      (fun _ ↦ rfl)]
    exact entropyBase2_BC x y hx0 hx1 hy0 hy1
  · let eABC : (↥(varsA ∪ varsB ∪ varsC) → Bool) ≃ DomA × DomB × DomC :=
      (equivRestrictUnion hDisjABC (equivRestrictUnion hDisjAB equivVarsA equivVarsB)
        equivVarsC).trans (Equiv.prodAssoc DomA DomB DomC)
    rw [subsetEntropyBase2_joint12_eq x y hx0 hx1 hy0 hy1 (varsA ∪ varsB ∪ varsC)
      id eABC (fun _ ↦ rfl), pmf_map_id]
    exact entropyBase2_ABC x y hx0 hx1 hy0 hy1

private lemma exists_param_intersection_gap {lam : ℝ} (hlam : 0 < lam) :
    ∃ t : ℝ, 0 < t ∧ t < 1 / 6 ∧
      lam * ((2 * delta2 t - delta1 t + 2 * f2 t - f1 t - 1) +
        (2 * delta2 t - delta1 t + 2 * f2 t - f1 t - 1)) <
        2 * delta2 t - delta1 t - f2 t + 2 := by
  let ci : ℝ → ℝ := fun t ↦ 2 * delta2 t - delta1 t + 2 * f2 t - f1 t - 1
  let mi : ℝ → ℝ := fun t ↦ 2 * delta2 t - delta1 t - f2 t + 2
  have hci : Tendsto ci (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h := ((((tendsto_delta2.const_mul 2).sub tendsto_delta1).add
      (tendsto_f2.const_mul 2)).sub tendsto_f1).sub (tendsto_const_nhds (x := (1 : ℝ)))
    have h0 : (2 * 0 - 0 + 2 * 1 - 1 - 1 : ℝ) = 0 := by ring
    rw [h0] at h; exact h
  have hsum : Tendsto (fun t ↦ ci t + ci t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa only [add_zero] using hci.add hci
  have hmi : Tendsto mi (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have h := (((tendsto_delta2.const_mul 2).sub tendsto_delta1).sub tendsto_f2).add
      (tendsto_const_nhds (x := (2 : ℝ)))
    have h1 : (2 * 0 - 0 - 1 + 2 : ℝ) = 1 := by ring
    rw [h1] at h; exact h
  have hbound_pos : 0 < 1 / (2 * lam) := by positivity
  have hev_ci : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), ci t + ci t < 1 / (2 * lam) :=
    (tendsto_order.mp hsum).2 (1 / (2 * lam)) hbound_pos
  have hev_mi : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), (1 / 2 : ℝ) < mi t :=
    (tendsto_order.mp hmi).1 (1 / 2) (by norm_num)
  have hev_ioo : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t ∈ Set.Ioo (0 : ℝ) (1 / 6) :=
    Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 6)
  obtain ⟨t, ht_ioo, ht_ci, ht_mi⟩ := (hev_ioo.and (hev_ci.and hev_mi)).exists
  refine ⟨t, ht_ioo.1, ht_ioo.2, ?_⟩
  have hmul : lam * (ci t + ci t) < lam * (1 / (2 * lam)) := mul_lt_mul_of_pos_left ht_ci hlam
  have hhalf : lam * (1 / (2 * lam)) = 1 / 2 := by field_simp [hlam.ne']
  exact hmul.trans_le (hhalf.trans_le ht_mi.le)

/-- Exact conditional and pairwise mutual information identities on `Finset (Fin 12)` for the
twelve-variable joint distribution `joint12 x y hx0 hx1 hy0 hy1` under base-2 subset entropy
`subsetEntropyBase2`:
1. $I_2(A; B \mid C) = I_2(A; C \mid B) = I_2(B; C \mid A) =
   2\delta_2(x) - \delta_1(x) + 2f_2(y) - f_1(y) - 1$,
2. $I_2(A; B) = 2\delta_2(x) - \delta_1(x) - f_2(y) + 2$,
3. $I_2(A; BC) = 1 + 4\delta_2(x) - 2\delta_1(x) + f_2(y) - f_1(y)$. -/
theorem mutualInfo_subsetEntropyBase2_eq (x y : ℝ) (hx0 : 0 < x) (hx1 : x < 1 / 3)
    (hy0 : 0 < y) (hy1 : y < 1 / 6) :
    let h := subsetEntropyBase2 (joint12 x y hx0 hx1 hy0 hy1).toMeasure
    condMutualInfo h varsA varsB varsC = 2 * delta2 x - delta1 x + 2 * f2 y - f1 y - 1 ∧
      condMutualInfo h varsA varsC varsB = 2 * delta2 x - delta1 x + 2 * f2 y - f1 y - 1 ∧
      condMutualInfo h varsB varsC varsA = 2 * delta2 x - delta1 x + 2 * f2 y - f1 y - 1 ∧
      condMutualInfo h varsA varsB ∅ = 2 * delta2 x - delta1 x - f2 y + 2 ∧
      condMutualInfo h varsA (varsB ∪ varsC) ∅ =
        1 + 4 * delta2 x - 2 * delta1 x + f2 y - f1 y := by
  dsimp only
  obtain ⟨hA, hB, hC, hAC, hAB, hBC, hABC⟩ :=
    subsetEntropyBase2_joint12_values x y hx0 hx1 hy0 hy1
  have h0 : subsetEntropyBase2 (joint12 x y hx0 hx1 hy0 hy1).toMeasure ∅ = 0 := by
    rw [subsetEntropyBase2_def, subsetEntropyReal_empty, zero_div]
  have huACB : varsA ∪ varsC ∪ varsB = varsA ∪ varsB ∪ varsC := by ext i; simp; tauto
  have huBCA : varsB ∪ varsC ∪ varsA = varsA ∪ varsB ∪ varsC := by ext i; simp; tauto
  have huABC : varsA ∪ (varsB ∪ varsC) ∪ ∅ = varsA ∪ varsB ∪ varsC := by ext i; simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [condMutualInfo_def, hAC, hBC, hABC, hC]; ring
  · rw [condMutualInfo_def, Finset.union_comm varsC varsB, huACB, hAB, hBC, hABC, hB]; ring
  · rw [condMutualInfo_def, Finset.union_comm varsB varsA, Finset.union_comm varsC varsA,
      huBCA, hAB, hAC, hABC, hA]; ring
  · rw [condMutualInfo_def, Finset.union_empty, Finset.union_empty, Finset.union_empty,
      hA, hB, hAB, h0]; ring
  · rw [condMutualInfo_def, Finset.union_empty, Finset.union_empty, huABC, hA, hBC, hABC, h0]
    ring

private lemma condMutualInfo_subsetEntropyReal_eq_log_mul (μ : Measure (Fin 12 → Bool))
    (U V W : Finset (Fin 12)) :
    condMutualInfo (subsetEntropyReal μ) U V W =
      Real.log 2 * condMutualInfo (subsetEntropyBase2 μ) U V W := by
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hsub : subsetEntropyReal μ = fun S ↦ Real.log 2 * subsetEntropyBase2 μ S :=
    funext fun S ↦ by rw [subsetEntropyBase2_def, mul_div_cancel₀ _ hlog2]
  rw [hsub, condMutualInfo_def, condMutualInfo_def]
  ring

private lemma delta_f_ci_nonneg (x y : ℝ) (hx0 : 0 < x) (hx1 : x < 1 / 3)
    (hy0 : 0 < y) (hy1 : y < 1 / 6) :
    0 ≤ 2 * delta2 x - delta1 x + 2 * f2 y - f1 y - 1 := by
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hnn : 0 ≤ condMutualInfo (subsetEntropyReal (joint12 x y hx0 hx1 hy0 hy1).toMeasure)
      varsA varsB varsC :=
    condMutualInfo_nonneg (isPolymatroidRank_subsetEntropyReal _) varsA varsB varsC
  rw [condMutualInfo_subsetEntropyReal_eq_log_mul,
    (mutualInfo_subsetEntropyBase2_eq x y hx0 hx1 hy0 hy1).1] at hnn
  exact nonneg_of_mul_nonneg_right hnn hlog2

/-- **The intersection axiom does not relax (combined base-2 statement on
$\mathcal{D}(A) \times \mathcal{D}(B) \times \mathcal{D}(C)$)**: for every $\lambda > 0$, there
exists a strictly positive joint distribution $p(A, B, C)$ satisfying both
$\lambda \bigl(I_2(A; B \mid C) + I_2(A; C \mid B)\bigr) < I_2(A; B)$ and
$\lambda \bigl(I_2(A; B \mid C) + I_2(A; C \mid B)\bigr) < I_2(A; BC)$. -/
theorem intersection_axiom_does_not_relax (lam : ℝ) (hlam : 0 < lam) :
    ∃ p : PMF (DomA × DomB × DomC),
      (∀ abc, 0 < (p abc).toReal ∧ (p abc).toReal < 1) ∧
      lam * (condMutualInfo (abcEntropyBase2 p) {0} {1} {2} +
        condMutualInfo (abcEntropyBase2 p) {0} {2} {1}) <
        condMutualInfo (abcEntropyBase2 p) {0} {1} ∅ ∧
      lam * (condMutualInfo (abcEntropyBase2 p) {0} {1} {2} +
        condMutualInfo (abcEntropyBase2 p) {0} {2} {1}) <
        condMutualInfo (abcEntropyBase2 p) {0} ({1} ∪ {2}) ∅ := by
  obtain ⟨t, ht0, ht1, hgap⟩ := exists_param_intersection_gap hlam
  have ht1' : t < 1 / 3 := by linarith
  refine ⟨jointABC t t ht0 ht1' ht0 ht1, jointABC_pos_and_lt_one t t ht0 ht1' ht0 ht1, ?_, ?_⟩
  · obtain ⟨h1, h2, _⟩ := condMutualInfo_abcEntropyBase2_eq t t ht0 ht1' ht0 ht1
    obtain ⟨h3, _, _⟩ := mutualInfo_abcEntropyBase2_eq t t ht0 ht1' ht0 ht1
    rw [h1, h2, h3]; exact hgap
  · obtain ⟨h1, h2, _⟩ := condMutualInfo_abcEntropyBase2_eq t t ht0 ht1' ht0 ht1
    have h4 := mutualInfo_joint_abcEntropyBase2_eq t t ht0 ht1' ht0 ht1
    rw [h1, h2, h4]; linarith [delta_f_ci_nonneg t t ht0 ht1' ht0 ht1]

/-- **The intersection axiom does not relax (base-2 mutual information $I_2(A; B)$ version)**:
for every $\lambda > 0$, there exists a strictly positive joint distribution
$p : \mathrm{PMF}(\mathcal{D}(A) \times \mathcal{D}(B) \times \mathcal{D}(C))$ such that
$\lambda \bigl(I_2(A; B \mid C) + I_2(A; C \mid B)\bigr) < I_2(A; B)$. -/
theorem intersection_axiom_does_not_relax_base2 (lam : ℝ) (hlam : 0 < lam) :
    ∃ p : PMF (DomA × DomB × DomC),
      (∀ abc, 0 < (p abc).toReal ∧ (p abc).toReal < 1) ∧
      lam * (condMutualInfo (abcEntropyBase2 p) {0} {1} {2} +
        condMutualInfo (abcEntropyBase2 p) {0} {2} {1}) <
        condMutualInfo (abcEntropyBase2 p) {0} {1} ∅ := by
  obtain ⟨p, hp, h1, _⟩ := intersection_axiom_does_not_relax lam hlam
  exact ⟨p, hp, h1⟩

/-- **The intersection axiom does not relax (base-2 joint mutual information $I_2(A; BC)$
version)**: for every $\lambda > 0$, there exists a strictly positive joint distribution
$p : \mathrm{PMF}(\mathcal{D}(A) \times \mathcal{D}(B) \times \mathcal{D}(C))$ such that
$\lambda \bigl(I_2(A; B \mid C) + I_2(A; C \mid B)\bigr) < I_2(A; BC)$. -/
theorem intersection_axiom_does_not_relax_joint_base2 (lam : ℝ) (hlam : 0 < lam) :
    ∃ p : PMF (DomA × DomB × DomC),
      (∀ abc, 0 < (p abc).toReal ∧ (p abc).toReal < 1) ∧
      lam * (condMutualInfo (abcEntropyBase2 p) {0} {1} {2} +
        condMutualInfo (abcEntropyBase2 p) {0} {2} {1}) <
        condMutualInfo (abcEntropyBase2 p) {0} ({1} ∪ {2}) ∅ := by
  obtain ⟨p, hp, _, h2⟩ := intersection_axiom_does_not_relax lam hlam
  exact ⟨p, hp, h2⟩

/-- **The intersection axiom does not relax (base-2 twelve-variable subset entropy version)**:
for every $\lambda > 0$, there exists a strictly positive joint distribution
$p : \mathrm{PMF}(\mathrm{Fin}\,12 \to \mathrm{Bool})$ violating $\lambda$-approximate
intersection for both $I_2(A; B)$ and $I_2(A; BC)$. -/
theorem intersection_axiom_does_not_relax_subsetEntropyBase2 (lam : ℝ) (hlam : 0 < lam) :
    ∃ p : PMF (Fin 12 → Bool),
      (∀ ω, 0 < (p ω).toReal ∧ (p ω).toReal < 1) ∧
      lam * (condMutualInfo (subsetEntropyBase2 p.toMeasure) varsA varsB varsC +
        condMutualInfo (subsetEntropyBase2 p.toMeasure) varsA varsC varsB) <
        condMutualInfo (subsetEntropyBase2 p.toMeasure) varsA varsB ∅ ∧
      lam * (condMutualInfo (subsetEntropyBase2 p.toMeasure) varsA varsB varsC +
        condMutualInfo (subsetEntropyBase2 p.toMeasure) varsA varsC varsB) <
        condMutualInfo (subsetEntropyBase2 p.toMeasure) varsA (varsB ∪ varsC) ∅ := by
  obtain ⟨t, ht0, ht1, hgap⟩ := exists_param_intersection_gap hlam
  have ht1' : t < 1 / 3 := by linarith
  refine ⟨joint12 t t ht0 ht1' ht0 ht1, joint12_pos_and_lt_one t t ht0 ht1' ht0 ht1, ?_, ?_⟩
  · obtain ⟨h1, h2, _, h3, _⟩ := mutualInfo_subsetEntropyBase2_eq t t ht0 ht1' ht0 ht1
    rw [h1, h2, h3]; exact hgap
  · obtain ⟨h1, h2, _, _, h4⟩ := mutualInfo_subsetEntropyBase2_eq t t ht0 ht1' ht0 ht1
    rw [h1, h2, h4]; linarith [delta_f_ci_nonneg t t ht0 ht1' ht0 ht1]

/-- **The intersection axiom does not relax (natural-logarithm `subsetEntropyReal` version)**:
for every $\lambda > 0$, there exists a strictly positive joint distribution
$p : \mathrm{PMF}(\mathrm{Fin}\,12 \to \mathrm{Bool})$ whose entropic polymatroid
$h_p = \mathrm{subsetEntropyReal}(p)$ satisfies
$\lambda \bigl(I_{h_p}(A; B \mid C) + I_{h_p}(A; C \mid B)\bigr) < I_{h_p}(A; B)$ and
$\lambda \bigl(I_{h_p}(A; B \mid C) + I_{h_p}(A; C \mid B)\bigr) < I_{h_p}(A; BC)$. -/
theorem intersection_axiom_does_not_relax_subsetEntropyReal (lam : ℝ) (hlam : 0 < lam) :
    ∃ p : PMF (Fin 12 → Bool),
      (∀ ω, 0 < (p ω).toReal ∧ (p ω).toReal < 1) ∧
      lam * (condMutualInfo (subsetEntropyReal p.toMeasure) varsA varsB varsC +
        condMutualInfo (subsetEntropyReal p.toMeasure) varsA varsC varsB) <
        condMutualInfo (subsetEntropyReal p.toMeasure) varsA varsB ∅ ∧
      lam * (condMutualInfo (subsetEntropyReal p.toMeasure) varsA varsB varsC +
        condMutualInfo (subsetEntropyReal p.toMeasure) varsA varsC varsB) <
        condMutualInfo (subsetEntropyReal p.toMeasure) varsA (varsB ∪ varsC) ∅ := by
  obtain ⟨p, hp_pos, hlt_ab, hlt_abc⟩ :=
    intersection_axiom_does_not_relax_subsetEntropyBase2 lam hlam
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  refine ⟨p, hp_pos, ?_, ?_⟩
  · simp only [condMutualInfo_subsetEntropyReal_eq_log_mul]
    have hmul := mul_lt_mul_of_pos_left hlt_ab hlog2; linarith
  · simp only [condMutualInfo_subsetEntropyReal_eq_log_mul]
    have hmul := mul_lt_mul_of_pos_left hlt_abc hlog2; linarith

end TwelveVariableBridge

end Papers.arxiv_2310_13942

end
