module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanchen Zhao, Dong E. Liu, "Extracting
   Error Thresholds through the Framework of Approximate Quantum Error Correction Condition",
   arXiv:2312.16991 (v1), https://arxiv.org/abs/2312.16991, DOI:
   https://doi.org/10.1103/PhysRevResearch.6.043258. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_16991/README.md.
-/

public import Papers.arxiv_2312_16991.StabilizerReplicaCarlson
public import Papers.arxiv_2312_16991.AsymptoticRecovery
public import PaperLib.InformationTheory.Entropy.Conditional

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Stabilizer Thresholds, Maximum Likelihood Decoding, and Statistical Mechanical Couplings

Formalizes the maximum-likelihood decoder (MLD) conditional entropy bridge `H(L | S)`, Main
Text Lemma 2 (`eq:main`), finite-size bounds Eq. (11) (`eq:succ-prob`), Theorem 2 / SI Theorem 3,
Main Text Remark (`1 - Pr(l = 0) = Ω(1 / k)`), Supplemental Information Secs. SII.C–SII.D
(Eqs. S46–S61, S65), symplectic Fourier coupling expansions for single-qudit and locally
correlated stochastic Weyl noise (Eqs. S57–S60), and a concrete 3-qubit bit-flip stabilizer
witness. All results are proved under standard Lean axioms.

## Source correspondence

Corresponds to Yuanchen Zhao and Dong E. Liu, *"Extracting Error Thresholds through the Framework
of Approximate Quantum Error Correction Condition"*, `arXiv:2312.16991v1`, Main Text Lemma 2,
Eq. (11), Theorem 2, Remark (p. 425), and Supplemental Information Secs. SII.C–SII.D
(Eqs. S46–S61, S65, Theorem 3).
-/

public section

noncomputable section

open Filter MeasureTheory Topology

namespace Papers.arxiv_2312_16991

/-! ### Section 1: Syndrome, Logical Class, and MLD Distributions (SI Eqs. S46–S51) -/

namespace StabilizerQECSystem

section Distributions

variable {d n : ℕ} [Fact d.Prime] (S : StabilizerQECSystem d n)

private lemma finite_logical : Finite (LogicalSpace S.M) :=
  Finite.of_surjective _ (Submodule.mkQ_surjective _)

/-- Canonical syndrome quotient projection `η ↦ [η] ∈ V / M⊥` (SI Sec. SII.C). -/
def syndromeOf (η : PhaseSpace d n) : SyndromeSpace S.M := Submodule.Quotient.mk η
/-- Definitional expansion of `StabilizerQECSystem.syndromeOf`. -/
theorem syndromeOf_def : S.syndromeOf = fun η ↦ Submodule.Quotient.mk η := by rfl
/-- Evaluation of `StabilizerQECSystem.syndromeOf`. -/
@[grind =] theorem syndromeOf_apply (η : PhaseSpace d n) :
    S.syndromeOf η = (Submodule.Quotient.mk η : SyndromeSpace S.M) := by rfl

/-- Equality of syndromes `syndromeOf η₁ = syndromeOf η₂` holds iff `η₁ - η₂ ∈ M⊥`. -/
theorem syndromeOf_eq_iff {η₁ η₂ : PhaseSpace d n} :
    S.syndromeOf η₁ = S.syndromeOf η₂ ↔ η₁ - η₂ ∈ symplecticPerp S.M :=
  Submodule.Quotient.eq (symplecticPerp S.M)

/-- Shifts by `w ∈ M⊥` leave `syndromeOf` invariant. -/
@[simp] theorem syndromeOf_add_mem_perp (η : PhaseSpace d n) {w : PhaseSpace d n}
    (hw : w ∈ symplecticPerp S.M) : S.syndromeOf (η + w) = S.syndromeOf η :=
  S.syndromeOf_eq_iff.mpr (by simpa only [add_sub_cancel_left] using hw)

/-- `syndromeOf` is surjective onto `SyndromeSpace S.M`. -/
theorem syndromeOf_surjective : Function.Surjective S.syndromeOf := Submodule.mkQ_surjective _

/-- Logical equivalence class `l ∈ M⊥ / M` of `η` relative to a syndrome section `rep`. -/
def logicalOf (rep : SyndromeSpace S.M → PhaseSpace d n)
    (hrep : ∀ s, S.syndromeOf (rep s) = s) (η : PhaseSpace d n) : LogicalSpace S.M :=
  Submodule.Quotient.mk ⟨η - rep (S.syndromeOf η), S.syndromeOf_eq_iff.mp (by rw [hrep])⟩
/-- Definitional expansion of `StabilizerQECSystem.logicalOf`. -/
theorem logicalOf_def (rep : SyndromeSpace S.M → PhaseSpace d n)
    (hrep : ∀ s, S.syndromeOf (rep s) = s) : S.logicalOf rep hrep = fun η : PhaseSpace d n ↦
    Submodule.Quotient.mk ⟨η - rep (S.syndromeOf η), S.syndromeOf_eq_iff.mp (by rw [hrep])⟩ :=
  by rfl
/-- Evaluation of `StabilizerQECSystem.logicalOf`. -/
@[simp, grind =] theorem logicalOf_apply (rep : SyndromeSpace S.M → PhaseSpace d n)
    (hrep : ∀ s, S.syndromeOf (rep s) = s) (η : PhaseSpace d n) : S.logicalOf rep hrep η =
    Submodule.Quotient.mk ⟨η - rep (S.syndromeOf η), S.syndromeOf_eq_iff.mp (by rw [hrep])⟩ :=
  by rfl

/-- Joint probability `Pr(s, l) = Z(rep s + l)` of syndrome `s` and logical `l` (SI Eq. S46). -/
def probJoint (rep : SyndromeSpace S.M → PhaseSpace d n)
    (s : SyndromeSpace S.M) (l : LogicalSpace S.M) : ℝ := S.partitionZLogical (rep s) l
/-- Definitional expansion of `StabilizerQECSystem.probJoint`. -/
theorem probJoint_def (rep : SyndromeSpace S.M → PhaseSpace d n) :
    S.probJoint rep = fun s l ↦ S.partitionZLogical (rep s) l := by rfl
/-- Evaluation of `StabilizerQECSystem.probJoint`. -/
@[simp, grind =] theorem probJoint_apply (rep : SyndromeSpace S.M → PhaseSpace d n)
    (s : SyndromeSpace S.M) (l : LogicalSpace S.M) :
    S.probJoint rep s l = S.partitionZLogical (rep s) l := by rfl

/-- Explicit coset-sum `Pr(s, ⟦w⟧) = ∑ m : S.M, Pr(rep s + (w.1 + m.1))` (SI Eq. S46). -/
theorem probJoint_mk [Fintype S.M] (rep : SyndromeSpace S.M → PhaseSpace d n)
    (s : SyndromeSpace S.M) (w : symplecticPerp S.M) :
    S.probJoint rep s (Submodule.Quotient.mk w) = ∑ m : S.M, S.prob (rep s + (w.1 + m.1)) := by
  simp only [probJoint_apply, S.partitionZLogical_mk, S.partitionZ_apply, add_assoc]

/-- Nonnegativity `0 ≤ Pr(s, l)`. -/
theorem probJoint_nonneg (rep : SyndromeSpace S.M → PhaseSpace d n)
    (s : SyndromeSpace S.M) (l : LogicalSpace S.M) : 0 ≤ S.probJoint rep s l :=
  S.partitionZLogical_nonneg (rep s) l

private lemma syndromeOf_rep_add_mem (rep : SyndromeSpace S.M → PhaseSpace d n)
    (hrep : ∀ s, S.syndromeOf (rep s) = s) (s : SyndromeSpace S.M)
    (w : symplecticPerp S.M) (m : S.M) : S.syndromeOf (rep s + w.1 + m.1) = s := by
  rw [add_assoc, S.syndromeOf_add_mem_perp (rep s) ((symplecticPerp S.M).add_mem w.2
    ((isIsotropic_iff_le_symplecticPerp S.M).mp S.isotropic m.2)), hrep s]

private lemma logicalOf_rep_add_out (rep : SyndromeSpace S.M → PhaseSpace d n)
    (hrep : ∀ s, S.syndromeOf (rep s) = s) (s : SyndromeSpace S.M)
    (l : LogicalSpace S.M) (m : S.M) :
    S.logicalOf rep hrep (rep s + (Quotient.out l).1 + m.1) = l := by
  have hs := S.syndromeOf_rep_add_mem rep hrep s (Quotient.out l) m
  refine ((Submodule.Quotient.eq _).mpr ?_).trans (Quotient.out_eq l)
  rw [Submodule.mem_comap]; change (rep s + (Quotient.out l).1 + m.1 -
    rep (S.syndromeOf (rep s + (Quotient.out l).1 + m.1))) - (Quotient.out l).1 ∈ S.M
  rw [hs, show rep s + (Quotient.out l).1 + m.1 - rep s - (Quotient.out l).1 = m.1 by abel]
  exact m.2

private def phaseSpaceEquiv (rep : SyndromeSpace S.M → PhaseSpace d n)
    (hrep : ∀ s, S.syndromeOf (rep s) = s) :
    PhaseSpace d n ≃ (SyndromeSpace S.M × LogicalSpace S.M) × S.M where
  toFun η :=
    let w : symplecticPerp S.M :=
      ⟨η - rep (S.syndromeOf η), S.syndromeOf_eq_iff.mp (by rw [hrep])⟩
    let l : LogicalSpace S.M := Submodule.Quotient.mk w
    ((S.syndromeOf η, l), ⟨w.1 - (Quotient.out l).1, Submodule.mem_comap.mp
      ((Submodule.Quotient.eq _).mp (Quotient.out_eq l).symm)⟩)
  invFun p := rep p.1.1 + (Quotient.out p.1.2).1 + p.2.1
  left_inv η := by dsimp only; abel
  right_inv p := by
    rcases p with ⟨⟨s, l⟩, m⟩
    have hs := S.syndromeOf_rep_add_mem rep hrep s (Quotient.out l) m
    have hl := S.logicalOf_rep_add_out rep hrep s l m
    refine Prod.ext (Prod.ext hs hl) (Subtype.ext ?_)
    dsimp only; rw [← S.logicalOf_apply rep hrep, hl, hs]; abel

/-- Fiber-sum decomposition over syndrome `s` and logical class `l` (SI Eqs. S46, S52). -/
theorem sum_phaseSpace_mul_eq_sum_probJoint [Fintype (LogicalSpace S.M)]
    (rep : SyndromeSpace S.M → PhaseSpace d n) (hrep : ∀ s, S.syndromeOf (rep s) = s)
    (g : SyndromeSpace S.M → LogicalSpace S.M → ℝ) :
    ∑ η : PhaseSpace d n, S.prob η * g (S.syndromeOf η) (S.logicalOf rep hrep η) =
      ∑ s : SyndromeSpace S.M, ∑ l : LogicalSpace S.M, S.probJoint rep s l * g s l := by
  classical
  rw [← (S.phaseSpaceEquiv rep hrep).symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  have hp : S.probJoint rep s l = ∑ m : S.M, S.prob (rep s + ((Quotient.out l).1 + m.1)) := by
    conv_lhs => rw [← Quotient.out_eq l]; exact S.probJoint_mk rep s (Quotient.out l)
  rw [hp, Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  dsimp only [phaseSpaceEquiv, Equiv.coe_fn_symm_mk]
  rw [S.syndromeOf_rep_add_mem rep hrep s (Quotient.out l) m,
    S.logicalOf_rep_add_out rep hrep s l m, add_assoc]

/-- Marginal probability `Pr(s) = Z⊥(Quotient.out s)` of syndrome `s` (SI Sec. SII.C). -/
def probSyndrome (s : SyndromeSpace S.M) : ℝ := S.syndromeProbZ (Quotient.out s)
/-- Definitional expansion of `StabilizerQECSystem.probSyndrome`. -/
theorem probSyndrome_def : S.probSyndrome = fun s ↦ S.syndromeProbZ (Quotient.out s) := by rfl
/-- Evaluation of `StabilizerQECSystem.probSyndrome`. -/
@[simp, grind =] theorem probSyndrome_apply (s : SyndromeSpace S.M) :
    S.probSyndrome s = S.syndromeProbZ (Quotient.out s) := by rfl

/-- For any `η` with `S.syndromeOf η = s`, `S.probSyndrome s = S.syndromeProbZ η`. -/
theorem probSyndrome_eq_syndromeProbZ {η : PhaseSpace d n} {s : SyndromeSpace S.M}
    (hη : S.syndromeOf η = s) : S.probSyndrome s = S.syndromeProbZ η := by
  have hmem := S.syndromeOf_eq_iff.mp ((Quotient.out_eq s).trans hη.symm)
  rw [probSyndrome_apply, show Quotient.out s = η + (Quotient.out s - η) by abel]
  exact S.syndromeProbZ_add_mem_perp η hmem

/-- Syndrome marginalization `Pr(s) = ∑ l, Pr(s, l)` over logical classes (SI Sec. SII.C). -/
theorem probSyndrome_eq_sum_probJoint [Fintype (LogicalSpace S.M)]
    (rep : SyndromeSpace S.M → PhaseSpace d n) (hrep : ∀ s, S.syndromeOf (rep s) = s)
    (s : SyndromeSpace S.M) : S.probSyndrome s = ∑ l : LogicalSpace S.M, S.probJoint rep s l := by
  rw [S.probSyndrome_eq_syndromeProbZ (hrep s), S.syndromeProbZ_eq_sum_partitionZLogical]; rfl

/-- Nonnegativity `0 ≤ Pr(s)`. -/
theorem probSyndrome_nonneg (s : SyndromeSpace S.M) : 0 ≤ S.probSyndrome s :=
  S.syndromeProbZ_nonneg (Quotient.out s)

/-- Joint probability normalization `∑ s, ∑ l, Pr(s, l) = 1`. -/
theorem sum_probJoint [Fintype (LogicalSpace S.M)]
    (rep : SyndromeSpace S.M → PhaseSpace d n) (hrep : ∀ s, S.syndromeOf (rep s) = s) :
    ∑ s : SyndromeSpace S.M, ∑ l : LogicalSpace S.M, S.probJoint rep s l = 1 := by
  simpa only [mul_one, S.sum_prob] using
    (S.sum_phaseSpace_mul_eq_sum_probJoint rep hrep fun _ _ ↦ 1).symm

/-- Syndrome probability normalization `∑ s, Pr(s) = 1`. -/
theorem sum_probSyndrome : ∑ s : SyndromeSpace S.M, S.probSyndrome s = 1 := by
  let _ := S.finite_logical; let _ := Fintype.ofFinite (LogicalSpace S.M)
  simp_rw [S.probSyndrome_eq_sum_probJoint Quotient.out Quotient.out_eq]
  exact S.sum_probJoint Quotient.out Quotient.out_eq

/-- Joint-to-marginal domination `Pr(s, l) ≤ Pr(s)`. -/
theorem probJoint_le_probSyndrome (rep : SyndromeSpace S.M → PhaseSpace d n)
    (hrep : ∀ s, S.syndromeOf (rep s) = s) (s : SyndromeSpace S.M) (l : LogicalSpace S.M) :
    S.probJoint rep s l ≤ S.probSyndrome s := by
  let _ := S.finite_logical; let _ := Fintype.ofFinite (LogicalSpace S.M)
  rw [S.probSyndrome_eq_sum_probJoint rep hrep s]
  exact Finset.single_le_sum (fun l' _ ↦ S.probJoint_nonneg rep s l') (Finset.mem_univ l)

/-- Conditional probability `Pr(l | s) = Pr(s, l) / Pr(s)` (SI Eq. S47). -/
def probLogicalCond (rep : SyndromeSpace S.M → PhaseSpace d n)
    (l : LogicalSpace S.M) (s : SyndromeSpace S.M) : ℝ := S.probJoint rep s l / S.probSyndrome s
/-- Definitional expansion of `StabilizerQECSystem.probLogicalCond`. -/
theorem probLogicalCond_def (rep : SyndromeSpace S.M → PhaseSpace d n) :
    S.probLogicalCond rep = fun l s ↦ S.probJoint rep s l / S.probSyndrome s := by rfl
/-- Evaluation of `StabilizerQECSystem.probLogicalCond`. -/
@[simp, grind =] theorem probLogicalCond_apply (rep : SyndromeSpace S.M → PhaseSpace d n)
    (l : LogicalSpace S.M) (s : SyndromeSpace S.M) :
    S.probLogicalCond rep l s = S.probJoint rep s l / S.probSyndrome s := by rfl

/-- Unconditional product identity `Pr(s, l) = Pr(s) * Pr(l | s)`. -/
theorem probJoint_eq_probSyndrome_mul_probLogicalCond
    (rep : SyndromeSpace S.M → PhaseSpace d n) (hrep : ∀ s, S.syndromeOf (rep s) = s)
    (s : SyndromeSpace S.M) (l : LogicalSpace S.M) :
    S.probJoint rep s l = S.probSyndrome s * S.probLogicalCond rep l s := by
  by_cases hs : S.probSyndrome s = 0
  · rw [le_antisymm ((S.probJoint_le_probSyndrome rep hrep s l).trans_eq hs)
      (S.probJoint_nonneg rep s l), hs, zero_mul]
  · rw [probLogicalCond_apply, mul_div_cancel₀ _ hs]

/-- Nonnegativity `0 ≤ Pr(l | s)`. -/
theorem probLogicalCond_nonneg (rep : SyndromeSpace S.M → PhaseSpace d n)
    (l : LogicalSpace S.M) (s : SyndromeSpace S.M) : 0 ≤ S.probLogicalCond rep l s :=
  div_nonneg (S.probJoint_nonneg rep s l) (S.probSyndrome_nonneg s)

/-- Upper bound `Pr(l | s) ≤ 1`. -/
theorem probLogicalCond_le_one (rep : SyndromeSpace S.M → PhaseSpace d n)
    (hrep : ∀ s, S.syndromeOf (rep s) = s) (l : LogicalSpace S.M) (s : SyndromeSpace S.M) :
    S.probLogicalCond rep l s ≤ 1 :=
  div_le_one_of_le₀ (S.probJoint_le_probSyndrome rep hrep s l) (S.probSyndrome_nonneg s)

/-- Normalization `∑ l, Pr(l | s) = 1` whenever `0 < Pr(s)`. -/
theorem sum_probLogicalCond [Fintype (LogicalSpace S.M)]
    (rep : SyndromeSpace S.M → PhaseSpace d n) (hrep : ∀ s, S.syndromeOf (rep s) = s)
    {s : SyndromeSpace S.M} (hs : 0 < S.probSyndrome s) :
    ∑ l : LogicalSpace S.M, S.probLogicalCond rep l s = 1 := by
  simp_rw [probLogicalCond_apply, ← Finset.sum_div, ← S.probSyndrome_eq_sum_probJoint rep hrep s]
  exact div_self hs.ne'

/-- Marginal logical error probability `Pr(l) = ∑ s, Pr(s, l)` (SI Eq. S48). -/
def probLogicalMarginal (rep : SyndromeSpace S.M → PhaseSpace d n)
    (l : LogicalSpace S.M) : ℝ := ∑ s : SyndromeSpace S.M, S.probJoint rep s l
/-- Definitional expansion of `StabilizerQECSystem.probLogicalMarginal`. -/
theorem probLogicalMarginal_def (rep : SyndromeSpace S.M → PhaseSpace d n) :
    S.probLogicalMarginal rep = fun l ↦ ∑ s : SyndromeSpace S.M, S.probJoint rep s l := by rfl
/-- Evaluation of `StabilizerQECSystem.probLogicalMarginal`. -/
@[simp, grind =] theorem probLogicalMarginal_apply (rep : SyndromeSpace S.M → PhaseSpace d n)
    (l : LogicalSpace S.M) :
    S.probLogicalMarginal rep l = ∑ s : SyndromeSpace S.M, S.probJoint rep s l := by rfl

/-- Nonnegativity `0 ≤ Pr(l)`. -/
theorem probLogicalMarginal_nonneg (rep : SyndromeSpace S.M → PhaseSpace d n)
    (l : LogicalSpace S.M) : 0 ≤ S.probLogicalMarginal rep l :=
  Finset.sum_nonneg fun s _ ↦ S.probJoint_nonneg rep s l

/-- Normalization `∑ l, Pr(l) = 1`. -/
theorem sum_probLogicalMarginal [Fintype (LogicalSpace S.M)]
    (rep : SyndromeSpace S.M → PhaseSpace d n) (hrep : ∀ s, S.syndromeOf (rep s) = s) :
    ∑ l : LogicalSpace S.M, S.probLogicalMarginal rep l = 1 := by
  simp_rw [probLogicalMarginal_apply]; rw [Finset.sum_comm]; exact S.sum_probJoint rep hrep

/-- Existence of a maximum-likelihood logical class for each syndrome `s`. -/
theorem exists_max_probJoint (rep : SyndromeSpace S.M → PhaseSpace d n) (s : SyndromeSpace S.M) :
    ∃ l : LogicalSpace S.M,
      ∀ l' : LogicalSpace S.M, S.probJoint rep s l' ≤ S.probJoint rep s l := by
  let _ := S.finite_logical; let _ := Fintype.ofFinite (LogicalSpace S.M)
  obtain ⟨l, _, hl⟩ := Finset.exists_max_image _ (S.probJoint rep s) Finset.univ_nonempty
  exact ⟨l, fun l' ↦ hl l' (Finset.mem_univ l')⟩

/-- Maximum-likelihood decoder (MLD) maximizing `Pr(s, l)` given syndrome `s` (SI Sec. SII.C). -/
def mldDecoder (rep : SyndromeSpace S.M → PhaseSpace d n)
    (s : SyndromeSpace S.M) : LogicalSpace S.M := Classical.choose (S.exists_max_probJoint rep s)
/-- Definitional expansion of `StabilizerQECSystem.mldDecoder`. -/
theorem mldDecoder_def (rep : SyndromeSpace S.M → PhaseSpace d n) :
    S.mldDecoder rep = fun s ↦ Classical.choose (S.exists_max_probJoint rep s) := by rfl

/-- Optimality of `mldDecoder` on joint probabilities: `Pr(s, l) ≤ Pr(s, mldDecoder rep s)`. -/
theorem probJoint_le_mldDecoder (rep : SyndromeSpace S.M → PhaseSpace d n)
    (s : SyndromeSpace S.M) (l : LogicalSpace S.M) :
    S.probJoint rep s l ≤ S.probJoint rep s (S.mldDecoder rep s) :=
  Classical.choose_spec (S.exists_max_probJoint rep s) l

/-- Optimality of `mldDecoder` on conditional probabilities. -/
theorem probLogicalCond_le_mldDecoder (rep : SyndromeSpace S.M → PhaseSpace d n)
    (s : SyndromeSpace S.M) (l : LogicalSpace S.M) :
    S.probLogicalCond rep l s ≤ S.probLogicalCond rep (S.mldDecoder rep s) s :=
  div_le_div_of_nonneg_right (S.probJoint_le_mldDecoder rep s l) (S.probSyndrome_nonneg s)

/-- Canonical MLD syndrome section `mldRep` shifted so `l = 0` maximizes likelihood. -/
def mldRep (s : SyndromeSpace S.M) : PhaseSpace d n :=
  Quotient.out s + (Quotient.out (S.mldDecoder Quotient.out s)).1
/-- Definitional expansion of `StabilizerQECSystem.mldRep`. -/
theorem mldRep_def : S.mldRep = fun s : SyndromeSpace S.M ↦
    Quotient.out s + (Quotient.out (S.mldDecoder Quotient.out s)).1 := by rfl
/-- Evaluation of `StabilizerQECSystem.mldRep`. -/
@[grind =] theorem mldRep_apply (s : SyndromeSpace S.M) :
    S.mldRep s = Quotient.out s + (Quotient.out (S.mldDecoder Quotient.out s)).1 := by rfl

/-- `mldRep` is a valid syndrome section: `syndromeOf (mldRep s) = s`. -/
@[simp] theorem syndromeOf_mldRep (s : SyndromeSpace S.M) : S.syndromeOf (S.mldRep s) = s := by
  rw [mldRep_apply, S.syndromeOf_add_mem_perp _ (Quotient.out (S.mldDecoder Quotient.out s)).2]
  exact Quotient.out_eq s

private lemma probJoint_add_section (rep₁ rep₂ : SyndromeSpace S.M → PhaseSpace d n)
    (hrep₁ : ∀ s, S.syndromeOf (rep₁ s) = s) (hrep₂ : ∀ s, S.syndromeOf (rep₂ s) = s)
    (s : SyndromeSpace S.M) (l : LogicalSpace S.M) :
    S.probJoint rep₁ s l = S.probJoint rep₂ s (Submodule.Quotient.mk ⟨rep₁ s - rep₂ s,
      S.syndromeOf_eq_iff.mp (by rw [hrep₁, hrep₂])⟩ + l) := by
  refine Submodule.Quotient.induction_on _ l fun w ↦ ?_
  change S.probJoint rep₁ s _ = S.probJoint rep₂ s
    (Submodule.Quotient.mk ⟨rep₁ s - rep₂ s + w.1, _⟩)
  simp only [probJoint_apply, S.partitionZLogical_mk]; congr 1; abel

/-- Under `mldRep`, `l = 0` maximizes joint probability `Pr(s, l) ≤ Pr(s, 0)` (SI Sec. SII.C). -/
theorem probJoint_mldRep_le_zero (s : SyndromeSpace S.M) (l : LogicalSpace S.M) :
    S.probJoint S.mldRep s l ≤ S.probJoint S.mldRep s 0 := by
  have hsh := S.probJoint_add_section S.mldRep Quotient.out S.syndromeOf_mldRep Quotient.out_eq s
  have h0 : (Submodule.Quotient.mk ⟨S.mldRep s - Quotient.out s, S.syndromeOf_eq_iff.mp
      (by rw [S.syndromeOf_mldRep]; exact (Quotient.out_eq s).symm)⟩ :
      LogicalSpace S.M) = S.mldDecoder Quotient.out s := by
    rw [show (⟨S.mldRep s - Quotient.out s, S.syndromeOf_eq_iff.mp
        (by rw [S.syndromeOf_mldRep]; exact (Quotient.out_eq s).symm)⟩ :
        symplecticPerp S.M) = Quotient.out (S.mldDecoder Quotient.out s) from
      Subtype.ext (by simp [mldRep_apply])]
    exact Quotient.out_eq _
  rw [hsh l, hsh 0, add_zero, h0]; exact S.probJoint_le_mldDecoder Quotient.out s _

/-- Under `mldRep`, `l = 0` maximizes conditional likelihood `Pr(l | s) ≤ Pr(0 | s)`. -/
theorem probLogicalCond_mldRep_le_zero (s : SyndromeSpace S.M) (l : LogicalSpace S.M) :
    S.probLogicalCond S.mldRep l s ≤ S.probLogicalCond S.mldRep 0 s :=
  div_le_div_of_nonneg_right (S.probJoint_mldRep_le_zero s l) (S.probSyndrome_nonneg s)

/-- MLD success probability `Pr(MLD success) = Pr(l = 0) = ∑ s, Pr(s, 0)` (SI Eq. S49). -/
def mldSuccessProb : ℝ := ∑ s : SyndromeSpace S.M, S.probJoint S.mldRep s 0
/-- Definitional expansion of `StabilizerQECSystem.mldSuccessProb`. -/
theorem mldSuccessProb_def :
    S.mldSuccessProb = ∑ s : SyndromeSpace S.M, S.probJoint S.mldRep s 0 := by rfl
/-- `mldSuccessProb` equals `probLogicalMarginal mldRep 0` (SI Eq. S49). -/
theorem mldSuccessProb_eq_probLogicalMarginal :
    S.mldSuccessProb = S.probLogicalMarginal S.mldRep 0 := by
  rw [mldSuccessProb_def, probLogicalMarginal_apply]

/-- `mldSuccessProb` equals `∑ s, Pr(s, mldDecoder rep s)` for every syndrome section `rep`. -/
theorem mldSuccessProb_eq_sum_mldDecoder (rep : SyndromeSpace S.M → PhaseSpace d n)
    (hrep : ∀ s, S.syndromeOf (rep s) = s) :
    S.mldSuccessProb = ∑ s : SyndromeSpace S.M, S.probJoint rep s (S.mldDecoder rep s) := by
  rw [mldSuccessProb_def]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  let δ : LogicalSpace S.M := Submodule.Quotient.mk ⟨S.mldRep s - rep s,
    S.syndromeOf_eq_iff.mp (by rw [S.syndromeOf_mldRep, hrep])⟩
  have hδ := S.probJoint_add_section S.mldRep rep S.syndromeOf_mldRep hrep s
  refine le_antisymm (by rw [hδ 0]; exact S.probJoint_le_mldDecoder rep s _) ?_
  have hsub := hδ (S.mldDecoder rep s - δ); rw [add_sub_cancel] at hsub
  rw [← hsub]; exact S.probJoint_mldRep_le_zero s _

/-- Optimality of MLD among all decoders `gHat : SyndromeSpace S.M → LogicalSpace S.M`. -/
theorem decoder_success_le_mldSuccessProb (rep : SyndromeSpace S.M → PhaseSpace d n)
    (hrep : ∀ s, S.syndromeOf (rep s) = s) (gHat : SyndromeSpace S.M → LogicalSpace S.M) :
    ∑ s : SyndromeSpace S.M, S.probJoint rep s (gHat s) ≤ S.mldSuccessProb := by
  rw [S.mldSuccessProb_eq_sum_mldDecoder rep hrep]
  exact Finset.sum_le_sum fun s _ ↦ S.probJoint_le_mldDecoder rep s (gHat s)

/-- Strict positivity `0 < S.mldSuccessProb`. -/
theorem mldSuccessProb_pos : 0 < S.mldSuccessProb := by
  let _ := S.finite_logical; let _ := Fintype.ofFinite (LogicalSpace S.M)
  have hc : (0 : ℝ) < Fintype.card (LogicalSpace S.M) := Nat.cast_pos.mpr Fintype.card_pos
  refine lt_of_lt_of_le (inv_pos.mpr hc) ((inv_le_iff_one_le_mul₀' hc).mpr ?_)
  calc (1 : ℝ) = ∑ s, ∑ l : LogicalSpace S.M, S.probJoint S.mldRep s l :=
        (S.sum_probJoint S.mldRep S.syndromeOf_mldRep).symm
    _ ≤ ∑ s, ∑ _ : LogicalSpace S.M, S.probJoint S.mldRep s 0 :=
        Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun l _ ↦ S.probJoint_mldRep_le_zero s l
    _ = (Fintype.card (LogicalSpace S.M) : ℝ) * S.mldSuccessProb := by
        simp [mldSuccessProb_def, Finset.mul_sum]

/-- Upper bound `S.mldSuccessProb ≤ 1`. -/
theorem mldSuccessProb_le_one : S.mldSuccessProb ≤ 1 := by
  rw [mldSuccessProb_def, ← S.sum_probSyndrome]
  exact Finset.sum_le_sum fun s _ ↦ S.probJoint_le_probSyndrome S.mldRep S.syndromeOf_mldRep s 0

end Distributions

/-! ### Section 2: `condEntropyRVReal` Bridge, Lemma 2 (`eq:main`), and Free Energy Cost -/

section ConditionalEntropyBridge

variable {d n : ℕ} [Fact d.Prime] (S : StabilizerQECSystem d n)

/-- Canonical discrete error probability measure `∑ η, Pr(η) • δ_η` on `PhaseSpace d n`. -/
def errorMeasure : Measure (PhaseSpace d n) :=
  ∑ η : PhaseSpace d n, ENNReal.ofReal (S.prob η) • Measure.dirac η
/-- Definitional expansion of `StabilizerQECSystem.errorMeasure`. -/
theorem errorMeasure_def :
    S.errorMeasure = ∑ η : PhaseSpace d n, ENNReal.ofReal (S.prob η) • Measure.dirac η := by rfl

/-- Evaluation of `S.errorMeasure` on any set `A : Set (PhaseSpace d n)`. -/
theorem errorMeasure_apply (A : Set (PhaseSpace d n)) :
    S.errorMeasure A =
      ∑ η : PhaseSpace d n, A.indicator (fun x ↦ ENNReal.ofReal (S.prob x)) η := by
  classical
  rw [errorMeasure_def, sum_apply]; refine Finset.sum_congr rfl fun η _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (Set.toFinite A).measurableSet]
  by_cases hη : η ∈ A <;> simp [hη]

/-- Singleton evaluation `(S.errorMeasure {η₀}) = ENNReal.ofReal (S.prob η₀)`. -/
@[simp] theorem errorMeasure_apply_singleton (η₀ : PhaseSpace d n) :
    S.errorMeasure {η₀} = ENNReal.ofReal (S.prob η₀) := by
  rw [errorMeasure_apply, Finset.sum_eq_single η₀] <;> simp_all

/-- `S.errorMeasure` is a probability measure on `PhaseSpace d n`. -/
theorem isProbabilityMeasure_errorMeasure : IsProbabilityMeasure S.errorMeasure := by
  refine ⟨?_⟩; rw [S.errorMeasure_apply]
  simp only [Set.indicator_univ, ← ENNReal.ofReal_sum_of_nonneg fun η _ ↦ S.prob_nonneg η,
    S.sum_prob, ENNReal.ofReal_one]

/-- Real measure `S.errorMeasure.real A` equals `∑ η, A.indicator S.prob η`. -/
theorem errorMeasure_real_apply (A : Set (PhaseSpace d n)) :
    S.errorMeasure.real A = ∑ η : PhaseSpace d n, A.indicator S.prob η := by
  classical
  rw [Measure.real, S.errorMeasure_apply, ENNReal.toReal_sum fun η _ ↦ by
    by_cases hη : η ∈ A <;> simp [hη, ENNReal.ofReal_ne_top]]
  exact Finset.sum_congr rfl fun η _ ↦ by
    by_cases hη : η ∈ A <;> simp [hη, ENNReal.toReal_ofReal (S.prob_nonneg η)]

private lemma measurable_of_phaseSpace {α : Type*} [MeasurableSpace α] (f : PhaseSpace d n → α) :
    Measurable f := fun s _ ↦ (Set.toFinite (f ⁻¹' s)).measurableSet

private lemma errorMeasure_real_preimage [Fintype (LogicalSpace S.M)]
    (rep : SyndromeSpace S.M → PhaseSpace d n) (hrep : ∀ s, S.syndromeOf (rep s) = s)
    (A : Set (PhaseSpace d n)) (g : SyndromeSpace S.M → LogicalSpace S.M → ℝ)
    (hA : ∀ η, A.indicator S.prob η =
      S.prob η * g (S.syndromeOf η) (S.logicalOf rep hrep η)) :
    S.errorMeasure.real A = ∑ s, ∑ l, S.probJoint rep s l * g s l := by
  rw [S.errorMeasure_real_apply]; simp_rw [hA]
  exact S.sum_phaseSpace_mul_eq_sum_probJoint rep hrep g

private lemma errorMeasure_map_real_singleton
    [MeasurableSpace (LogicalSpace S.M)] [MeasurableSingletonClass (LogicalSpace S.M)]
    [MeasurableSpace (SyndromeSpace S.M)] [MeasurableSingletonClass (SyndromeSpace S.M)]
    (rep : SyndromeSpace S.M → PhaseSpace d n) (hrep : ∀ s, S.syndromeOf (rep s) = s)
    (s : SyndromeSpace S.M) (l : LogicalSpace S.M) :
    (S.errorMeasure.map (fun η ↦ (S.logicalOf rep hrep η, S.syndromeOf η))).real {(l, s)} =
      S.probJoint rep s l := by
  classical
  let _ := S.finite_logical; let _ := Fintype.ofFinite (LogicalSpace S.M)
  rw [Measure.real, Measure.map_apply ((measurable_of_phaseSpace _).prodMk
      (measurable_of_phaseSpace _)) (measurableSet_singleton _), ← Measure.real,
    S.errorMeasure_real_preimage rep hrep _ (fun s' l' ↦ if s' = s ∧ l' = l then 1 else 0)
      fun η ↦ by simp [Set.indicator_apply, and_comm], Finset.sum_eq_single s
      (fun s' _ hs' ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hs']) (by simp),
    Finset.sum_eq_single l (fun l' _ hl' ↦ by simp [hl']) (by simp)]; simp

private lemma errorMeasure_map_snd_real_singleton
    [MeasurableSpace (LogicalSpace S.M)]
    [MeasurableSpace (SyndromeSpace S.M)] [MeasurableSingletonClass (SyndromeSpace S.M)]
    (rep : SyndromeSpace S.M → PhaseSpace d n) (hrep : ∀ s, S.syndromeOf (rep s) = s)
    (s : SyndromeSpace S.M) :
    (S.errorMeasure.map (fun η ↦ (S.logicalOf rep hrep η, S.syndromeOf η))).snd.real {s} =
      S.probSyndrome s := by
  classical
  let _ := S.finite_logical; let _ := Fintype.ofFinite (LogicalSpace S.M)
  rw [Measure.snd_map_prodMk (measurable_of_phaseSpace _) (measurable_of_phaseSpace _),
    Measure.real, Measure.map_apply (measurable_of_phaseSpace _) (measurableSet_singleton _),
    ← Measure.real, S.errorMeasure_real_preimage rep hrep _ (fun s' _ ↦ if s' = s then 1 else 0)
      fun η ↦ by simp [Set.indicator_apply], Finset.sum_eq_single s
      (fun s' _ hs' ↦ by simp [hs']) (by simp)]
  simp only [ite_true, mul_one]; exact (S.probSyndrome_eq_sum_probJoint rep hrep s).symm

/-- **SI Eq. (S50)**: `condEntropyRVReal (logicalOf rep hrep) syndromeOf errorMeasure` equals
`-∑ s, ∑ l, Pr(s, l) log Pr(l | s)`. -/
theorem condEntropyRVReal_eq_neg_sum_probJoint_log [Fintype (LogicalSpace S.M)]
    [MeasurableSpace (LogicalSpace S.M)] [MeasurableSingletonClass (LogicalSpace S.M)]
    [MeasurableSpace (SyndromeSpace S.M)] [MeasurableSingletonClass (SyndromeSpace S.M)]
    (rep : SyndromeSpace S.M → PhaseSpace d n) (hrep : ∀ s, S.syndromeOf (rep s) = s) :
    InformationTheory.condEntropyRVReal (S.logicalOf rep hrep) S.syndromeOf S.errorMeasure =
      -∑ s : SyndromeSpace S.M, ∑ l : LogicalSpace S.M,
        S.probJoint rep s l * Real.log (S.probLogicalCond rep l s) := by
  rw [InformationTheory.condEntropyRVReal_def, InformationTheory.condEntropyReal_def,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [S.errorMeasure_map_real_singleton rep hrep s l,
    S.errorMeasure_map_snd_real_singleton rep hrep s]
  by_cases hj : S.probJoint rep s l = 0
  · rw [probJoint_apply] at hj; simp [hj]
  · have hj_pos := lt_of_le_of_ne (S.probJoint_nonneg rep s l) (Ne.symm hj)
    have hs_pos := lt_of_lt_of_le hj_pos (S.probJoint_le_probSyndrome rep hrep s l)
    rw [probLogicalCond_apply, Real.log_div hs_pos.ne' hj_pos.ne',
      Real.log_div hj_pos.ne' hs_pos.ne']; ring

/-- **SI Eq. (S50)–(S51)**: syndrome-averaged conditional entropy form
`H(L | S) = ∑ s, Pr(s) * (-∑ l, Pr(l | s) log Pr(l | s))`. -/
theorem condEntropyRVReal_eq_sum_probSyndrome_mul_cond [Fintype (LogicalSpace S.M)]
    [MeasurableSpace (LogicalSpace S.M)] [MeasurableSingletonClass (LogicalSpace S.M)]
    [MeasurableSpace (SyndromeSpace S.M)] [MeasurableSingletonClass (SyndromeSpace S.M)]
    (rep : SyndromeSpace S.M → PhaseSpace d n) (hrep : ∀ s, S.syndromeOf (rep s) = s) :
    InformationTheory.condEntropyRVReal (S.logicalOf rep hrep) S.syndromeOf S.errorMeasure =
      ∑ s : SyndromeSpace S.M, S.probSyndrome s *
        (-∑ l : LogicalSpace S.M,
          S.probLogicalCond rep l s * Real.log (S.probLogicalCond rep l s)) := by
  rw [S.condEntropyRVReal_eq_neg_sum_probJoint_log rep hrep, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun s _ ↦ by
    simp_rw [S.probJoint_eq_probSyndrome_mul_probLogicalCond rep hrep s, mul_assoc,
      ← Finset.mul_sum, mul_neg]

/-- **Lemma 2 / SI Eq. (S52)**: AQEC relative entropy equals the Shannon conditional entropy
`H(L | S)` under `S.errorMeasure`. -/
theorem aqecRelativeEntropy_eq_condEntropyRVReal [Fintype (LogicalSpace S.M)]
    [MeasurableSpace (LogicalSpace S.M)] [MeasurableSingletonClass (LogicalSpace S.M)]
    [MeasurableSpace (SyndromeSpace S.M)] [MeasurableSingletonClass (SyndromeSpace S.M)]
    (rep : SyndromeSpace S.M → PhaseSpace d n) (hrep : ∀ s, S.syndromeOf (rep s) = s) :
    S.toQECSystem.aqecRelativeEntropy =
      InformationTheory.condEntropyRVReal (S.logicalOf rep hrep) S.syndromeOf S.errorMeasure := by
  rw [S.aqecRelativeEntropy_eq_sum_prob_mul_log_div, InformationTheory.condEntropyRVReal_def,
    InformationTheory.condEntropyReal_def]
  simp_rw [show ∀ η : PhaseSpace d n, S.prob η * Real.log (S.syndromeProbZ η / S.partitionZ η) =
      S.prob η * Real.log (S.probSyndrome (S.syndromeOf η) /
        S.probJoint rep (S.syndromeOf η) (S.logicalOf rep hrep η)) from fun η ↦ by
    rw [S.probSyndrome_eq_syndromeProbZ rfl]; congr 3
    rw [probJoint_apply, logicalOf_apply, S.partitionZLogical_mk, add_sub_cancel],
    S.sum_phaseSpace_mul_eq_sum_probJoint rep hrep
      fun s l ↦ Real.log (S.probSyndrome s / S.probJoint rep s l)]
  exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun l _ ↦ by
    rw [S.errorMeasure_map_real_singleton rep hrep s l,
      S.errorMeasure_map_snd_real_singleton rep hrep s]

/-- **Lemma 2 / SI Eq. (S52)**: `S(Λ + B ‖ Λ) = -∑ s, ∑ l, Pr(s, l) log Pr(l | s)`. -/
theorem aqecRelativeEntropy_eq_neg_sum_probJoint_log [Fintype (LogicalSpace S.M)]
    (rep : SyndromeSpace S.M → PhaseSpace d n) (hrep : ∀ s, S.syndromeOf (rep s) = s) :
    S.toQECSystem.aqecRelativeEntropy = -∑ s : SyndromeSpace S.M, ∑ l : LogicalSpace S.M,
      S.probJoint rep s l * Real.log (S.probLogicalCond rep l s) := by
  let _ : MeasurableSpace (LogicalSpace S.M) := ⊤
  let _ : MeasurableSingletonClass (LogicalSpace S.M) := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace (SyndromeSpace S.M) := ⊤
  let _ : MeasurableSingletonClass (SyndromeSpace S.M) := ⟨fun _ ↦ trivial⟩
  rw [S.aqecRelativeEntropy_eq_condEntropyRVReal rep hrep,
    S.condEntropyRVReal_eq_neg_sum_probJoint_log rep hrep]

/-- Syndrome-averaged form of Lemma 2 / SI Eqs. (S50)–(S52). -/
theorem aqecRelativeEntropy_eq_sum_probSyndrome_mul_cond [Fintype (LogicalSpace S.M)]
    (rep : SyndromeSpace S.M → PhaseSpace d n) (hrep : ∀ s, S.syndromeOf (rep s) = s) :
    S.toQECSystem.aqecRelativeEntropy = ∑ s : SyndromeSpace S.M, S.probSyndrome s *
      (-∑ l : LogicalSpace S.M,
        S.probLogicalCond rep l s * Real.log (S.probLogicalCond rep l s)) := by
  rw [S.aqecRelativeEntropy_eq_neg_sum_probJoint_log rep hrep, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun s _ ↦ by
    simp_rw [S.probJoint_eq_probSyndrome_mul_probLogicalCond rep hrep s, mul_assoc,
      ← Finset.mul_sum, mul_neg]

/-- Free-energy cost `Δ(η, l) = -log(Z(η + l) / Z(η))` (Main Text Eq. 8, SI Eq. S61). -/
def freeEnergyCost (η : PhaseSpace d n) (l : LogicalSpace S.M) : ℝ :=
  -Real.log (S.partitionZLogical η l / S.partitionZ η)
/-- Definitional expansion of `StabilizerQECSystem.freeEnergyCost`. -/
theorem freeEnergyCost_def (η : PhaseSpace d n) : S.freeEnergyCost η =
    fun l : LogicalSpace S.M ↦ -Real.log (S.partitionZLogical η l / S.partitionZ η) := by rfl
/-- Evaluation of `StabilizerQECSystem.freeEnergyCost`. -/
@[grind =] theorem freeEnergyCost_apply (η : PhaseSpace d n) (l : LogicalSpace S.M) :
    S.freeEnergyCost η l = -Real.log (S.partitionZLogical η l / S.partitionZ η) := by rfl

/-- The trivial logical class incurs zero free-energy cost: `Δ(η, 0) = 0` (SI Eq. S61). -/
@[simp] theorem freeEnergyCost_zero (η : PhaseSpace d n) : S.freeEnergyCost η 0 = 0 := by
  rw [freeEnergyCost_apply, S.partitionZLogical_zero]
  by_cases hZ : S.partitionZ η = 0 <;> simp [hZ]

/-- Zero-guarded domain-wall Boltzmann weight `exp(-Δ(η, l))` (`0` when `Z(η + l) = 0`). -/
def logicalBoltzmannRatio (η : PhaseSpace d n) (l : LogicalSpace S.M) : ℝ :=
  if S.partitionZLogical η l = 0 then 0 else Real.exp (-S.freeEnergyCost η l)
/-- Definitional expansion of `StabilizerQECSystem.logicalBoltzmannRatio`. -/
theorem logicalBoltzmannRatio_def (η : PhaseSpace d n) : S.logicalBoltzmannRatio η =
    fun l : LogicalSpace S.M ↦
      if S.partitionZLogical η l = 0 then 0 else Real.exp (-S.freeEnergyCost η l) := by rfl
/-- Evaluation of `StabilizerQECSystem.logicalBoltzmannRatio`. -/
@[simp, grind =] theorem logicalBoltzmannRatio_apply (η : PhaseSpace d n) (l : LogicalSpace S.M) :
    S.logicalBoltzmannRatio η l =
      if S.partitionZLogical η l = 0 then 0 else Real.exp (-S.freeEnergyCost η l) := by rfl

/-- Nonnegativity `0 ≤ logicalBoltzmannRatio η l`. -/
theorem logicalBoltzmannRatio_nonneg (η : PhaseSpace d n) (l : LogicalSpace S.M) :
    0 ≤ S.logicalBoltzmannRatio η l := by
  rw [logicalBoltzmannRatio_apply]; split_ifs <;> [exact le_rfl; exact (Real.exp_pos _).le]

/-- When `0 < Z(η)`, `logicalBoltzmannRatio η l = Z(η + l) / Z(η)` unconditionally. -/
theorem logicalBoltzmannRatio_eq_div {η : PhaseSpace d n} (hZ : 0 < S.partitionZ η)
    (l : LogicalSpace S.M) :
    S.logicalBoltzmannRatio η l = S.partitionZLogical η l / S.partitionZ η := by
  rw [logicalBoltzmannRatio_apply, freeEnergyCost_apply, neg_neg]
  by_cases hl : S.partitionZLogical η l = 0
  · simp [hl]
  · have hlt := lt_of_le_of_ne (S.partitionZLogical_nonneg η l) (Ne.symm hl)
    simp [hl, Real.exp_log (div_pos hlt hZ)]

/-- When `0 < Z(η)` and `0 < Z(η + l)`, `logicalBoltzmannRatio η l = Real.exp (-Δ(η, l))`. -/
theorem logicalBoltzmannRatio_eq_exp {η : PhaseSpace d n} {l : LogicalSpace S.M}
    (_hZ : 0 < S.partitionZ η) (hl : 0 < S.partitionZLogical η l) :
    S.logicalBoltzmannRatio η l = Real.exp (-S.freeEnergyCost η l) := by
  rw [logicalBoltzmannRatio_apply, ite_eq_right_iff.mpr fun h ↦ (hl.ne' h).elim]

/-- **Lemma 2 (`eq:main`, SI Eq. S65, zero-guarded form)**:
`S(Λ + B ‖ Λ) = ∑ η, Pr(η) log (∑ l, logicalBoltzmannRatio η l)`. -/
theorem aqecRelativeEntropy_eq_sum_prob_mul_log_sum_logicalBoltzmannRatio
    [Fintype (LogicalSpace S.M)] : S.toQECSystem.aqecRelativeEntropy = ∑ η : PhaseSpace d n,
      S.prob η * Real.log (∑ l : LogicalSpace S.M, S.logicalBoltzmannRatio η l) := by
  rw [S.aqecRelativeEntropy_eq_sum_prob_mul_log_div]; refine Finset.sum_congr rfl fun η _ ↦ ?_
  by_cases hp : S.prob η = 0
  · simp [hp]
  · have hlt := lt_of_le_of_ne (S.prob_nonneg η) (Ne.symm hp)
    have hZ := lt_of_lt_of_le hlt (S.prob_le_partitionZ η)
    simp_rw [S.logicalBoltzmannRatio_eq_div hZ, ← Finset.sum_div,
      ← S.syndromeProbZ_eq_sum_partitionZLogical]

/-- **Lemma 2 (`eq:main`, SI Eq. S65, positive coset on support)**:
`S(Λ + B ‖ Λ) = ∑ η, Pr(η) log (∑ l, exp(-Δ(η, l)))`. -/
theorem aqecRelativeEntropy_eq_sum_prob_mul_log_sum_exp_of_prob_pos [Fintype (LogicalSpace S.M)]
    (hpos : ∀ η : PhaseSpace d n,
      0 < S.prob η → ∀ l : LogicalSpace S.M, 0 < S.partitionZLogical η l) :
    S.toQECSystem.aqecRelativeEntropy = ∑ η : PhaseSpace d n,
      S.prob η * Real.log (∑ l : LogicalSpace S.M, Real.exp (-S.freeEnergyCost η l)) := by
  rw [S.aqecRelativeEntropy_eq_sum_prob_mul_log_sum_logicalBoltzmannRatio]
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  by_cases hp : S.prob η = 0
  · simp [hp]
  · have hp_pos := lt_of_le_of_ne (S.prob_nonneg η) (Ne.symm hp)
    congr 2; exact Finset.sum_congr rfl fun l _ ↦ S.logicalBoltzmannRatio_eq_exp
      (lt_of_lt_of_le hp_pos (S.prob_le_partitionZ η)) (hpos η hp_pos l)

/-- **Lemma 2 (`eq:main`, SI Eq. S65)**: when `∀ η l, 0 < Z(η + l)`,
`S(Λ + B ‖ Λ) = ∑ η, Pr(η) log (∑ l, exp(-Δ(η, l)))`. -/
theorem aqecRelativeEntropy_eq_sum_prob_mul_log_sum_exp_freeEnergyCost
    [Fintype (LogicalSpace S.M)]
    (hpos : ∀ η : PhaseSpace d n, ∀ l : LogicalSpace S.M, 0 < S.partitionZLogical η l) :
    S.toQECSystem.aqecRelativeEntropy = ∑ η : PhaseSpace d n,
      S.prob η * Real.log (∑ l : LogicalSpace S.M, Real.exp (-S.freeEnergyCost η l)) :=
  S.aqecRelativeEntropy_eq_sum_prob_mul_log_sum_exp_of_prob_pos fun η _ l ↦ hpos η l

end ConditionalEntropyBridge

end StabilizerQECSystem

/-! ### Section 3: SM Symplectic Fourier Coupling Expansion (SI Eqs. S57–S60) -/

section SymplecticFourier

/-- Single-qudit symplectic inner product `v_p * u_q - v_q * u_p` on `ZMod d × ZMod d`. -/
def singleSymp {d : ℕ} (v u : ZMod d × ZMod d) : ZMod d := v.1 * u.2 - v.2 * u.1
/-- Definitional expansion of `singleSymp`. -/
theorem singleSymp_def {d : ℕ} (v u : ZMod d × ZMod d) :
    singleSymp v u = v.1 * u.2 - v.2 * u.1 := by rfl
/-- Evaluation of `singleSymp`. -/
@[simp, grind =] theorem singleSymp_apply {d : ℕ} (v u : ZMod d × ZMod d) :
    singleSymp v u = v.1 * u.2 - v.2 * u.1 := by rfl

/-- Region-restricted symplectic inner product `∑ i : α, singleSymp (v i) (u i)`. -/
def regionSymp {d : ℕ} {α : Type*} [Fintype α] (v u : α → ZMod d × ZMod d) : ZMod d :=
  ∑ i : α, singleSymp (v i) (u i)
/-- Definitional expansion of `regionSymp`. -/
theorem regionSymp_def {d : ℕ} {α : Type*} [Fintype α] (v u : α → ZMod d × ZMod d) :
    regionSymp v u = ∑ i : α, singleSymp (v i) (u i) := by rfl
/-- Evaluation of `regionSymp`. -/
@[simp, grind =] theorem regionSymp_apply {d : ℕ} {α : Type*} [Fintype α]
    (v u : α → ZMod d × ZMod d) : regionSymp v u = ∑ i : α, singleSymp (v i) (u i) := by rfl

private lemma regionSymp_add_left {d : ℕ} {α : Type*} [Fintype α]
    (v₁ v₂ u : α → ZMod d × ZMod d) :
    regionSymp (v₁ + v₂) u = regionSymp v₁ u + regionSymp v₂ u := by
  simp only [regionSymp_apply, singleSymp_apply, Pi.add_apply, Prod.fst_add, Prod.snd_add,
    ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma regionSymp_sub_right {d : ℕ} {α : Type*} [Fintype α]
    (v u₁ u₂ : α → ZMod d × ZMod d) :
    regionSymp v (u₁ - u₂) = regionSymp v u₁ - regionSymp v u₂ := by
  simp only [regionSymp_apply, singleSymp_apply, Pi.sub_apply, Prod.fst_sub, Prod.snd_sub,
    ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum_rootOfUnity_regionSymp {d : ℕ} [Fact d.Prime] {α : Type*} [Fintype α]
    [DecidableEq α] (x : α → ZMod d × ZMod d) :
    ∑ v : α → ZMod d × ZMod d, WeylHeisenberg.rootOfUnity (regionSymp v x) =
      if x = 0 then (d : ℂ) ^ (2 * Fintype.card α) else 0 := by
  classical
  by_cases hx : x = 0
  · subst hx; simp only [show ∀ v : α → ZMod d × ZMod d, regionSymp v 0 = 0 from fun _ ↦ by simp,
      WeylHeisenberg.rootOfUnity_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_prod, ZMod.card d, nsmul_eq_mul, mul_one, ↓reduceIte, Nat.cast_pow, ← sq,
      ← pow_mul, mul_comm 2 (Fintype.card α)]
  · obtain ⟨i₀, hi₀⟩ : ∃ i : α, x i ≠ 0 := not_forall.mp (mt funext hx)
    let v₀ : α → ZMod d × ZMod d := Pi.single i₀ (if (x i₀).2 ≠ 0 then (1, 0) else (0, 1))
    have hsymp_ne : regionSymp v₀ x ≠ 0 := by
      rw [regionSymp_apply, Finset.sum_eq_single i₀ (fun j _ hj ↦ by simp [v₀, hj]) (by simp)]
      dsimp only [v₀]; rw [Pi.single_eq_same]; split_ifs with h2
      · simp [h2]
      · simpa [h2] using fun h1 ↦ hi₀ (Prod.ext h1 (not_not.mp h2))
    have hshift : WeylHeisenberg.rootOfUnity (regionSymp v₀ x) *
        ∑ v : α → ZMod d × ZMod d, WeylHeisenberg.rootOfUnity (regionSymp v x) =
        ∑ v : α → ZMod d × ZMod d, WeylHeisenberg.rootOfUnity (regionSymp v x) := by
      rw [Finset.mul_sum]; refine (Finset.sum_congr rfl fun v _ ↦ ?_).trans
        (Fintype.sum_equiv (Equiv.addLeft v₀) _ _ fun _ ↦ rfl)
      rw [← WeylHeisenberg.rootOfUnity_add, ← regionSymp_add_left]; rfl
    rw [ite_eq_right_iff.mpr fun h ↦ (hx h).elim]
    exact (mul_eq_zero.mp (by linear_combination hshift :
      (WeylHeisenberg.rootOfUnity (regionSymp v₀ x) - 1) * _ = 0)).resolve_left
      (sub_ne_zero.mpr (mt (WeylHeisenberg.rootOfUnity_eq_one_iff _).mp hsymp_ne))

private lemma sum_fourier_regionSymp {d : ℕ} [Fact d.Prime] {α : Type*} [Fintype α]
    [DecidableEq α] (f : (α → ZMod d × ZMod d) → ℂ) (w : α → ZMod d × ZMod d) :
    ∑ v : α → ZMod d × ZMod d, (((d : ℂ) ^ (2 * Fintype.card α))⁻¹ *
      ∑ u : α → ZMod d × ZMod d, WeylHeisenberg.rootOfUnity (-regionSymp v u) * f u) *
        WeylHeisenberg.rootOfUnity (regionSymp v w) = f w := by
  have hd : (d : ℂ) ^ (2 * Fintype.card α) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : d.Prime).ne_zero)
  simp_rw [show ∀ v : α → ZMod d × ZMod d, (((d : ℂ) ^ (2 * Fintype.card α))⁻¹ *
      ∑ u : α → ZMod d × ZMod d, WeylHeisenberg.rootOfUnity (-regionSymp v u) * f u) *
        WeylHeisenberg.rootOfUnity (regionSymp v w) = ((d : ℂ) ^ (2 * Fintype.card α))⁻¹ *
      ∑ u : α → ZMod d × ZMod d, WeylHeisenberg.rootOfUnity (regionSymp v (w - u)) * f u from
    fun v ↦ by
      rw [mul_assoc, Finset.sum_mul]; refine congrArg _ (Finset.sum_congr rfl fun u _ ↦ ?_)
      rw [regionSymp_sub_right, sub_eq_add_neg, add_comm (regionSymp v w),
        WeylHeisenberg.rootOfUnity_add]; ring]
  rw [← Finset.mul_sum, Finset.sum_comm]; simp_rw [← Finset.sum_mul, sum_rootOfUnity_regionSymp]
  rw [Finset.sum_eq_single w] <;> simp_all [sub_eq_zero, eq_comm]

/-- Locally correlated region symplectic Fourier coupling `J_R(v_R)` (SI Eq. S60). -/
def regionFourierJ {d n : ℕ} [NeZero d] {ι : Type*} (reg : ι → Finset (Fin n))
    (pReg : ∀ a : ι, (reg a → ZMod d × ZMod d) → ℝ) (a : ι)
    (vR : reg a → ZMod d × ZMod d) : ℂ :=
  ((d : ℂ) ^ (2 * (reg a).card))⁻¹ * ∑ uR : reg a → ZMod d × ZMod d,
    WeylHeisenberg.rootOfUnity (-regionSymp vR uR) * (Real.log (pReg a uR) : ℂ)
/-- Definitional expansion of `regionFourierJ`. -/
theorem regionFourierJ_def {d n : ℕ} [NeZero d] {ι : Type*} (reg : ι → Finset (Fin n))
    (pReg : ∀ a : ι, (reg a → ZMod d × ZMod d) → ℝ) (a : ι) : regionFourierJ reg pReg a =
    fun vR ↦ ((d : ℂ) ^ (2 * (reg a).card))⁻¹ * ∑ uR : reg a → ZMod d × ZMod d,
      WeylHeisenberg.rootOfUnity (-regionSymp vR uR) * (Real.log (pReg a uR) : ℂ) := by rfl
/-- Evaluation of `regionFourierJ`. -/
@[simp, grind =] theorem regionFourierJ_apply {d n : ℕ} [NeZero d] {ι : Type*}
    (reg : ι → Finset (Fin n)) (pReg : ∀ a : ι, (reg a → ZMod d × ZMod d) → ℝ) (a : ι)
    (vR : reg a → ZMod d × ZMod d) : regionFourierJ reg pReg a vR =
    ((d : ℂ) ^ (2 * (reg a).card))⁻¹ * ∑ uR : reg a → ZMod d × ZMod d,
      WeylHeisenberg.rootOfUnity (-regionSymp vR uR) * (Real.log (pReg a uR) : ℂ) := by rfl

/-- Single-qudit symplectic Fourier coupling `J_i(v_i)` (SI Eq. S58). -/
def singleQuditFourierJ {d n : ℕ} [NeZero d] (pSingle : Fin n → (ZMod d × ZMod d) → ℝ)
    (i : Fin n) (v : ZMod d × ZMod d) : ℂ :=
  ((d : ℂ) ^ 2)⁻¹ * ∑ u : ZMod d × ZMod d,
    WeylHeisenberg.rootOfUnity (-singleSymp v u) * (Real.log (pSingle i u) : ℂ)
/-- Definitional expansion of `singleQuditFourierJ`. -/
theorem singleQuditFourierJ_def {d n : ℕ} [NeZero d] (pSingle : Fin n → (ZMod d × ZMod d) → ℝ)
    (i : Fin n) : singleQuditFourierJ pSingle i = fun v ↦ ((d : ℂ) ^ 2)⁻¹ *
      ∑ u : ZMod d × ZMod d,
        WeylHeisenberg.rootOfUnity (-singleSymp v u) * (Real.log (pSingle i u) : ℂ) := by rfl
/-- Evaluation of `singleQuditFourierJ`. -/
@[simp, grind =] theorem singleQuditFourierJ_apply {d n : ℕ} [NeZero d]
    (pSingle : Fin n → (ZMod d × ZMod d) → ℝ) (i : Fin n) (v : ZMod d × ZMod d) :
    singleQuditFourierJ pSingle i v = ((d : ℂ) ^ 2)⁻¹ * ∑ u : ZMod d × ZMod d,
      WeylHeisenberg.rootOfUnity (-singleSymp v u) * (Real.log (pSingle i u) : ℂ) := by rfl

namespace StabilizerQECSystem

section FourierExpansion

variable {d n : ℕ} [Fact d.Prime] (S : StabilizerQECSystem d n)

/-- Basis-coordinate map `c ↦ M c = ∑ j, c j • (B j).1` parametrizing `S.M` (SI Eq. S57). -/
def stabilizerMap (c : Fin (Module.finrank (ZMod d) S.M) → ZMod d) : PhaseSpace d n :=
  ∑ j : Fin (Module.finrank (ZMod d) S.M), c j • (Module.finBasis (ZMod d) S.M j).1
/-- Definitional expansion of `StabilizerQECSystem.stabilizerMap`. -/
theorem stabilizerMap_def : S.stabilizerMap = fun c ↦
    ∑ j : Fin (Module.finrank (ZMod d) S.M), c j • (Module.finBasis (ZMod d) S.M j).1 := by rfl
/-- Evaluation of `StabilizerQECSystem.stabilizerMap`. -/
@[simp, grind =] theorem stabilizerMap_apply (c : Fin (Module.finrank (ZMod d) S.M) → ZMod d) :
    S.stabilizerMap c =
      ∑ j : Fin (Module.finrank (ZMod d) S.M), c j • (Module.finBasis (ZMod d) S.M j).1 := by rfl

/-- Every image of `S.stabilizerMap` belongs to `S.M`. -/
theorem stabilizerMap_mem (c : Fin (Module.finrank (ZMod d) S.M) → ZMod d) :
    S.stabilizerMap c ∈ S.M :=
  Submodule.sum_mem S.M fun j _ ↦ S.M.smul_mem (c j) (Module.finBasis (ZMod d) S.M j).2

private def stabilizerEquiv : (Fin (Module.finrank (ZMod d) S.M) → ZMod d) ≃ S.M :=
  Finsupp.equivFunOnFinite.symm.trans (Module.finBasis (ZMod d) S.M).repr.symm.toEquiv

private lemma stabilizerEquiv_coe (c : Fin (Module.finrank (ZMod d) S.M) → ZMod d) :
    (S.stabilizerEquiv c).1 = S.stabilizerMap c := by
  simp [stabilizerEquiv, Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply,
    Finsupp.sum_fintype, stabilizerMap_apply]

/-- **SI Eq. (S57)**: `Z(η) = ∑ c : Fin r → ZMod d, Pr(η + M c)`. -/
theorem partitionZ_eq_sum_stabilizerMap (η : PhaseSpace d n) : S.partitionZ η =
    ∑ c : Fin (Module.finrank (ZMod d) S.M) → ZMod d, S.prob (η + S.stabilizerMap c) := by
  classical
  rw [S.partitionZ_apply]
  exact (Fintype.sum_equiv S.stabilizerEquiv _ _ fun c ↦ by rw [S.stabilizerEquiv_coe c]).symm

/-- **SI Eq. (S57)** in Boltzmann form when `∀ x, 0 < Pr(x)`. -/
theorem partitionZ_eq_sum_exp_neg_log_prob (η : PhaseSpace d n)
    (hprob : ∀ x : PhaseSpace d n, 0 < S.prob x) :
    S.partitionZ η = ∑ c : Fin (Module.finrank (ZMod d) S.M) → ZMod d,
      Real.exp (-(-Real.log (S.prob (η + S.stabilizerMap c)))) := by
  rw [S.partitionZ_eq_sum_stabilizerMap]
  exact Finset.sum_congr rfl fun c _ ↦ by rw [neg_neg, Real.exp_log (hprob _)]

/-- **SI Eqs. (S59)–(S60)** (complex identity): symplectic Fourier expansion of
`-log Pr(η + M c)`. -/
theorem neg_log_prob_add_stabilizerMap_eq_regionFourier_complex
    {ι : Type*} [Fintype ι] (reg : ι → Finset (Fin n))
    (pReg : ∀ a : ι, (reg a → ZMod d × ZMod d) → ℝ) (hp : ∀ a u, 0 < pReg a u)
    (hprob : ∀ η : PhaseSpace d n, S.prob η = ∏ a : ι, pReg a fun i ↦ (η.1 i.1, η.2 i.1))
    (η : PhaseSpace d n) (c : Fin (Module.finrank (ZMod d) S.M) → ZMod d) :
    ((-Real.log (S.prob (η + S.stabilizerMap c)) : ℝ) : ℂ) =
      -∑ a : ι, ∑ vR : reg a → ZMod d × ZMod d, regionFourierJ reg pReg a vR *
        WeylHeisenberg.rootOfUnity (regionSymp vR fun i ↦
          ((η + S.stabilizerMap c).1 i.1, (η + S.stabilizerMap c).2 i.1)) := by
  rw [hprob, Real.log_prod fun a _ ↦ (hp a _).ne', Complex.ofReal_neg, Complex.ofReal_sum,
    neg_inj]
  exact Finset.sum_congr rfl fun a _ ↦ by
    simpa only [regionFourierJ_apply, Fintype.card_coe (reg a)] using
      (sum_fourier_regionSymp (α := reg a) (fun uR ↦ (Real.log (pReg a uR) : ℂ))
        (fun i ↦ ((η + S.stabilizerMap c).1 i.1, (η + S.stabilizerMap c).2 i.1))).symm

/-- **SI Eqs. (S59)–(S60)** (real Hamiltonian identity):
`-log Pr(η + M c) = (-∑ a, ∑ vR, J_R(vR) ω^[vR, ηR + MR c]).re`. -/
theorem neg_log_prob_add_stabilizerMap_eq_regionFourier
    {ι : Type*} [Fintype ι] (reg : ι → Finset (Fin n))
    (pReg : ∀ a : ι, (reg a → ZMod d × ZMod d) → ℝ) (hp : ∀ a u, 0 < pReg a u)
    (hprob : ∀ η : PhaseSpace d n, S.prob η = ∏ a : ι, pReg a fun i ↦ (η.1 i.1, η.2 i.1))
    (η : PhaseSpace d n) (c : Fin (Module.finrank (ZMod d) S.M) → ZMod d) :
    -Real.log (S.prob (η + S.stabilizerMap c)) = (-∑ a : ι, ∑ vR : reg a → ZMod d × ZMod d,
      regionFourierJ reg pReg a vR * WeylHeisenberg.rootOfUnity (regionSymp vR fun i ↦
        ((η + S.stabilizerMap c).1 i.1, (η + S.stabilizerMap c).2 i.1))).re := by
  simpa only [Complex.ofReal_re] using congrArg Complex.re
    (S.neg_log_prob_add_stabilizerMap_eq_regionFourier_complex reg pReg hp hprob η c)

/-- Partition function `Z(η)` via the region symplectic Fourier Hamiltonian (SI Eqs. S57–S60). -/
theorem partitionZ_eq_sum_exp_regionFourier
    {ι : Type*} [Fintype ι] (reg : ι → Finset (Fin n))
    (pReg : ∀ a : ι, (reg a → ZMod d × ZMod d) → ℝ) (hp : ∀ a u, 0 < pReg a u)
    (hprob : ∀ η : PhaseSpace d n, S.prob η = ∏ a : ι, pReg a fun i ↦ (η.1 i.1, η.2 i.1))
    (η : PhaseSpace d n) :
    S.partitionZ η = ∑ c : Fin (Module.finrank (ZMod d) S.M) → ZMod d,
      Real.exp (∑ a : ι, ∑ vR : reg a → ZMod d × ZMod d, regionFourierJ reg pReg a vR *
        WeylHeisenberg.rootOfUnity (regionSymp vR fun i ↦
          ((η + S.stabilizerMap c).1 i.1, (η + S.stabilizerMap c).2 i.1))).re := by
  rw [S.partitionZ_eq_sum_exp_neg_log_prob η fun x ↦
    by rw [hprob]; exact Finset.prod_pos fun a _ ↦ hp a _]
  exact Finset.sum_congr rfl fun c _ ↦ by
    rw [S.neg_log_prob_add_stabilizerMap_eq_regionFourier reg pReg hp hprob η c, Complex.neg_re,
      neg_neg]

/-- **SI Eq. (S58)** (complex identity): symplectic Fourier expansion of `-log Pr(η + M c)` for
single-qudit product Weyl noise. -/
theorem neg_log_prob_add_stabilizerMap_eq_singleQuditFourier_complex
    (pSingle : Fin n → (ZMod d × ZMod d) → ℝ) (hp : ∀ i u, 0 < pSingle i u)
    (hprob : ∀ η : PhaseSpace d n, S.prob η = ∏ i : Fin n, pSingle i (η.1 i, η.2 i))
    (η : PhaseSpace d n) (c : Fin (Module.finrank (ZMod d) S.M) → ZMod d) :
    ((-Real.log (S.prob (η + S.stabilizerMap c)) : ℝ) : ℂ) =
      -∑ i : Fin n, ∑ v : ZMod d × ZMod d, singleQuditFourierJ pSingle i v *
        WeylHeisenberg.rootOfUnity
          (singleSymp v ((η + S.stabilizerMap c).1 i, (η + S.stabilizerMap c).2 i)) := by
  rw [hprob, Real.log_prod fun i _ ↦ (hp i _).ne', Complex.ofReal_neg, Complex.ofReal_sum,
    neg_inj]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let e : (Unit → ZMod d × ZMod d) ≃ (ZMod d × ZMod d) := Equiv.funUnique Unit (ZMod d × ZMod d)
  have h1 := sum_fourier_regionSymp (α := Unit) (fun u ↦ (Real.log (pSingle i (e u)) : ℂ))
    (e.symm ((η + S.stabilizerMap c).1 i, (η + S.stabilizerMap c).2 i))
  simp_rw [Fintype.card_unit, mul_one,
    show ∀ a b : Unit → ZMod d × ZMod d, regionSymp a b = singleSymp (e a) (e b) from
      fun _ _ ↦ by simp [regionSymp_apply, e], Equiv.apply_symm_apply,
    fun v ↦ e.sum_comp fun u ↦
      WeylHeisenberg.rootOfUnity (-singleSymp v u) * (Real.log (pSingle i u) : ℂ)] at h1
  rw [← h1]; exact e.sum_comp fun v ↦ singleQuditFourierJ pSingle i v * WeylHeisenberg.rootOfUnity
    (singleSymp v ((η + S.stabilizerMap c).1 i, (η + S.stabilizerMap c).2 i))

/-- **SI Eq. (S58)** (real Hamiltonian identity):
`-log Pr(η + M c) = (-∑ i, ∑ v, J_i(v) ω^[v, η_i + M_i c]).re`. -/
theorem neg_log_prob_add_stabilizerMap_eq_singleQuditFourier
    (pSingle : Fin n → (ZMod d × ZMod d) → ℝ) (hp : ∀ i u, 0 < pSingle i u)
    (hprob : ∀ η : PhaseSpace d n, S.prob η = ∏ i : Fin n, pSingle i (η.1 i, η.2 i))
    (η : PhaseSpace d n) (c : Fin (Module.finrank (ZMod d) S.M) → ZMod d) :
    -Real.log (S.prob (η + S.stabilizerMap c)) = (-∑ i : Fin n, ∑ v : ZMod d × ZMod d,
      singleQuditFourierJ pSingle i v * WeylHeisenberg.rootOfUnity
        (singleSymp v ((η + S.stabilizerMap c).1 i, (η + S.stabilizerMap c).2 i))).re := by
  simpa only [Complex.ofReal_re] using congrArg Complex.re
    (S.neg_log_prob_add_stabilizerMap_eq_singleQuditFourier_complex pSingle hp hprob η c)

/-- Partition function `Z(η)` via single-qudit symplectic Fourier couplings (SI Eqs. S57–S58). -/
theorem partitionZ_eq_sum_exp_singleQuditFourier
    (pSingle : Fin n → (ZMod d × ZMod d) → ℝ) (hp : ∀ i u, 0 < pSingle i u)
    (hprob : ∀ η : PhaseSpace d n, S.prob η = ∏ i : Fin n, pSingle i (η.1 i, η.2 i))
    (η : PhaseSpace d n) :
    S.partitionZ η = ∑ c : Fin (Module.finrank (ZMod d) S.M) → ZMod d,
      Real.exp (∑ i : Fin n, ∑ v : ZMod d × ZMod d, singleQuditFourierJ pSingle i v *
        WeylHeisenberg.rootOfUnity
          (singleSymp v ((η + S.stabilizerMap c).1 i, (η + S.stabilizerMap c).2 i))).re := by
  rw [S.partitionZ_eq_sum_exp_neg_log_prob η fun x ↦
    by rw [hprob]; exact Finset.prod_pos fun i _ ↦ hp i _]
  exact Finset.sum_congr rfl fun c _ ↦ by
    rw [S.neg_log_prob_add_stabilizerMap_eq_singleQuditFourier pSingle hp hprob η c,
      Complex.neg_re, neg_neg]

end FourierExpansion

end StabilizerQECSystem

end SymplecticFourier

/-! ### Section 4: Eq. (11), Theorem 2 / SI Theorem 3, `Ω(1/k)` Scaling, and Concrete Witness -/

section FiniteBounds

variable {d n : ℕ} [Fact d.Prime] (S : StabilizerQECSystem d n)

/-- **SI Eq. (S54) (lower bound in Eq. 11)**: `-log Pr(MLD success) ≤ S(Λ + B ‖ Λ)`. -/
theorem StabilizerQECSystem.neg_log_mldSuccessProb_le_aqecRelativeEntropy :
    -Real.log S.mldSuccessProb ≤ S.toQECSystem.aqecRelativeEntropy := by
  let _ := S.finite_logical; let _ := Fintype.ofFinite (LogicalSpace S.M)
  let T : Finset (SyndromeSpace S.M) := Finset.univ.filter fun s ↦ 0 < S.probSyndrome s
  have hnotT : ∀ s ∉ T, S.probSyndrome s = 0 :=
    fun s hs ↦ le_antisymm (by simpa [T] using hs) (S.probSyndrome_nonneg s)
  have hnotTj : ∀ s ∉ T, ∀ l, S.probJoint S.mldRep s l = 0 := fun s hs l ↦
    le_antisymm ((S.probJoint_le_probSyndrome S.mldRep S.syndromeOf_mldRep s l).trans_eq
      (hnotT s hs)) (S.probJoint_nonneg _ _ _)
  have hsum_mld : ∑ s ∈ T, S.probSyndrome s * S.probLogicalCond S.mldRep 0 s =
      S.mldSuccessProb := by
    rw [S.mldSuccessProb_def, ← Finset.sum_subset (Finset.subset_univ T)
      fun s _ hs ↦ hnotTj s hs 0]
    exact Finset.sum_congr rfl fun s _ ↦
      (S.probJoint_eq_probSyndrome_mul_probLogicalCond S.mldRep S.syndromeOf_mldRep s 0).symm
  have hw1 : ∑ s ∈ T, S.probSyndrome s = 1 := by
    rw [← S.sum_probSyndrome]
    exact Finset.sum_subset (Finset.subset_univ T) fun s _ hs ↦ hnotT s hs
  have hjensen := ConcaveOn.le_map_sum (StrictConcaveOn.concaveOn strictConcaveOn_log_Ioi)
    (fun s _ ↦ S.probSyndrome_nonneg s) hw1 fun s hs ↦ Set.mem_Ioi.mpr (by
      by_contra hle; push Not at hle
      have h0 := (S.sum_probLogicalCond S.mldRep S.syndromeOf_mldRep
        (Finset.mem_filter.mp hs).2).symm.trans_le
        (Finset.sum_nonpos fun l _ ↦ (S.probLogicalCond_mldRep_le_zero s l).trans hle)
      linarith)
  simp only [smul_eq_mul, hsum_mld] at hjensen
  have hcomp : ∑ s : SyndromeSpace S.M, ∑ l : LogicalSpace S.M,
      S.probJoint S.mldRep s l * Real.log (S.probLogicalCond S.mldRep l s) ≤
      ∑ s ∈ T, S.probSyndrome s * Real.log (S.probLogicalCond S.mldRep 0 s) := by
    rw [← Finset.sum_subset (Finset.subset_univ T) fun s _ hs ↦
      Finset.sum_eq_zero fun l _ ↦ by rw [hnotTj s hs l, zero_mul]]
    refine Finset.sum_le_sum fun s hs ↦ (Finset.sum_le_sum fun l _ ↦ ?_).trans_eq (by
      rw [← Finset.sum_mul, ← S.probSyndrome_eq_sum_probJoint S.mldRep S.syndromeOf_mldRep s])
    by_cases hj : S.probJoint S.mldRep s l = 0
    · rw [probJoint_apply] at hj; simp [hj]
    · have hj_pos := lt_of_le_of_ne (S.probJoint_nonneg _ _ _) (Ne.symm hj)
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hj_pos
        (Finset.mem_filter.mp hs).2) (S.probLogicalCond_mldRep_le_zero s l)) hj_pos.le
  rw [S.aqecRelativeEntropy_eq_neg_sum_probJoint_log S.mldRep S.syndromeOf_mldRep]; linarith

/-- **SI Eq. (S56) (upper bound in Eq. 11)**:
`S(Λ + B ‖ Λ) ≤ binaryQuantumFano S.toQECSystem.codeDim (1 - S.mldSuccessProb)`. -/
theorem StabilizerQECSystem.aqecRelativeEntropy_le_binaryQuantumFano_mldSuccessProb :
    S.toQECSystem.aqecRelativeEntropy ≤
      binaryQuantumFano S.toQECSystem.codeDim (1 - S.mldSuccessProb) := by
  by_cases hk0 : S.logicalQudits = 0
  · have hK1 : S.toQECSystem.codeDim = 1 := by rw [S.toQECSystem_codeDim, hk0, pow_zero]
    have hS0 : S.toQECSystem.aqecRelativeEntropy ≤ 0 := by
      simpa [hK1] using S.toQECSystem.aqecRelativeEntropy_le_two_mul_log
    rw [hK1, binaryQuantumFano_def]; norm_num [Real.log_zero]
    exact hS0.trans (add_nonneg (Real.negMulLog_nonneg (sub_nonneg.mpr S.mldSuccessProb_le_one)
      (by linarith [S.mldSuccessProb_pos])) (Real.negMulLog_nonneg
      S.mldSuccessProb_pos.le (by linarith [S.mldSuccessProb_le_one])))
  · classical
    have hK2 : 2 ≤ S.toQECSystem.codeDim := by
      rw [S.toQECSystem_codeDim]; exact (Fact.out : d.Prime).two_le.trans
        (by simpa using Nat.pow_le_pow_right (Fact.out : d.Prime).pos (Nat.pos_of_ne_zero hk0))
    let _ := S.finite_logical; let _ := Fintype.ofFinite (LogicalSpace S.M)
    let _ : MeasurableSpace (LogicalSpace S.M) := ⊤
    let _ : MeasurableSingletonClass (LogicalSpace S.M) := ⟨fun _ ↦ trivial⟩
    let _ : MeasurableSpace (SyndromeSpace S.M) := ⊤
    let _ : MeasurableSingletonClass (SyndromeSpace S.M) := ⟨fun _ ↦ trivial⟩
    let _ := S.isProbabilityMeasure_errorMeasure
    have hcard_eq : Fintype.card (LogicalSpace S.M) = S.toQECSystem.codeDim ^ 2 := by
      rw [S.isotropic.card_logicalSpace, S.toQECSystem_codeDim, S.logicalQudits_def]
    let U := S.logicalOf S.mldRep S.syndromeOf_mldRep
    have hfano := InformationTheory.condEntropyRVReal_le_binEntropy_add_mul_log
      (U := U) (V := S.syndromeOf) (P := S.errorMeasure)
      (gHat := fun _ : SyndromeSpace S.M ↦ (0 : LogicalSpace S.M))
      (by rw [hcard_eq]; nlinarith) (measurable_of_phaseSpace U).aemeasurable
      (measurable_of_phaseSpace S.syndromeOf).aemeasurable measurable_const
    have herr_eq :
        S.errorMeasure.real {η | (0 : LogicalSpace S.M) ≠ U η} = 1 - S.mldSuccessProb := by
      rw [show {η : PhaseSpace d n | (0 : LogicalSpace S.M) ≠ U η} =
          ({η : PhaseSpace d n | U η = 0})ᶜ by ext η; simp [eq_comm],
        measureReal_compl (Set.toFinite _).measurableSet, probReal_univ,
        S.errorMeasure_real_preimage S.mldRep S.syndromeOf_mldRep _
          (fun _ l ↦ if l = 0 then 1 else 0) fun η ↦ by
            by_cases hη : U η = 0
            · rw [Set.indicator_of_mem hη, ite_eq_left_iff.mpr fun h ↦ (h hη).elim, mul_one]
            · rw [Set.indicator_of_notMem hη, ite_eq_right_iff.mpr fun h ↦ (hη h).elim, mul_zero],
        S.mldSuccessProb_def]
      congr 1; exact Finset.sum_congr rfl fun s _ ↦ by rw [Finset.sum_eq_single 0] <;> simp_all
    rwa [← S.aqecRelativeEntropy_eq_condEntropyRVReal S.mldRep S.syndromeOf_mldRep, herr_eq,
      hcard_eq, Nat.cast_pow, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
      ← binaryQuantumFano_def] at hfano

/-- **Main Text Eq. (11) / SI Eqs. (S54)–(S56)**:
`-log Pr(l = 0) ≤ S(Λ + B ‖ Λ) ≤ h_K(1 - Pr(l = 0))`. -/
theorem StabilizerQECSystem.aqecRelativeEntropy_bounds_mldSuccessProb :
    -Real.log S.mldSuccessProb ≤ S.toQECSystem.aqecRelativeEntropy ∧
      S.toQECSystem.aqecRelativeEntropy ≤
        binaryQuantumFano S.toQECSystem.codeDim (1 - S.mldSuccessProb) :=
  ⟨S.neg_log_mldSuccessProb_le_aqecRelativeEntropy,
    S.aqecRelativeEntropy_le_binaryQuantumFano_mldSuccessProb⟩

end FiniteBounds

section Theorem2

variable {d : ℕ} [Fact d.Prime] {nFun : ℕ → ℕ}

/-- **Theorem 2(1) / SI Theorem 3(1)**: below the intrinsic error threshold
(`S(Λ_n + B_n ‖ Λ_n) → 0`), the MLD success probability converges to `1`. -/
theorem mldSuccessProb_tendsto_one_of_isBelowIntrinsicThreshold
    {fam : ∀ m, StabilizerQECSystem d (nFun m)}
    (hbelow : IsBelowIntrinsicThreshold (fun m ↦ (fam m).toQECSystem)) :
    Filter.Tendsto (fun m ↦ (fam m).mldSuccessProb) Filter.atTop (nhds 1) := by
  have hexp_t : Filter.Tendsto (fun m ↦ Real.exp (-(fam m).toQECSystem.aqecRelativeEntropy))
      Filter.atTop (nhds 1) := by
    simpa [Function.comp_def] using
      (Real.continuous_exp.tendsto (-0)).comp (isBelowIntrinsicThreshold_iff.mp hbelow).neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hexp_t tendsto_const_nhds (fun m ↦ ?_)
    fun m ↦ (fam m).mldSuccessProb_le_one
  have hexp :=
    Real.exp_le_exp.mpr (neg_le.mp (fam m).neg_log_mldSuccessProb_le_aqecRelativeEntropy)
  rwa [Real.exp_log (fam m).mldSuccessProb_pos] at hexp

private lemma binaryQuantumFano_mono_codeDim_stab {K M : ℕ} (hKM : K ≤ M) (hM2 : 2 ≤ M)
    {x : ℝ} (hx : 0 ≤ x) : binaryQuantumFano K x ≤ binaryQuantumFano M x := by
  rw [binaryQuantumFano_def, binaryQuantumFano_def]
  have hM_r : (2 : ℝ) ≤ M := by exact_mod_cast hM2
  have hlog_le : Real.log ((K : ℝ) ^ 2 - 1) ≤ Real.log ((M : ℝ) ^ 2 - 1) := by
    by_cases hK2 : 2 ≤ K
    · exact Real.log_le_log (by nlinarith [(show (2 : ℝ) ≤ K by exact_mod_cast hK2)])
        (by nlinarith [(show (K : ℝ) ≤ M by exact_mod_cast hKM)])
    · rcases (by omega : K = 0 ∨ K = 1) with rfl | rfl <;>
        simp [Real.log_nonneg (by nlinarith : (1 : ℝ) ≤ (M : ℝ) ^ 2 - 1)]
  linarith [mul_le_mul_of_nonneg_left hlog_le hx]

/-- **Theorem 2(2) / SI Theorem 3(2)**: if `k = O(1)` is eventually bounded, then `Pr(l = 0) → 1`
implies the system is below the intrinsic error threshold. -/
theorem isBelowIntrinsicThreshold_of_mldSuccessProb_tendsto_one_of_bdd
    {fam : ∀ m, StabilizerQECSystem d (nFun m)}
    (hbdd : ∃ M : ℕ, ∀ᶠ m in Filter.atTop, (fam m).logicalQudits ≤ M)
    (hmld : Filter.Tendsto (fun m ↦ (fam m).mldSuccessProb) Filter.atTop (nhds 1)) :
    IsBelowIntrinsicThreshold (fun m ↦ (fam m).toQECSystem) := by
  obtain ⟨M, hM⟩ := hbdd; set M' : ℕ := max (d ^ M) 2
  have hsub : Filter.Tendsto (fun m ↦ 1 - (fam m).mldSuccessProb) Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hmld
  refine isBelowIntrinsicThreshold_iff.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds ((tendsto_binaryQuantumFano_zero M').comp hsub)
    (Filter.Eventually.of_forall fun m ↦ (fam m).toQECSystem.aqecRelativeEntropy_nonneg) ?_)
  filter_upwards [hM] with m hm
  exact (fam m).aqecRelativeEntropy_le_binaryQuantumFano_mldSuccessProb.trans
    (binaryQuantumFano_mono_codeDim_stab (by
      rw [StabilizerQECSystem.toQECSystem_codeDim]
      exact (Nat.pow_le_pow_right (Fact.out : d.Prime).pos hm).trans (le_max_left _ 2))
      (le_max_right _ 2) (sub_nonneg.mpr (fam m).mldSuccessProb_le_one))

private lemma aqecRelativeEntropy_le_binEntropy_add_two_mul_log {n : ℕ}
    (S : StabilizerQECSystem d n) (hk : 1 ≤ S.logicalQudits) :
    S.toQECSystem.aqecRelativeEntropy ≤ Real.binEntropy (1 - S.mldSuccessProb) +
      (1 - S.mldSuccessProb) * (2 * (S.logicalQudits : ℝ) * Real.log d) := by
  have hK2 : 2 ≤ S.toQECSystem.codeDim := by
    rw [S.toQECSystem_codeDim]
    exact (Fact.out : d.Prime).two_le.trans
      (by simpa using Nat.pow_le_pow_right (Fact.out : d.Prime).pos hk)
  have hK_r : (2 : ℝ) ≤ S.toQECSystem.codeDim := by exact_mod_cast hK2
  have hlog_le : Real.log ((S.toQECSystem.codeDim : ℝ) ^ 2 - 1) ≤
      2 * (S.logicalQudits : ℝ) * Real.log d := by
    refine (Real.log_le_log (by nlinarith) (sub_le_self _ zero_le_one)).trans_eq ?_
    rw [Real.log_pow, Nat.cast_ofNat, S.toQECSystem_codeDim, Nat.cast_pow, Real.log_pow]; ring
  have hfano := S.aqecRelativeEntropy_le_binaryQuantumFano_mldSuccessProb
  rw [binaryQuantumFano_def, ← Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub] at hfano
  exact hfano.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hlog_le (sub_nonneg.mpr S.mldSuccessProb_le_one)))

/-- **Theorem 2(3) / SI Theorem 3(3)**: when `k → ∞` and `Pr(l = 0) → 1`, the stabilizer
relative-entropy density `S(Λ + B ‖ Λ) / k` converges to `0`. -/
theorem stabilizerRelEntDensity_tendsto_zero_of_mldSuccessProb_tendsto_one
    {fam : ∀ m, StabilizerQECSystem d (nFun m)}
    (hk : Filter.Tendsto (fun m ↦ (fam m).logicalQudits) Filter.atTop Filter.atTop)
    (hmld : Filter.Tendsto (fun m ↦ (fam m).mldSuccessProb) Filter.atTop (nhds 1)) :
    Filter.Tendsto
      (fun m ↦ (fam m).toQECSystem.aqecRelativeEntropy / ((fam m).logicalQudits : ℝ))
      Filter.atTop (nhds 0) := by
  set x : ℕ → ℝ := fun m ↦ 1 - (fam m).mldSuccessProb
  have hx_t : Filter.Tendsto x Filter.atTop (nhds 0) := by
    simpa [x] using (tendsto_const_nhds (x := (1 : ℝ))).sub hmld
  have hupper : Filter.Tendsto (fun m ↦ Real.binEntropy (x m) + 2 * Real.log d * x m)
      Filter.atTop (nhds 0) := by
    simpa using ((Real.binEntropy_continuous.tendsto 0).comp hx_t).add
      (tendsto_const_nhds.mul hx_t)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Filter.Eventually.of_forall fun m ↦
      div_nonneg (fam m).toQECSystem.aqecRelativeEntropy_nonneg (Nat.cast_nonneg _)) ?_
  filter_upwards [hk.eventually (Filter.eventually_ge_atTop 1)] with m hm
  have hk_ge1 : (1 : ℝ) ≤ (fam m).logicalQudits := by exact_mod_cast hm
  have hk_pos : (0 : ℝ) < (fam m).logicalQudits := lt_of_lt_of_le zero_lt_one hk_ge1
  have hbd := div_le_div_of_nonneg_right
    (aqecRelativeEntropy_le_binEntropy_add_two_mul_log (fam m) hm) hk_pos.le
  have hrw : (1 - (fam m).mldSuccessProb) * (2 * ((fam m).logicalQudits : ℝ) * Real.log d) /
      ((fam m).logicalQudits : ℝ) = 2 * Real.log d * x m := by
    dsimp [x]; field_simp [hk_pos.ne']
  rw [add_div, hrw] at hbd
  exact hbd.trans (add_le_add (div_le_self (Real.binEntropy_nonneg
    (sub_nonneg.mpr (fam m).mldSuccessProb_le_one)
    (by linarith [(fam m).mldSuccessProb_pos])) hk_ge1) le_rfl)

/-- When `k → ∞` and `Pr(l = 0) → 1`, the AQEC relative-entropy density `s(Λ + B ‖ Λ)` converges
to `0`. -/
theorem aqecRelativeEntropyDensity_tendsto_zero_of_mldSuccessProb_tendsto_one
    {fam : ∀ m, StabilizerQECSystem d (nFun m)}
    (hk : Filter.Tendsto (fun m ↦ (fam m).logicalQudits) Filter.atTop Filter.atTop)
    (hmld : Filter.Tendsto (fun m ↦ (fam m).mldSuccessProb) Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun m ↦ (fam m).toQECSystem.aqecRelativeEntropyDensity)
      Filter.atTop (nhds 0) := by
  have hdiv := (stabilizerRelEntDensity_tendsto_zero_of_mldSuccessProb_tendsto_one hk
    hmld).div_const (Real.log d)
  rw [zero_div] at hdiv; refine hdiv.congr' ?_
  filter_upwards [hk.eventually (Filter.eventually_ge_atTop 1)] with m _
  rw [QECSystem.aqecRelativeEntropyDensity_def, StabilizerQECSystem.toQECSystem_codeDim,
    Nat.cast_pow, Real.log_pow, div_div]

/-- **Main Text Remark (p. 425) `Ω(1/k)` MLD infidelity scaling**: if `k_n → ∞` and
`S(Λ_n + B_n ‖ Λ_n) ≥ c > 0` eventually, then `1 - Pr(l = 0) ≥ (c / (4 log d)) / k_n`
eventually. -/
theorem eventually_inv_logicalQudits_le_mld_infidelity
    {fam : ∀ m, StabilizerQECSystem d (nFun m)}
    (hk : Filter.Tendsto (fun m ↦ (fam m).logicalQudits) Filter.atTop Filter.atTop)
    {c : ℝ} (hc : 0 < c)
    (hS : ∀ᶠ m in Filter.atTop, c ≤ (fam m).toQECSystem.aqecRelativeEntropy) :
    ∀ᶠ m in Filter.atTop,
      (c / (4 * Real.log d)) / ((fam m).logicalQudits : ℝ) ≤ 1 - (fam m).mldSuccessProb := by
  have hlogd_pos : 0 < Real.log d := Real.log_pos (by exact_mod_cast (Fact.out : d.Prime).one_lt)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
    (Real.binEntropy_continuous.continuousAt (x := 0)) (c / 2) (by positivity)
  filter_upwards [hk.eventually (Filter.eventually_ge_atTop 1), hS,
    (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hk)).eventually
      (gt_mem_nhds hδ_pos)] with m hm1 hcm hδm
  by_contra hlt; push Not at hlt; set x := 1 - (fam m).mldSuccessProb
  have hk_pos : (0 : ℝ) < (fam m).logicalQudits := Nat.cast_pos.mpr hm1
  have hbin_lt : Real.binEntropy x < c / 2 := by
    have hd := hδ (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr (fam m).mldSuccessProb_le_one)]
      exact hlt.trans hδm)
    simp only [Real.dist_eq, Real.binEntropy_zero, sub_zero] at hd
    exact (le_abs_self _).trans_lt hd
  have hlin_lt : x * (2 * ((fam m).logicalQudits : ℝ) * Real.log d) < c / 2 :=
    (mul_lt_mul_of_pos_right hlt (by positivity)).trans_eq
      (by field_simp [hk_pos.ne', hlogd_pos.ne']; ring)
  linarith [aqecRelativeEntropy_le_binEntropy_add_two_mul_log (fam m) hm1]

end Theorem2

/-! ### Concrete Non-Vacuous 3-Qubit Bit-Flip Stabilizer Witness -/

section ConcreteWitness

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by fin_cases x <;> rfl
private lemma zmod2_eq_of_add {x y : ZMod 2} (h : x + y = 0) : x = y := by revert x y h; decide
private lemma zmod2_fun_add_eq_zero {f g : Fin 3 → ZMod 2} (h : f + g = 0) : f = g :=
  funext fun i ↦ zmod2_eq_of_add (congr_fun h i)
private lemma add_one_vec3 (a b c : ZMod 2) :
    (![a, b, c] + fun _ : Fin 3 ↦ (1 : ZMod 2)) = ![a + 1, b + 1, c + 1] :=
  funext fun i ↦ by fin_cases i <;> rfl
private lemma sum_zmod2 (f : ZMod 2 → ℝ) : ∑ x : ZMod 2, f x = f 0 + f 1 := by
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]

private def bitFlip3Submodule : Submodule (ZMod 2) (PhaseSpace 2 3) where
  carrier := {v | v.2 = 0 ∧ v.1 0 + v.1 1 + v.1 2 = 0}
  zero_mem' := ⟨rfl, by simp⟩
  add_mem' {u v} hu hv := ⟨by simp [hu.1, hv.1], by
    simp only [Prod.fst_add, Pi.add_apply]; linear_combination hu.2 + hv.2⟩
  smul_mem' c {v} hv := ⟨by simp [hv.1], by
    simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul]; linear_combination c * hv.2⟩

private def bitFlip3Weight (vq : Fin 3 → ZMod 2) : ℝ :=
  ∏ i : Fin 3, if vq i = 0 then (3 / 4 : ℝ) else 1 / 4
private def bitFlip3Prob (η : PhaseSpace 2 3) : ℝ := if η.1 = 0 then bitFlip3Weight η.2 else 0

private def bitFlip3System : StabilizerQECSystem 2 3 where
  M := bitFlip3Submodule
  isotropic := by
    rw [isIsotropic_iff]; intro _ hm₁ _ hm₂; rw [symplecticForm_def]
    exact Finset.sum_eq_zero fun _ _ ↦ by simp [hm₁.1, hm₂.1]
  prob := bitFlip3Prob
  prob_nonneg η := by
    dsimp only [bitFlip3Prob]; split_ifs
    · exact Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> positivity
    · exact le_rfl
  sum_prob := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (0 : Fin 3 → ZMod 2)
      (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [bitFlip3Prob, h]) (by simp)]
    simp only [bitFlip3Prob, ↓reduceIte, bitFlip3Weight, ← Fintype.prod_sum fun (_ : Fin 3)
      (x : ZMod 2) ↦ if x = 0 then (3 / 4 : ℝ) else 1 / 4]
    rw [show (∑ x : ZMod 2, if x = 0 then (3 / 4 : ℝ) else 1 / 4) = 1 by
      rw [sum_zmod2]; norm_num]; simp

private lemma mem_symplecticPerp_bitFlip3_iff {v : PhaseSpace 2 3} :
    v ∈ symplecticPerp bitFlip3Submodule ↔ v.2 0 = v.2 1 ∧ v.2 1 = v.2 2 := by
  rw [mem_symplecticPerp]; refine ⟨fun hv ↦ ?_, fun ⟨h01, h12⟩ m hm ↦ ?_⟩
  · have h1 := hv _ (show (![(1 : ZMod 2), 1, 0], 0) ∈ bitFlip3Submodule from ⟨rfl, by decide⟩)
    have h2 := hv _ (show (![(0 : ZMod 2), 1, 1], 0) ∈ bitFlip3Submodule from ⟨rfl, by decide⟩)
    simp only [symplecticForm_def, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.zero_apply, one_mul, zero_mul, sub_zero, add_zero, zero_add] at h1 h2
    exact ⟨zmod2_eq_of_add h1, zmod2_eq_of_add h2⟩
  · rw [symplecticForm_def, Fin.sum_univ_three]; have hm2 := hm.2
    simp only [hm.1, Pi.zero_apply, zero_mul, sub_zero]
    rw [← h01] at h12; rw [← h01, ← h12]; linear_combination (v.2 0) * hm2

private lemma finrank_bitFlip3 : Module.finrank (ZMod 2) bitFlip3Submodule = 2 := by
  let _ : Fintype bitFlip3Submodule := Fintype.ofFinite _
  let e : bitFlip3Submodule ≃ (ZMod 2 × ZMod 2) :=
    ⟨fun m ↦ (m.1.1 0, m.1.1 1), fun p ↦ ⟨(![p.1, p.2, p.1 + p.2], 0), rfl, by
      simpa using (by decide : ∀ a b : ZMod 2, a + b + (a + b) = 0) p.1 p.2⟩,
      fun m ↦ Subtype.ext <| Prod.ext (funext fun i ↦ by
        fin_cases i <;> [rfl; rfl; exact (by decide : ∀ a b c : ZMod 2,
          a + b + c = 0 → a + b = c) _ _ _ m.2.2]) m.2.1.symm, fun ⟨_, _⟩ ↦ rfl⟩
  exact Nat.pow_right_injective (by omega : 1 < 2) ((card_submodule_phaseSpace
    bitFlip3Submodule).symm.trans (by rw [Fintype.card_congr e, Fintype.card_prod, ZMod.card]))

private lemma bitFlip3_partitionZ_eq (η : PhaseSpace 2 3) : bitFlip3System.partitionZ η =
    if η.1 0 + η.1 1 + η.1 2 = 0 then bitFlip3Weight η.2 else 0 := by
  classical
  rw [bitFlip3System.partitionZ_apply]; change ∑ m : bitFlip3Submodule, bitFlip3Prob (η + m.1) = _
  by_cases hpar : η.1 0 + η.1 1 + η.1 2 = 0
  · simp only [hpar, ↓reduceIte]
    rw [Finset.sum_eq_single ⟨(η.1, 0), rfl, hpar⟩ (fun m _ hm ↦ by simp [bitFlip3Prob,
      show η.1 + m.1.1 ≠ 0 from fun h0 ↦
        hm <| Subtype.ext (Prod.ext (zmod2_fun_add_eq_zero h0).symm m.2.1)]) (by simp)]
    simp [bitFlip3Prob, show η.1 + η.1 = 0 from funext fun i ↦ zmod2_add_self (η.1 i)]
  · simp only [hpar, ↓reduceIte]; exact Finset.sum_eq_zero fun m _ ↦ by simp [bitFlip3Prob,
      show η.1 + m.1.1 ≠ 0 from fun h0 ↦ hpar (by simpa [zmod2_fun_add_eq_zero h0] using m.2.2)]

private def bitFlip3PerpEquiv : symplecticPerp bitFlip3Submodule ≃ (Fin 3 → ZMod 2) × ZMod 2 where
  toFun w := (w.1.1, w.1.2 0)
  invFun p := ⟨(p.1, fun _ ↦ p.2), mem_symplecticPerp_bitFlip3_iff.mpr ⟨rfl, rfl⟩⟩
  left_inv w := by
    obtain ⟨h01, h12⟩ := mem_symplecticPerp_bitFlip3_iff.mp w.2
    refine Subtype.ext (Prod.ext rfl (funext fun i ↦ ?_)); fin_cases i <;> simp [h01, h12]
  right_inv _ := rfl

private lemma bitFlip3_syndromeProbZ_eq (η : PhaseSpace 2 3) :
    bitFlip3System.syndromeProbZ η = bitFlip3Weight η.2 + bitFlip3Weight (η.2 + fun _ ↦ 1) := by
  classical
  rw [bitFlip3System.syndromeProbZ_apply]
  change ∑ w : symplecticPerp bitFlip3Submodule, bitFlip3Prob (η + w.1) = _
  rw [← bitFlip3PerpEquiv.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single η.1
    (fun wp _ hwp ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [bitFlip3PerpEquiv, bitFlip3Prob,
      show η.1 + wp ≠ 0 from fun h0 ↦ hwp (zmod2_fun_add_eq_zero h0).symm]) (by simp)]
  rw [sum_zmod2]; simp [bitFlip3PerpEquiv, bitFlip3Prob,
    show η.1 + η.1 = 0 from funext fun i ↦ zmod2_add_self _,
    show (fun _ : Fin 3 ↦ (0 : ZMod 2)) = 0 from rfl]

private lemma bitFlip3Weight_eval (a b c : ZMod 2) :
    bitFlip3Weight ![a, b, c] = (if a = 0 then (3 / 4 : ℝ) else 1 / 4) *
      (if b = 0 then (3 / 4 : ℝ) else 1 / 4) * (if c = 0 then (3 / 4 : ℝ) else 1 / 4) := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0 <;>
    simp [bitFlip3Weight, Fin.prod_univ_three, ha, hb, hc, mul_assoc]

private lemma bitFlip3_aqecRelativeEntropy_eq :
    bitFlip3System.toQECSystem.aqecRelativeEntropy =
      (27 / 64 : ℝ) * Real.log (28 / 27) + (1 / 64 : ℝ) * Real.log 28 +
        (27 / 64 : ℝ) * Real.log (4 / 3) + (9 / 64 : ℝ) * Real.log 4 := by
  rw [bitFlip3System.aqecRelativeEntropy_eq_sum_prob_mul_log_div, Fintype.sum_prod_type,
    Finset.sum_eq_single (0 : Fin 3 → ZMod 2)
      (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [bitFlip3System, bitFlip3Prob, h])
      (by simp)]
  let e : (ZMod 2 × ZMod 2 × ZMod 2) ≃ (Fin 3 → ZMod 2) :=
    ⟨fun p ↦ ![p.1, p.2.1, p.2.2], fun f ↦ (f 0, f 1, f 2),
      fun ⟨_, _, _⟩ ↦ rfl, fun f ↦ funext fun i ↦ by fin_cases i <;> rfl⟩
  simp_rw [show ∀ vq : Fin 3 → ZMod 2, bitFlip3System.prob (0, vq) * Real.log
      (bitFlip3System.syndromeProbZ (0, vq) / bitFlip3System.partitionZ (0, vq)) =
      bitFlip3Weight vq * Real.log ((bitFlip3Weight vq + bitFlip3Weight (vq + fun _ ↦ 1)) /
        bitFlip3Weight vq) from fun vq ↦ by
    rw [bitFlip3_syndromeProbZ_eq, bitFlip3_partitionZ_eq]; simp [bitFlip3System, bitFlip3Prob]]
  rw [← e.sum_comp, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, show ∀ a b c : ZMod 2, e (a, b, c) = ![a, b, c] from
    fun _ _ _ ↦ rfl, add_one_vec3, bitFlip3Weight_eval, sum_zmod2]
  simp only [zero_add, show (1 : ZMod 2) + 1 = 0 from rfl, ↓reduceIte,
    show (1 : ZMod 2) ≠ 0 by decide]; norm_num; ring

private def bitFlip3SynEquiv : SyndromeSpace bitFlip3System.M ≃ (ZMod 2 × ZMod 2) where
  toFun := Quotient.lift (fun η : PhaseSpace 2 3 ↦ (η.2 0 + η.2 1, η.2 1 + η.2 2))
    fun _ _ h ↦ by
      obtain ⟨h01, h12⟩ := mem_symplecticPerp_bitFlip3_iff.mp
        ((Submodule.Quotient.eq _).mp (Quotient.sound h))
      have hz : ∀ w x y z : ZMod 2, w - x = y - z → w + y = x + z := by decide
      exact Prod.ext (hz _ _ _ _ h01) (hz _ _ _ _ h12)
  invFun p := Submodule.Quotient.mk (0, ![p.1 + p.2, p.2, 0])
  left_inv s := Submodule.Quotient.induction_on _ s fun v ↦
    (Submodule.Quotient.eq _).mpr <| mem_symplecticPerp_bitFlip3_iff.mpr <| by
      change (![(v.2 0 + v.2 1) + (v.2 1 + v.2 2), v.2 1 + v.2 2, 0] - v.2) 0 =
          (![(v.2 0 + v.2 1) + (v.2 1 + v.2 2), v.2 1 + v.2 2, 0] - v.2) 1 ∧
        (![(v.2 0 + v.2 1) + (v.2 1 + v.2 2), v.2 1 + v.2 2, 0] - v.2) 1 =
          (![(v.2 0 + v.2 1) + (v.2 1 + v.2 2), v.2 1 + v.2 2, 0] - v.2) 2
      simpa using (by decide : ∀ a b c : ZMod 2,
        (a + b) + (b + c) - a = (b + c) - b ∧ (b + c) - b = 0 - c) (v.2 0) (v.2 1) (v.2 2)
  right_inv p := Prod.ext ((by decide : ∀ a b : ZMod 2, a + b + b = a) p.1 p.2) (add_zero p.2)

private def bitFlip3Rep (s : SyndromeSpace bitFlip3System.M) : PhaseSpace 2 3 :=
  let ab := bitFlip3SynEquiv s; (0, ![ab.1 + ab.2, ab.2, 0])

private lemma bitFlip3_mldSuccessProb_eq : bitFlip3System.mldSuccessProb = 27 / 32 := by
  rw [bitFlip3System.mldSuccessProb_eq_sum_mldDecoder bitFlip3Rep bitFlip3SynEquiv.left_inv]
  have hval : ∀ s, bitFlip3System.probJoint bitFlip3Rep s
      (bitFlip3System.mldDecoder bitFlip3Rep s) =
      max (bitFlip3Weight (bitFlip3Rep s).2)
        (bitFlip3Weight ((bitFlip3Rep s).2 + fun _ ↦ 1)) := fun s ↦ by
    have hcoset (x : ZMod 2) : bitFlip3System.probJoint bitFlip3Rep s (Submodule.Quotient.mk
        ⟨(0, fun _ ↦ x), mem_symplecticPerp_bitFlip3_iff.mpr ⟨rfl, rfl⟩⟩) =
        bitFlip3Weight ((bitFlip3Rep s).2 + fun _ ↦ x) := by
      rw [bitFlip3System.probJoint_apply, bitFlip3System.partitionZLogical_mk,
        bitFlip3_partitionZ_eq]; simp [bitFlip3Rep]
    have h0 : bitFlip3System.probJoint bitFlip3Rep s 0 = bitFlip3Weight (bitFlip3Rep s).2 := by
      have hmk : (Submodule.Quotient.mk ⟨(0, fun _ : Fin 3 ↦ (0 : ZMod 2)),
          mem_symplecticPerp_bitFlip3_iff.mpr ⟨rfl, rfl⟩⟩ :
          LogicalSpace bitFlip3System.M) = 0 := rfl
      have hz : (fun _ : Fin 3 ↦ (0 : ZMod 2)) = 0 := rfl
      have hc0 := hcoset 0
      rwa [hmk, hz, add_zero] at hc0
    refine le_antisymm ?_ (max_le
      (h0 ▸ bitFlip3System.probJoint_le_mldDecoder bitFlip3Rep s 0)
      (hcoset 1 ▸ bitFlip3System.probJoint_le_mldDecoder bitFlip3Rep s _))
    refine Submodule.Quotient.induction_on _ (bitFlip3System.mldDecoder bitFlip3Rep s) fun w ↦ ?_
    rw [bitFlip3System.probJoint_apply, bitFlip3System.partitionZLogical_mk,
      bitFlip3_partitionZ_eq]; split_ifs
    · have hw2 : w.1.2 = (fun _ ↦ w.1.2 0) := by
        obtain ⟨h01, h12⟩ := mem_symplecticPerp_bitFlip3_iff.mp w.2
        ext i; fin_cases i <;> [rfl; exact h01.symm; exact (h01.trans h12).symm]
      rw [Prod.snd_add, hw2]
      rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (w.1.2 0) with h0 | h1
      · rw [h0, show (fun _ : Fin 3 ↦ (0 : ZMod 2)) = 0 from rfl, add_zero]
        exact le_max_left _ _
      · rw [h1]; exact le_max_right _ _
    · exact le_max_of_le_left (Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> positivity)
  simp_rw [hval, ← bitFlip3SynEquiv.symm.sum_comp, Fintype.sum_prod_type,
    show ∀ a b : ZMod 2, (bitFlip3Rep (bitFlip3SynEquiv.symm (a, b))).2 = ![a + b, b, 0] from
      fun _ _ ↦ by simp [bitFlip3Rep], add_one_vec3, bitFlip3Weight_eval, sum_zmod2]
  simp only [zero_add, add_zero, show (1 : ZMod 2) + 1 = 0 from rfl, ↓reduceIte,
    show (1 : ZMod 2) ≠ 0 by decide]; norm_num

/-- **Concrete non-vacuous 3-qubit bit-flip stabilizer code witness** (`d = 2`, `n = 3`, `k = 1`,
`K = 2`) under i.i.d. single-qubit bit-flip noise (`p = 1 / 4`): exhibits
`mldSuccessProb = 27 / 32`, explicit `S(Λ + B ‖ Λ) = H(L | S)`, and strict Eq. (11) positivity. -/
theorem exists_threeQubit_bitFlip_stabilizer_witness :
    ∃ (S : StabilizerQECSystem 2 3),
      S.logicalQudits = 1 ∧ S.toQECSystem.codeDim = 2 ∧
      S.mldSuccessProb = 27 / 32 ∧ 1 / 2 < S.mldSuccessProb ∧ S.mldSuccessProb < 1 ∧
      S.toQECSystem.aqecRelativeEntropy =
        (27 / 64 : ℝ) * Real.log (28 / 27) + (1 / 64 : ℝ) * Real.log 28 +
          (27 / 64 : ℝ) * Real.log (4 / 3) + (9 / 64 : ℝ) * Real.log 4 ∧
      0 < S.toQECSystem.aqecRelativeEntropy ∧ 0 < -Real.log S.mldSuccessProb ∧
      -Real.log S.mldSuccessProb ≤ S.toQECSystem.aqecRelativeEntropy ∧
      S.toQECSystem.aqecRelativeEntropy ≤
        binaryQuantumFano S.toQECSystem.codeDim (1 - S.mldSuccessProb) := by
  have hq : bitFlip3System.logicalQudits = 1 := by
    change 3 - Module.finrank (ZMod 2) bitFlip3Submodule = 1; rw [finrank_bitFlip3]
  have hdim : bitFlip3System.toQECSystem.codeDim = 2 := by
    rw [bitFlip3System.toQECSystem_codeDim, hq, pow_one]
  have hent_pos : 0 < bitFlip3System.toQECSystem.aqecRelativeEntropy := by
    rw [bitFlip3_aqecRelativeEntropy_eq]
    refine add_pos (add_pos (add_pos ?_ ?_) ?_) ?_ <;>
      exact mul_pos (by norm_num) (Real.log_pos (by norm_num))
  exact ⟨bitFlip3System, hq, hdim, bitFlip3_mldSuccessProb_eq,
    by rw [bitFlip3_mldSuccessProb_eq]; norm_num, by rw [bitFlip3_mldSuccessProb_eq]; norm_num,
    bitFlip3_aqecRelativeEntropy_eq, hent_pos,
    by rw [bitFlip3_mldSuccessProb_eq, neg_pos]; exact Real.log_neg (by norm_num) (by norm_num),
    bitFlip3System.neg_log_mldSuccessProb_le_aqecRelativeEntropy,
    bitFlip3System.aqecRelativeEntropy_le_binaryQuantumFano_mldSuccessProb⟩

end ConcreteWitness

end Papers.arxiv_2312_16991
