module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Selman Ipek, Cihan Okay, "The degenerate
   vertices of the $2$-qubit $\Lambda$-polytope and their update rules", arXiv:2312.10734 (v1),
   https://arxiv.org/abs/2312.10734v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_10734.ClassicalLifts

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Representative Vertices of $\Lambda_2$, Degeneracy Classification, and Full Clifford Group

This module proves that all eight representative expectation tableaux $T_1, \dots, T_8$ (together
with the alternative classical lift of $u_0$) are extreme points of $\Lambda_2$, computes their
exact active stabilizer facet counts ($30, 33, 21, 15, 21, 20, 17, 15$), classifies the six
degenerate ($T_1, T_2, T_3, T_5, T_6, T_7$) versus two non-degenerate ($T_4, T_8$) vertex classes,
shows that $\pi(T_4)$ and $\pi(T_8)$ lie in $\overline{\mathrm{MP}}$ without being extreme points
of $\overline{\mathrm{MP}}$, and establishes that the full two-qubit Clifford group
$\mathrm{Cl}_2 = \langle G, \mathrm{CNOT} \rangle \le U(4)$ normalizes the Pauli basis, bijects the
$60$ stabilizer projectors, and preserves $\Lambda_2$ and its extreme points, under standard Lean
axioms.

## Main declarations

- `nzPauliOfFin15`, `nzPauliEquivFin15`, `stabOfFin60`, `stabEquivFin60`, `stabCoeffInt`,
  `stabilizerCoeff_stabOfFin60`, `stabilizerLin_stabOfFin60`:
  explicit enumerations of the $15$ non-zero Pauli observables and $60$ stabilizer states together
  with the exact $60 \times 15$ integer incidence matrix.
- `lambda2RepT_mem_lambda2Set`, `lambda2RepT_mem_extremePoints`,
  `card_activeHalfspaces_lambda2RepT`, `u0PrintedLift_mem_extremePoints`,
  `card_activeHalfspaces_u0PrintedLift`,
  `lambda2RepT_liftTargetIdx_mem_lambda2Set_inter_classicalPolytopeSet`,
  `isDegenerateVertex_lambda2RepT`, `isNonDegenerateVertex_lambda2RepT_three`,
  `isNonDegenerateVertex_lambda2RepT_seven`:
  extremality, active-stabilizer facet counts, and degeneracy versus non-degeneracy of
  $T_1, \dots, T_8$.
- `piProj_lambda2RepT_three_mem_barMPSet_not_extreme`,
  `piProj_lambda2RepT_seven_mem_barMPSet_not_extreme`:
  proof that $\pi(T_4)$ and $\pi(T_8)$ belong to $\overline{\mathrm{MP}}$ as interior midpoints of
  distinct points of $\overline{\mathrm{MP}}$, hence are not extreme points of
  $\overline{\mathrm{MP}}$.
- `cnotMat`, `uCNOT`, `cnotPerm`, `cnotSign`, `uCNOT_conj_pauli2Op`, `fullCliffordGroup`,
  `localCliffordGroup_le_fullCliffordGroup`, `IsFullPauliNormalizer`,
  `exists_pauli2Op_conj_of_mem_fullCliffordGroup`, `cliffordActOp_pauliSubsetOp`,
  `fullCliffordActStabilizer`, `cliffordActOp_stabilizerProjector_of_mem_fullCliffordGroup`,
  `fullCliffordActStabilizer_bijective`,
  `cliffordActExpectation_mem_lambda2Set_iff_of_mem_fullCliffordGroup`,
  `cliffordActExpectation_image_lambda2Set_of_mem_fullCliffordGroup`,
  `cliffordActExpectation_mem_extremePoints_lambda2Set_iff`:
  the $\mathrm{CNOT}$ gate, full two-qubit Clifford group $\mathrm{Cl}_2$, Pauli normalizer action,
  and $\mathrm{Cl}_2$-invariance of $\Lambda_2$ and its vertices.

## Source correspondence

- `ClassInt-v32.tex` (`arXiv:2312.10734v1`):
  - Section 1 (lines 160–280), Equation (1): representative
    vertices $T_1, \dots, T_8$ of $\Lambda_2$, degeneracy of $T_1, T_2, T_3, T_5, T_6, T_7$,
    non-degeneracy of $T_4$ and $T_8$, and non-extremality of $\pi(T_4), \pi(T_8)$ in
    $\overline{\mathrm{MP}}$.
  - Section 2.1 (lines 328–395): full two-qubit Clifford group $\mathrm{Cl}_2$ acting on Pauli
    observables, stabilizer projectors, and $\Lambda_2$.
  - Section 5.2 (lines 2085–2191), Table 5: classical lifts $\tilde u_0,
    \tilde u_1, \tilde u_2, \tilde u_3$ realizing $T_3, T_5, T_6, T_7 \in \Lambda_2 \cap
    \mathrm{CL}$, together with extremality of the alternative $\alpha = (0, 0, 1, 1)$ lift of
    $u_0$.

## Formalization Notes

- For the Remark 5.2 binary selector $\alpha = (0, 0, 1, 1)$ printed on line 2185 for $u_0$,
  `u0PrintedLift_mem_extremePoints` and `card_activeHalfspaces_u0PrintedLift` verify that the
  resulting lift (`u0PrintedLift`) is also a degenerate extreme point of $\Lambda_2$ ($20$ active
  stabilizer facets, of type $T_6$), whereas $\alpha = (0, 0, 1, 0)$ yields Table 5(a) and $T_3$
  (`lambda2RepT 2`, $21$ active stabilizer facets).
-/

public section

namespace Papers.arxiv_2312_10734

open scoped Matrix

@[simp] private lemma zmod2_val_zero : (0 : ZMod 2).val = 0 := rfl
@[simp] private lemma zmod2_val_one : (1 : ZMod 2).val = 1 := rfl
@[simp] private lemma zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := rfl
@[simp] private lemma zmod2_val_two : (2 : ZMod 2).val = 0 := rfl
@[simp] private lemma zmod2_val_three : (3 : ZMod 2).val = 1 := rfl
@[simp] private lemma zmod2_val_four : (4 : ZMod 2).val = 0 := rfl

/-! ### 1. Explicit Enumerations of `NonZeroPauli` and `StabilizerParam` -/

/-- Canonical enumeration of the $15$ non-identity two-qubit Pauli observables (`0..2` Alice
$X, Y, Z$; `3..5` Bob $X, Y, Z$; `6..14` joint $A_i \otimes B_j$ in row-major order). -/
@[expose] def nzPauliOfFin15 : Fin 15 → NonZeroPauli
  | 0 => aliceLocalPauli 0
  | 1 => aliceLocalPauli 1
  | 2 => aliceLocalPauli 2
  | 3 => bobLocalPauli 0
  | 4 => bobLocalPauli 1
  | 5 => bobLocalPauli 2
  | 6 => jointNonLocalPauli 0 0
  | 7 => jointNonLocalPauli 0 1
  | 8 => jointNonLocalPauli 0 2
  | 9 => jointNonLocalPauli 1 0
  | 10 => jointNonLocalPauli 1 1
  | 11 => jointNonLocalPauli 1 2
  | 12 => jointNonLocalPauli 2 0
  | 13 => jointNonLocalPauli 2 1
  | 14 => jointNonLocalPauli 2 2

/-- `nzPauliOfFin15` is injective. -/
lemma nzPauliOfFin15_injective : Function.Injective nzPauliOfFin15 := by decide

/-- `nzPauliOfFin15` is bijective. -/
lemma nzPauliOfFin15_bijective : Function.Bijective nzPauliOfFin15 :=
  (Fintype.bijective_iff_injective_and_card nzPauliOfFin15).mpr
    ⟨nzPauliOfFin15_injective, by rw [Fintype.card_fin, card_nonZeroPauli]⟩

/-- Equivalence `Fin 15 ≃ NonZeroPauli` induced by `nzPauliOfFin15`. -/
noncomputable def nzPauliEquivFin15 : Fin 15 ≃ NonZeroPauli :=
  Equiv.ofBijective nzPauliOfFin15 nzPauliOfFin15_bijective

/-- Forward evaluation of `nzPauliEquivFin15`. -/
@[simp]
lemma nzPauliEquivFin15_apply (p : Fin 15) : nzPauliEquivFin15 p = nzPauliOfFin15 p := by rfl

private def maxIsoOfFin15 : Fin 15 → {I : Finset PauliIdx // IsMaxIsotropic I}
  | 0 => ⟨localIsoSubspace 0 0, isMaxIsotropic_localIsoSubspace 0 0⟩
  | 1 => ⟨localIsoSubspace 0 1, isMaxIsotropic_localIsoSubspace 0 1⟩
  | 2 => ⟨localIsoSubspace 0 2, isMaxIsotropic_localIsoSubspace 0 2⟩
  | 3 => ⟨localIsoSubspace 1 0, isMaxIsotropic_localIsoSubspace 1 0⟩
  | 4 => ⟨localIsoSubspace 1 1, isMaxIsotropic_localIsoSubspace 1 1⟩
  | 5 => ⟨localIsoSubspace 1 2, isMaxIsotropic_localIsoSubspace 1 2⟩
  | 6 => ⟨localIsoSubspace 2 0, isMaxIsotropic_localIsoSubspace 2 0⟩
  | 7 => ⟨localIsoSubspace 2 1, isMaxIsotropic_localIsoSubspace 2 1⟩
  | 8 => ⟨localIsoSubspace 2 2, isMaxIsotropic_localIsoSubspace 2 2⟩
  | 9 => ⟨nonLocalIsoSubspace 0, isMaxIsotropic_nonLocalIsoSubspace 0⟩
  | 10 => ⟨nonLocalIsoSubspace 1, isMaxIsotropic_nonLocalIsoSubspace 1⟩
  | 11 => ⟨nonLocalIsoSubspace 2, isMaxIsotropic_nonLocalIsoSubspace 2⟩
  | 12 => ⟨nonLocalIsoSubspace 3, isMaxIsotropic_nonLocalIsoSubspace 3⟩
  | 13 => ⟨nonLocalIsoSubspace 4, isMaxIsotropic_nonLocalIsoSubspace 4⟩
  | 14 => ⟨nonLocalIsoSubspace 5, isMaxIsotropic_nonLocalIsoSubspace 5⟩

private def maxIsoGenOfFin15 : Fin 15 → PauliIdx × PauliIdx
  | 0 => ((aliceLocalPauli 0).1, (bobLocalPauli 0).1)
  | 1 => ((aliceLocalPauli 0).1, (bobLocalPauli 1).1)
  | 2 => ((aliceLocalPauli 0).1, (bobLocalPauli 2).1)
  | 3 => ((aliceLocalPauli 1).1, (bobLocalPauli 0).1)
  | 4 => ((aliceLocalPauli 1).1, (bobLocalPauli 1).1)
  | 5 => ((aliceLocalPauli 1).1, (bobLocalPauli 2).1)
  | 6 => ((aliceLocalPauli 2).1, (bobLocalPauli 0).1)
  | 7 => ((aliceLocalPauli 2).1, (bobLocalPauli 1).1)
  | 8 => ((aliceLocalPauli 2).1, (bobLocalPauli 2).1)
  | 9 => nonLocalIsoGen 0
  | 10 => nonLocalIsoGen 1
  | 11 => nonLocalIsoGen 2
  | 12 => nonLocalIsoGen 3
  | 13 => nonLocalIsoGen 4
  | 14 => nonLocalIsoGen 5

private lemma isoSubspaceGens_maxIsoOfFin15 :
    ∀ q : Fin 15, isoSubspaceGens (maxIsoOfFin15 q).1 = maxIsoGenOfFin15 q
  | 0 => isoSubspaceGens_local 0 0
  | 1 => isoSubspaceGens_local 0 1
  | 2 => isoSubspaceGens_local 0 2
  | 3 => isoSubspaceGens_local 1 0
  | 4 => isoSubspaceGens_local 1 1
  | 5 => isoSubspaceGens_local 1 2
  | 6 => isoSubspaceGens_local 2 0
  | 7 => isoSubspaceGens_local 2 1
  | 8 => isoSubspaceGens_local 2 2
  | 9 => isoSubspaceGens_nonLocal 0
  | 10 => isoSubspaceGens_nonLocal 1
  | 11 => isoSubspaceGens_nonLocal 2
  | 12 => isoSubspaceGens_nonLocal 3
  | 13 => isoSubspaceGens_nonLocal 4
  | 14 => isoSubspaceGens_nonLocal 5

private lemma maxIsoOfFin15_injective : Function.Injective maxIsoOfFin15 := by
  have hsep : ∀ q1 q2 : Fin 15, q1 ≠ q2 →
      ∃ x ∈ (maxIsoOfFin15 q1).1, x ∉ (maxIsoOfFin15 q2).1 := by decide
  intro q1 q2 h
  by_contra hne
  obtain ⟨x, hx1, hx2⟩ := hsep q1 q2 hne
  exact hx2 (congrArg Subtype.val h ▸ hx1)

private def stabTupleOfFin60 (s : Fin 60) : Fin 15 × (ZMod 2 × ZMod 2) :=
  (⟨s.1 / 4, by omega⟩,
    (if (s.1 / 2) % 2 = 1 then 1 else 0, if s.1 % 2 = 1 then 1 else 0))

private lemma stabTupleOfFin60_injective : Function.Injective stabTupleOfFin60 := by decide

/-- Canonical enumeration of the $60$ two-qubit stabilizer state parameters (`4 * q + 2 * c1 + c2`
across the $15$ maximal isotropic subspaces and $4$ generator sign pairs). -/
noncomputable def stabOfFin60 (s : Fin 60) : StabilizerParam :=
  let t := stabTupleOfFin60 s
  stabilizerParamEquiv.symm (maxIsoOfFin15 t.1, t.2)

/-- `stabOfFin60` is injective. -/
lemma stabOfFin60_injective : Function.Injective stabOfFin60 := by
  intro s1 s2 h
  have h' := stabilizerParamEquiv.symm.injective h
  rcases Prod.mk.inj h' with ⟨hI, hc⟩
  exact stabTupleOfFin60_injective (Prod.ext (maxIsoOfFin15_injective hI) hc)

/-- `stabOfFin60` is bijective. -/
lemma stabOfFin60_bijective : Function.Bijective stabOfFin60 :=
  (Fintype.bijective_iff_injective_and_card stabOfFin60).mpr
    ⟨stabOfFin60_injective, by rw [Fintype.card_fin, card_stabilizerParam]⟩

/-- Equivalence `Fin 60 ≃ StabilizerParam` induced by `stabOfFin60`. -/
noncomputable def stabEquivFin60 : Fin 60 ≃ StabilizerParam :=
  Equiv.ofBijective stabOfFin60 stabOfFin60_bijective

/-- Forward evaluation of `stabEquivFin60`. -/
@[simp]
lemma stabEquivFin60_apply (s : Fin 60) : stabEquivFin60 s = stabOfFin60 s := by rfl

/-- Exact integer $60 \times 15$ incidence matrix `M_{s, p} ∈ {-1, 0, 1}` of stabilizer expectation
coefficients. -/
def stabCoeffInt (s : Fin 60) (p : Fin 15) : ℤ :=
  let t := stabTupleOfFin60 s
  let g := maxIsoGenOfFin15 t.1
  let c1 := t.2.1
  let c2 := t.2.2
  let a := (nzPauliOfFin15 p).1
  if a = g.1 then (-1 : ℤ) ^ c1.val
  else if a = g.2 then (-1 : ℤ) ^ c2.val
  else if a = g.1 + g.2 then (-1 : ℤ) ^ (c1 + c2 + pauliBeta g.1 g.2).val
  else 0

/-- Real cast of `stabCoeffInt s p` agrees with `stabilizerCoeff (stabOfFin60 s)`. -/
lemma stabilizerCoeff_stabOfFin60 (s : Fin 60) (p : Fin 15) :
    stabilizerCoeff (stabOfFin60 s) (nzPauliOfFin15 p).1 = (stabCoeffInt s p : ℝ) := by
  set t := stabTupleOfFin60 s
  set g := maxIsoGenOfFin15 t.1
  set a := (nzPauliOfFin15 p).1
  have ha0 : a ≠ 0 := (nzPauliOfFin15 p).2
  have hg_eq : isoSubspaceGens (maxIsoOfFin15 t.1).1 = g := isoSubspaceGens_maxIsoOfFin15 t.1
  obtain ⟨hIeq, hg1, hg2, hg12, _, _, _, _⟩ := isoSubspaceGens_spec (maxIsoOfFin15 t.1).2
  have hspec := mkStabilizerGamma_spec (maxIsoOfFin15 t.1).2 t.2.1 t.2.2
  dsimp only at hspec
  rw [hg_eq] at hIeq hg1 hg2 hg12 hspec
  have hsI : (stabOfFin60 s).I = (maxIsoOfFin15 t.1).1 := rfl
  have hsγ : (stabOfFin60 s).γ = mkStabilizerGamma (maxIsoOfFin15 t.1).1 t.2.1 t.2.2 := rfl
  rw [stabCoeffInt]
  change stabilizerCoeff (stabOfFin60 s) a =
    ↑(if a = g.1 then (-1 : ℤ) ^ t.2.1.val
      else if a = g.2 then (-1 : ℤ) ^ t.2.2.val
      else if a = g.1 + g.2 then (-1 : ℤ) ^ (t.2.1 + t.2.2 + pauliBeta g.1 g.2).val
      else 0)
  by_cases h1 : a = g.1
  · have hm : a ∈ (stabOfFin60 s).I := by rw [hsI, hIeq, h1]; simp
    rw [stabilizerCoeff_of_mem hm, hsγ, h1, hspec.2.1]
    simp
  · by_cases h2 : a = g.2
    · have hm : a ∈ (stabOfFin60 s).I := by rw [hsI, hIeq, h2]; simp
      rw [stabilizerCoeff_of_mem hm, hsγ, h2, hspec.2.2.1]
      simp [hg12.symm]
    · by_cases h3 : a = g.1 + g.2
      · have hm : a ∈ (stabOfFin60 s).I := by rw [hsI, hIeq, h3]; simp
        rw [stabilizerCoeff_of_mem hm, hsγ, h3, hspec.2.2.2.1]
        simp [hg1, hg2]
      · have hnm : a ∉ (stabOfFin60 s).I := by rw [hsI, hIeq]; simp [ha0, h1, h2, h3]
        conv_rhs => simp only [h1, h2, h3, ↓reduceIte]
        rw [stabilizerCoeff_of_notMem hnm, Int.cast_zero]

/-- Evaluation of `stabilizerLin (stabOfFin60 s)` as a `Fin 15` sum weighted by `stabCoeffInt`. -/
lemma stabilizerLin_stabOfFin60 (s : Fin 60) (x : ExpectationVec) :
    stabilizerLin (stabOfFin60 s) x =
      ∑ p : Fin 15, (stabCoeffInt s p : ℝ) * x (nzPauliOfFin15 p) := by
  rw [stabilizerLin_apply, ← nzPauliEquivFin15.sum_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [nzPauliEquivFin15_apply, stabilizerCoeff_stabOfFin60]

/-! ### 2. Extremality, Active Facet Counts, and Degeneracy of $T_1, \dots, T_8$ -/

private lemma stabilizerLin_of_intRep {x : ExpectationVec} {num : Fin 15 → ℤ} {den : ℤ}
    (hx : ∀ p : Fin 15, x (nzPauliOfFin15 p) = (num p : ℝ) / (den : ℝ)) (s : Fin 60) :
    stabilizerLin (stabOfFin60 s) x =
      ((∑ p : Fin 15, stabCoeffInt s p * num p : ℤ) : ℝ) / (den : ℝ) := by
  rw [stabilizerLin_stabOfFin60]
  have hterm : ∀ p : Fin 15,
      (stabCoeffInt s p : ℝ) * x (nzPauliOfFin15 p) =
        ((stabCoeffInt s p * num p : ℤ) : ℝ) / (den : ℝ) := fun p => by
    rw [hx p, Int.cast_mul, mul_div_assoc]
  simp_rw [hterm, ← Finset.sum_div, Int.cast_sum]

private lemma mem_lambda2Set_of_intRep {x : ExpectationVec} {num : Fin 15 → ℤ} {den : ℤ}
    (hden : 0 < den)
    (hx : ∀ p : Fin 15, x (nzPauliOfFin15 p) = (num p : ℝ) / (den : ℝ))
    (hdot : ∀ s : Fin 60, -den ≤ ∑ p : Fin 15, stabCoeffInt s p * num p) :
    x ∈ lambda2Set := by
  rw [lambda2Set_def, Convex.mem_polyhedron_iff]
  intro h hh
  obtain ⟨st, rfl⟩ := (mem_lambda2Halfspaces_iff h).mp hh
  obtain ⟨s, rfl⟩ := stabOfFin60_bijective.2 st
  rw [stabilizerHalfspace_rhs, stabilizerHalfspace_lin, stabilizerLin_of_intRep hx s]
  have hdenR : (0 : ℝ) < (den : ℝ) := Int.cast_pos.mpr hden
  rw [le_div_iff₀ hdenR, neg_one_mul, ← Int.cast_neg]
  exact Int.cast_le.mpr (hdot s)

private lemma card_activeHalfspaces_of_intRep {x : ExpectationVec} {num : Fin 15 → ℤ} {den : ℤ}
    (hden : 0 < den)
    (hx : ∀ p : Fin 15, x (nzPauliOfFin15 p) = (num p : ℝ) / (den : ℝ)) :
    (Convex.activeHalfspaces lambda2Halfspaces x).card =
      (Finset.univ.filter (fun s : Fin 60 =>
        (∑ p : Fin 15, stabCoeffInt s p * num p) = -den)).card := by
  classical
  let f : Fin 60 → Convex.AffineHalfspace ℝ ExpectationVec :=
    fun s => stabilizerHalfspace (stabOfFin60 s)
  have hf_inj : Function.Injective f :=
    stabilizerHalfspace_injective.comp stabOfFin60_injective
  have hdenR : (den : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hden.ne'
  have heq :
      Convex.activeHalfspaces lambda2Halfspaces x =
        (Finset.univ.filter (fun s : Fin 60 =>
          (∑ p : Fin 15, stabCoeffInt s p * num p) = -den)).image f := by
    ext h
    simp only [Convex.mem_activeHalfspaces_iff, mem_lambda2Halfspaces_iff, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and, f]
    constructor
    · rintro ⟨⟨st, rfl⟩, hlin⟩
      obtain ⟨s, rfl⟩ := stabOfFin60_bijective.2 st
      refine ⟨s, ?_, rfl⟩
      rw [stabilizerHalfspace_lin, stabilizerHalfspace_rhs, stabilizerLin_of_intRep hx s,
        div_eq_iff hdenR, neg_one_mul, ← Int.cast_neg] at hlin
      exact Int.cast_inj.mp hlin
    · rintro ⟨s, hdot, rfl⟩
      refine ⟨⟨stabOfFin60 s, rfl⟩, ?_⟩
      rw [stabilizerHalfspace_lin, stabilizerHalfspace_rhs, stabilizerLin_of_intRep hx s, hdot,
        Int.cast_neg, neg_div_self hdenR]
  rw [heq, Finset.card_image_of_injective _ hf_inj]

private lemma mem_extremePoints_lambda2Set_of_intRep {x : ExpectationVec}
    {num : Fin 15 → ℤ} {den : ℤ} {chosen : Fin 15 → Fin 60}
    {invMat : Fin 15 → Fin 15 → ℤ} {invD : ℤ}
    (hden : 0 < den) (hinvD : 0 < invD)
    (hx : ∀ p : Fin 15, x (nzPauliOfFin15 p) = (num p : ℝ) / (den : ℝ))
    (hdot : ∀ s : Fin 60, -den ≤ ∑ p : Fin 15, stabCoeffInt s p * num p)
    (hact : ∀ r : Fin 15, (∑ p : Fin 15, stabCoeffInt (chosen r) p * num p) = -den)
    (hinv : ∀ p q : Fin 15,
      (∑ r : Fin 15, invMat p r * stabCoeffInt (chosen r) q) = if p = q then invD else 0) :
    x ∈ lambda2Set.extremePoints ℝ := by
  rw [lambda2Set_def, Convex.mem_extremePoints_polyhedron_iff_iInf_ker_eq_bot]
  refine ⟨?_, ?_⟩
  · rw [← lambda2Set_def]
    exact mem_lambda2Set_of_intRep hden hx hdot
  · rw [Submodule.eq_bot_iff]
    intro w hw
    simp only [Submodule.mem_iInf, Convex.mem_activeHalfspaces_iff, LinearMap.mem_ker,
      and_imp] at hw
    have hdenR : (den : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hden.ne'
    have hinvDR : (invD : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hinvD.ne'
    have hrow : ∀ r : Fin 15,
        ∑ q : Fin 15, (stabCoeffInt (chosen r) q : ℝ) * w (nzPauliOfFin15 q) = 0 := by
      intro r
      have htight : (stabilizerHalfspace (stabOfFin60 (chosen r))).lin x =
          (stabilizerHalfspace (stabOfFin60 (chosen r))).rhs := by
        rw [stabilizerHalfspace_lin, stabilizerHalfspace_rhs,
          stabilizerLin_of_intRep hx (chosen r), hact r, Int.cast_neg, neg_div_self hdenR]
      have hker := hw (stabilizerHalfspace (stabOfFin60 (chosen r)))
        ((mem_lambda2Halfspaces_iff _).mpr ⟨_, rfl⟩) htight
      rwa [stabilizerHalfspace_lin, stabilizerLin_stabOfFin60] at hker
    have hwp : ∀ p : Fin 15, w (nzPauliOfFin15 p) = 0 := by
      intro p
      have hsum0 :
          ∑ r : Fin 15, (invMat p r : ℝ) *
            (∑ q : Fin 15, (stabCoeffInt (chosen r) q : ℝ) * w (nzPauliOfFin15 q)) = 0 := by
        refine Finset.sum_eq_zero fun r _ => ?_
        rw [hrow r, mul_zero]
      have hswap :
          (∑ r : Fin 15, (invMat p r : ℝ) *
            (∑ q : Fin 15, (stabCoeffInt (chosen r) q : ℝ) * w (nzPauliOfFin15 q))) =
          ∑ q : Fin 15,
            ((∑ r : Fin 15, invMat p r * stabCoeffInt (chosen r) q : ℤ) : ℝ) *
              w (nzPauliOfFin15 q) := by
        simp only [Finset.mul_sum, ← mul_assoc]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [← Finset.sum_mul, Int.cast_sum]
        congr 1
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Int.cast_mul]
      rw [hswap] at hsum0
      simp_rw [hinv p] at hsum0
      have hsingle :
          (∑ q : Fin 15, ((if p = q then invD else 0 : ℤ) : ℝ) * w (nzPauliOfFin15 q)) =
            (invD : ℝ) * w (nzPauliOfFin15 p) := by
        rw [Finset.sum_eq_single p]
        · simp
        · intro q _ hqp; simp [hqp.symm]
        · intro hp; exact absurd (Finset.mem_univ p) hp
      rw [hsingle] at hsum0
      exact (mul_eq_zero.mp hsum0).resolve_left hinvDR
    ext a
    obtain ⟨p, rfl⟩ := nzPauliOfFin15_bijective.2 a
    exact hwp p

private noncomputable def targetVec : Fin 9 → ExpectationVec
  | 0 => lambda2RepT 0
  | 1 => lambda2RepT 1
  | 2 => lambda2RepT 2
  | 3 => lambda2RepT 3
  | 4 => lambda2RepT 4
  | 5 => lambda2RepT 5
  | 6 => lambda2RepT 6
  | 7 => lambda2RepT 7
  | 8 => u0PrintedLift

private def targetVecDen : Fin 9 → ℤ := ![1, 1, 2, 2, 2, 2, 3, 4, 2]

private def targetVecNum : Fin 9 → Fin 15 → ℤ
  | 0 => ![0, 1, 1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0]
  | 1 => ![0, 0, 1, 0, 0, 1, 1, 1, 0, 1, -1, 0, 0, 0, 1]
  | 2 => ![-1, 0, 2, -1, -1, 1, 2, 0, 0, 1, -1, -1, -1, -1, 1]
  | 3 => ![0, -1, 0, 1, -1, 1, 1, 1, 1, 0, 0, 0, 1, 1, 1]
  | 4 => ![-1, 1, -1, -1, -1, -1, 2, 0, 0, 0, -2, 0, 0, 0, 2]
  | 5 => ![-1, -1, 0, -2, 1, 1, 1, 0, 0, 1, -2, 0, 0, -1, 1]
  | 6 => ![-1, -2, 2, -2, 1, 2, 2, 1, 0, 1, -2, -1, -1, 0, 3]
  | 7 => ![3, 1, 3, 3, 2, 2, 2, 3, 1, 2, -1, -1, 2, 1, 3]
  | 8 => ![0, 1, 1, 0, -2, 0, 2, 0, 0, 1, -1, -1, -1, -1, 1]

private lemma targetVec_eq_intRep (idx : Fin 9) (p : Fin 15) :
    targetVec idx (nzPauliOfFin15 p) = (targetVecNum idx p : ℝ) / (targetVecDen idx : ℝ) := by
  fin_cases idx
  · fin_cases p <;> simp [targetVec, targetVecNum, targetVecDen, nzPauliOfFin15]
  · fin_cases p <;> simp [targetVec, targetVecNum, targetVecDen, nzPauliOfFin15]
  · fin_cases p <;> simp [targetVec, targetVecNum, targetVecDen, nzPauliOfFin15]
  · fin_cases p <;> simp [targetVec, targetVecNum, targetVecDen, nzPauliOfFin15]
  · fin_cases p <;> simp [targetVec, targetVecNum, targetVecDen, nzPauliOfFin15]
  · fin_cases p <;> simp [targetVec, targetVecNum, targetVecDen, nzPauliOfFin15]
  · fin_cases p <;> simp [targetVec, targetVecNum, targetVecDen, nzPauliOfFin15]
  · fin_cases p <;> simp [targetVec, targetVecNum, targetVecDen, nzPauliOfFin15] <;> norm_num
  · fin_cases p <;>
      simp [targetVec, u0PrintedLift_def, u0AlphaPrinted_def, Fin.sum_univ_four,
        targetVecNum, targetVecDen, nzPauliOfFin15] <;> norm_num

private def chosenStabIdx : Fin 9 → Fin 15 → Fin 60
  | 0 => ![1, 2, 5, 6, 9, 10, 14, 15, 18, 22, 26, 27, 30, 34, 50]
  | 1 => ![1, 2, 5, 6, 9, 11, 13, 14, 16, 19, 21, 26, 27, 30, 33]
  | 2 => ![1, 2, 4, 9, 14, 16, 23, 26, 27, 30, 34, 37, 41, 44, 50]
  | 3 => ![1, 6, 9, 13, 16, 21, 25, 30, 33, 38, 41, 47, 51, 55, 59]
  | 4 => ![1, 2, 4, 8, 14, 16, 19, 22, 24, 28, 33, 34, 37, 41, 44]
  | 5 => ![0, 2, 5, 9, 12, 16, 19, 21, 24, 31, 33, 37, 42, 44, 54]
  | 6 => ![2, 5, 9, 12, 16, 21, 26, 31, 33, 34, 37, 41, 44, 50, 58]
  | 7 => ![3, 6, 11, 13, 19, 23, 27, 31, 34, 38, 41, 47, 51, 55, 59]
  | 8 => ![1, 2, 4, 6, 14, 16, 23, 27, 28, 34, 37, 41, 44, 50, 54]

private def invDen : Fin 9 → ℤ := ![4, 4, 4, 4, 8, 4, 6, 8, 4]

private def invMatInt : Fin 9 → Fin 15 → Fin 15 → ℤ
  | 0 =>
    ![![1, -1, -1, -1, 1, -1, -1, -1, 0, 2, 1, -1, 0, 0, 2],
      ![0, 0, 0, 0, 0, 0, -2, -2, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -2, 0, 0, 0],
      ![-1, 1, -1, -1, 1, -1, -1, -1, 0, 2, 1, -1, 0, 0, 2],
      ![1, -1, -3, 1, 1, -1, -1, -1, 0, 2, 1, -1, 0, 0, 2],
      ![1, -1, -1, -1, -1, 1, -1, -1, 0, 2, 1, -1, 0, 0, 2],
      ![-2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, -2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, -2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![-1, 1, -1, -1, 1, -1, -3, 1, 0, 2, 1, -1, 0, 0, 2],
      ![1, -1, -3, 1, 1, -1, 1, 1, -4, 2, 1, -1, 0, 0, 2],
      ![1, -1, -1, -1, -1, 1, 1, 1, 0, -2, 1, -1, 0, 0, 2],
      ![-1, 1, -1, -1, 1, -1, -1, -1, 0, 2, -1, 1, 0, 0, 2],
      ![1, -1, -3, 1, 1, -1, -1, -1, 0, 2, 3, 1, -4, 0, 2],
      ![1, -1, -1, -1, -1, 1, -1, -1, 0, 2, 3, 1, 0, -4, 2]]
  | 1 =>
    ![![1, -1, 1, -1, 0, 0, -1, 1, 1, -1, 0, 0, 0, 0, 0],
      ![-1, 1, 1, -1, 0, 0, 1, -1, 1, -1, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -2, 0, 0],
      ![-1, 1, 1, -1, 0, 0, -1, 1, 1, -1, 0, 0, 0, 0, 0],
      ![1, -1, -1, 1, 0, 0, -1, 1, 1, -1, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, -2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![-2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, -2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![1, -1, 1, -1, -2, 2, -1, 1, 1, -1, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, -2, -2, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0],
      ![-1, 1, 1, -1, 2, 2, 1, -1, 1, -1, -4, 0, 0, 0, 0],
      ![-1, 1, 1, -1, 0, 0, -1, 1, 1, -1, 0, -2, 2, 0, 0],
      ![1, -1, -1, 1, 0, 0, -1, 1, 1, -1, 0, 2, 2, -4, 0],
      ![0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, -2, -2, 0, -4]]
  | 2 =>
    ![![1, -1, 1, 1, 0, -1, -1, 1, -1, 0, 0, 0, 0, 1, 1],
      ![0, 0, 0, 0, -2, 0, -2, 2, 0, 0, -2, 2, 0, 0, 2],
      ![0, 0, 0, 0, 0, 0, 0, -2, -2, 0, 0, 0, 0, 0, 0],
      ![-1, 1, 1, 1, 0, -1, -1, 1, -1, 0, 0, 0, 0, 1, 1],
      ![1, 1, 1, -1, 0, 1, 1, -1, -1, 2, 0, 0, -2, -1, 1],
      ![-1, -1, 1, -1, 2, 1, -1, -1, 1, -2, 2, -2, 2, -1, -1],
      ![-2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![-2, 0, 2, 0, 0, 0, 0, 0, 2, -2, 0, 0, 2, 0, -2],
      ![2, 0, 0, -2, -2, -2, 0, 2, -2, 2, -2, 2, -2, 2, 2],
      ![-1, 1, 1, 1, -2, -1, 1, -1, -1, 0, 2, -2, 0, 1, -1],
      ![-1, -1, -1, 1, 2, 3, 1, -1, 1, -2, 2, -2, 2, 1, -3],
      ![-1, -1, 1, -1, 0, 1, 1, 1, 1, -2, 0, 0, 2, -1, 1],
      ![-1, 1, 1, 1, 0, -1, -1, -1, 1, 0, 0, 0, 0, 1, 1],
      ![1, 1, 1, -1, 0, 1, 1, 1, 1, -2, 0, 0, -2, -1, 1],
      ![-1, -1, 1, -1, 2, 1, -1, 1, 3, -2, -2, -2, 2, -1, -1]]
  | 3 =>
    ![![0, -2, 2, 0, 2, -2, 0, 0, 0, 0, 0, -2, 2, 0, 0],
      ![-2, -1, 1, 1, 2, 1, 1, -1, -2, 1, 1, -1, 0, 0, 1],
      ![0, 0, 0, -2, 2, 0, 2, -2, 0, 0, 0, -2, 0, 2, 0],
      ![-2, -1, 1, -1, 2, -1, -1, -1, 0, -1, 1, -1, 2, 0, 1],
      ![0, 1, 1, -1, 2, -1, 1, 1, 0, -1, -1, -1, 0, 0, 1],
      ![0, -1, -1, -1, 2, -1, 1, -1, -2, 1, -1, -1, 0, 2, 1],
      ![-2, -1, 1, 1, 0, -1, 1, 1, 0, 1, -1, -1, 0, 0, -1],
      ![0, -1, -1, -1, 0, 1, 1, 1, 0, -1, -1, 1, -2, 0, 1],
      ![0, -1, -1, 1, 0, -1, -1, 1, 2, -1, 1, -1, 2, -2, -1],
      ![0, 0, 0, -2, 0, 2, 2, 0, -2, 2, 0, 0, -2, 0, 0],
      ![2, 0, -2, 0, 0, 0, -2, 0, 2, 0, 0, 2, 0, 0, -2],
      ![-2, 0, 2, 2, 0, -2, 0, 0, 0, 0, 2, 0, 0, -2, 0],
      ![2, 1, -1, -1, 0, 1, -1, -1, 0, 1, -1, -1, -2, 2, -1],
      ![0, 1, 1, 1, 0, -1, -1, -1, 0, -1, -1, 1, 0, -2, 1],
      ![0, 1, 1, -1, 0, 1, 1, -1, -2, -1, 1, -1, 0, 0, -1]]
  | 4 =>
    ![![3, -1, 2, 2, 2, 1, 1, -2, 2, -2, 1, 1, -2, -2, -2],
      ![1, 1, -2, 2, -2, 3, -1, -2, 2, -2, -1, -1, 2, -2, -2],
      ![-1, -1, -2, 2, -2, 1, 1, 2, 2, 2, 1, -3, 2, 2, -2],
      ![-1, 3, 2, 2, 2, 1, 1, -2, 2, -2, 1, 1, -2, -2, -2],
      ![-1, -1, 2, -2, 2, 1, -3, 2, -2, 2, 1, 1, -2, 2, 2],
      ![-1, -1, -2, 2, -2, 1, 1, 2, 2, 2, -3, 1, 2, 2, -2],
      ![-4, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![-2, 2, 4, 0, -4, -2, 2, 0, 0, 0, -2, -2, 4, 0, 0],
      ![-2, 2, 0, 4, 0, -2, -2, 0, -4, 0, 2, -2, 0, 0, 4],
      ![-2, 2, 4, 0, -4, -2, 2, 0, 0, 0, 2, 2, -4, 0, 0],
      ![0, 0, 0, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0],
      ![-2, -2, 0, 0, 0, -2, 2, -4, 0, 4, -2, 2, 0, 4, 0],
      ![2, -2, 0, -4, 0, -2, -2, 0, 4, 0, -2, 2, 0, 0, 4],
      ![2, 2, 0, 0, 0, -2, 2, -4, 0, 4, -2, 2, 0, -4, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, -4, 0, 0, 0]]
  | 5 =>
    ![![0, -1, 1, 2, 2, -1, 0, -1, -1, -2, -1, 1, 1, 1, 1],
      ![-2, -1, 1, 0, 2, 1, 0, 1, 1, 0, -1, 1, -1, -1, 1],
      ![-2, -2, 0, 0, 2, 0, 2, 0, 2, -2, 0, 0, 0, -2, 2],
      ![2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![2, 1, -1, 0, -2, 1, -2, -1, -1, 0, 1, -1, 1, 1, -1],
      ![0, -1, 1, -2, 0, 1, 0, -1, 1, 0, -1, 1, 1, -1, -1],
      ![2, -1, -1, -2, -2, 1, 0, 1, 1, 2, 1, -1, -1, -1, -1],
      ![-2, -2, -2, 2, 4, -2, 2, 0, 0, -2, -2, 2, 0, 0, 2],
      ![0, 0, 0, 0, 2, -2, 0, 0, -2, -2, 0, 0, 0, 2, 2],
      ![0, -1, -1, 0, 2, -1, 0, -1, -1, 0, 1, -1, 1, 1, -1],
      ![0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0],
      ![-2, 0, 0, 2, 2, 0, 0, -2, 0, 0, 0, 0, -2, 0, 2],
      ![0, 0, 0, 0, -2, 0, -2, 0, 2, 2, 0, 0, 0, 2, -2],
      ![0, -1, -1, 0, 0, 1, 0, -1, 1, 2, 1, -1, 1, -1, 1],
      ![-2, -1, -1, 2, 2, -1, 2, 1, 1, -2, -3, -1, -1, -1, 3]]
  | 6 =>
    ![![-2, 2, 2, 1, 1, -2, 1, -1, 1, 1, 1, -1, 2, -1, -3],
      ![-1, 1, -2, 2, 2, 2, -1, 1, -1, -1, 2, 1, -2, 1, 0],
      ![1, 2, -1, 1, 1, -2, -2, -1, 1, -2, 1, -1, -1, -1, 0],
      ![2, 1, 1, 2, -1, -1, 2, -2, -1, -1, 2, -2, 1, 1, 0],
      ![-1, -2, 1, -1, 2, -1, 2, -2, 2, 2, -1, -2, 1, 1, -3],
      ![1, 2, -1, 1, 1, -2, -2, -1, -2, 1, 1, -1, -1, -1, 0],
      ![-2, -1, -1, 1, -2, 1, 1, -1, -2, -2, 1, -1, -1, 2, 3],
      ![-1, -2, 1, 2, -1, -1, -1, 1, -1, -1, 2, 1, 1, -2, 0],
      ![-3, 0, -3, 0, 0, 0, 3, 0, 3, 0, 0, 0, 3, 0, -3],
      ![-1, -2, 1, 2, -1, -1, -1, 1, 2, 2, -4, 1, 1, -2, 0],
      ![2, 1, 1, -1, 2, -1, -1, 1, -1, -1, -1, 1, 1, -2, 3],
      ![-2, -1, -1, 1, 1, -2, 1, 2, 1, -2, 1, 2, -1, 2, 0],
      ![1, -1, 2, 1, -2, 1, -2, -1, -2, 1, 1, -1, 2, 2, 0],
      ![0, 0, 0, 0, 3, -3, 0, 3, 3, 0, 0, -3, 0, 0, -3],
      ![0, 0, 0, 0, 0, 0, 0, 0, -3, -3, 0, 0, 0, 0, 0]]
  | 7 =>
    ![![-3, -3, -2, 2, -1, 3, 1, -2, 1, 1, -1, -1, 2, -1, -2],
      ![-1, -1, 2, 2, -3, -3, -1, 2, -1, 3, 1, 1, -2, 1, -2],
      ![1, 1, -2, 2, 3, -1, -3, -2, -3, 1, -1, -1, -2, -1, 2],
      ![-3, 1, 2, -2, -1, -1, -3, 2, 1, 1, -1, -1, -2, 3, -2],
      ![-2, 2, 0, 0, -2, 2, 2, -4, 2, -2, -2, 2, 0, -2, 0],
      ![2, 2, -4, 0, 2, -2, -2, 0, 2, -2, 2, -2, 0, -2, 0],
      ![2, -2, 0, 0, -2, 2, -2, 0, 2, 2, -2, -2, 0, 2, -4],
      ![1, -3, 2, -2, -1, -1, 1, -2, 1, -3, -1, 3, -2, -1, 2],
      ![-1, -1, 2, 2, 1, 1, -1, -2, 3, -1, 1, -3, 2, -3, -2],
      ![2, -2, 0, -4, -2, -2, 2, 0, -2, 2, 2, 2, 0, -2, 0],
      ![-3, 1, 2, 2, 3, -1, 1, -2, 1, 1, -1, 3, -2, -1, -2],
      ![1, 1, -2, 2, -1, 3, -3, 2, 1, 1, 3, -1, -2, -1, -2],
      ![-2, 2, 0, 0, 2, -2, 2, 0, -2, 2, -2, -2, -4, 2, 0],
      ![-1, 3, -2, 2, 1, 1, -1, 2, -1, -1, -3, 1, -2, -3, 2],
      ![1, 1, -2, -2, -1, -1, 1, 2, -3, -3, 3, -1, 2, -1, -2]]
  | 8 =>
    ![![2, 0, 2, 0, 0, 0, 0, -2, -2, 0, 0, -2, 0, 2, 0],
      ![0, 1, 1, 0, -2, 1, -1, -1, -2, -1, 1, -1, -1, 2, 1],
      ![0, -1, -1, 0, 0, -1, -1, -1, 2, -1, 1, 1, 1, 0, -1],
      ![0, 2, 2, 0, 0, 0, 0, -2, -2, 0, 0, -2, 0, 2, 0],
      ![0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![-2, -2, -2, -2, 2, 0, -2, 2, 4, 2, -2, 4, 0, -2, 0],
      ![-2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![-2, 0, 0, -2, 0, 0, 0, 2, 2, 0, 0, 2, 0, -2, 0],
      ![0, 0, 2, 2, -2, -2, 0, -2, -2, 0, 0, 0, 2, 0, 2],
      ![0, 1, 1, 0, -2, -1, 1, -1, 0, 1, -1, -1, 1, 0, -1],
      ![0, -1, -3, -2, 2, 3, 1, 1, 2, 1, -1, 1, 1, -2, -1],
      ![-2, -1, -1, -2, 0, 1, 1, 1, 2, 1, -1, 3, -1, 0, 1],
      ![0, 1, 1, 0, 0, -1, -1, 1, 0, -1, 1, -1, 1, 2, -1],
      ![0, 1, -1, -2, 0, 1, 1, 1, 2, 1, -1, -1, -1, 0, 1],
      ![-2, -1, -1, -2, 2, 1, -1, 3, 2, -1, -3, 3, -1, -2, 1]]

private lemma targetVec_intChecks :
    (∀ idx : Fin 9, 0 < targetVecDen idx) ∧
      (∀ idx : Fin 9, 0 < invDen idx) ∧
      (∀ idx : Fin 9, ∀ s : Fin 60,
        -targetVecDen idx ≤ ∑ p : Fin 15, stabCoeffInt s p * targetVecNum idx p) ∧
      (∀ idx : Fin 9, ∀ r : Fin 15,
        (∑ p : Fin 15, stabCoeffInt (chosenStabIdx idx r) p * targetVecNum idx p) =
          -targetVecDen idx) ∧
      (∀ idx : Fin 9, ∀ p q : Fin 15,
        (∑ r : Fin 15, invMatInt idx p r * stabCoeffInt (chosenStabIdx idx r) q) =
          if p = q then invDen idx else 0) := by
  decide

private lemma targetVec_mem_extremePoints (idx : Fin 9) :
    targetVec idx ∈ lambda2Set.extremePoints ℝ := by
  have hc := targetVec_intChecks
  exact mem_extremePoints_lambda2Set_of_intRep (hc.1 idx) (hc.2.1 idx)
    (targetVec_eq_intRep idx) (hc.2.2.1 idx) (hc.2.2.2.1 idx) (hc.2.2.2.2 idx)

private lemma card_activeHalfspaces_targetVec (idx : Fin 9) :
    (Convex.activeHalfspaces lambda2Halfspaces (targetVec idx)).card =
      ![30, 33, 21, 15, 21, 20, 17, 15, 20] idx := by
  rw [card_activeHalfspaces_of_intRep (targetVec_intChecks.1 idx) (targetVec_eq_intRep idx)]
  fin_cases idx <;> decide

/-- All eight representative tableaux `lambda2RepT 0..7` ($T_1, \dots, T_8$) are extreme points of
$\Lambda_2$. -/
theorem lambda2RepT_mem_extremePoints (k : Fin 8) :
    lambda2RepT k ∈ lambda2Set.extremePoints ℝ := by
  have h := targetVec_mem_extremePoints ⟨k.1, by omega⟩
  fin_cases k <;> exact h

/-- All eight representative tableaux `lambda2RepT 0..7` belong to $\Lambda_2$. -/
lemma lambda2RepT_mem_lambda2Set (k : Fin 8) : lambda2RepT k ∈ lambda2Set :=
  (lambda2RepT_mem_extremePoints k).1

/-- Exact counts of active stabilizer halfspaces of $\Lambda_2$ at `lambda2RepT 0..7`:
$30, 33, 21, 15, 21, 20, 17, 15$. -/
theorem card_activeHalfspaces_lambda2RepT (k : Fin 8) :
    (Convex.activeHalfspaces lambda2Halfspaces (lambda2RepT k)).card =
      ![30, 33, 21, 15, 21, 20, 17, 15] k := by
  have h := card_activeHalfspaces_targetVec ⟨k.1, by omega⟩
  fin_cases k <;> exact h

/-- The classical lift `u0PrintedLift` induced by $\alpha = (0, 0, 1, 1)$ is also an extreme point
of $\Lambda_2$. -/
theorem u0PrintedLift_mem_extremePoints :
    u0PrintedLift ∈ lambda2Set.extremePoints ℝ :=
  targetVec_mem_extremePoints 8

/-- `u0PrintedLift` has $20$ active stabilizer halfspaces in $\Lambda_2$. -/
theorem card_activeHalfspaces_u0PrintedLift :
    (Convex.activeHalfspaces lambda2Halfspaces u0PrintedLift).card = 20 :=
  card_activeHalfspaces_targetVec 8

/-- The four lifted representatives `lambda2RepT 2, 4, 5, 6` ($T_3, T_5, T_6, T_7$) lie in
$\Lambda_2 \cap \mathrm{CL}$. -/
theorem lambda2RepT_liftTargetIdx_mem_lambda2Set_inter_classicalPolytopeSet (i : Fin 4) :
    lambda2RepT (liftTargetIdx i) ∈ lambda2Set ∩ classicalPolytopeSet :=
  ⟨lambda2RepT_mem_lambda2Set (liftTargetIdx i),
    (lambda2RepT_liftTargetIdx_mem_classicalPolytopeSet_and_piProj i).1⟩

/-- Each of the six vertex types $T_1, T_2, T_3, T_5, T_6, T_7$ (`k ∈ {0, 1, 2, 4, 5, 6}`) is a
degenerate vertex of $\Lambda_2$ ($> 15$ active stabilizer facets). -/
theorem isDegenerateVertex_lambda2RepT {k : Fin 8} (hk : k ≠ 3 ∧ k ≠ 7) :
    IsDegenerateVertex lambda2Halfspaces (lambda2RepT k) := by
  rw [isDegenerateVertex_iff, ← lambda2Set_def, finrank_expectationVec,
    card_activeHalfspaces_lambda2RepT]
  refine ⟨lambda2RepT_mem_extremePoints k, ?_⟩
  fin_cases k
  · decide
  · decide
  · decide
  · exact absurd rfl hk.1
  · decide
  · decide
  · decide
  · exact absurd rfl hk.2

/-- $T_4$ (`lambda2RepT 3`) is a non-degenerate vertex of $\Lambda_2$ ($15$ active stabilizer
facets). -/
theorem isNonDegenerateVertex_lambda2RepT_three :
    IsNonDegenerateVertex lambda2Halfspaces (lambda2RepT 3) := by
  rw [isNonDegenerateVertex_iff, ← lambda2Set_def, finrank_expectationVec,
    card_activeHalfspaces_lambda2RepT]
  exact ⟨lambda2RepT_mem_extremePoints 3, rfl⟩

/-- $T_8$ (`lambda2RepT 7`) is a non-degenerate vertex of $\Lambda_2$ ($15$ active stabilizer
facets). -/
theorem isNonDegenerateVertex_lambda2RepT_seven :
    IsNonDegenerateVertex lambda2Halfspaces (lambda2RepT 7) := by
  rw [isNonDegenerateVertex_iff, ← lambda2Set_def, finrank_expectationVec,
    card_activeHalfspaces_lambda2RepT]
  exact ⟨lambda2RepT_mem_extremePoints 7, rfl⟩

/-! ### 3. Non-Extremality of $\pi(T_4)$ and $\pi(T_8)$ in $\overline{\mathrm{MP}}$ -/

private lemma notMem_merminVertexFinset_of_abs_ne_zero_one {y : NonLocalVec} {a : NonLocalPauli}
    (ha0 : y a ≠ 0) (ha1 : y a ≠ 1) (ham1 : y a ≠ -1) :
    y ∉ merminVertexFinset := by
  rintro hy
  obtain ⟨p, rfl⟩ := (mem_merminVertexFinset_iff y).mp hy
  rw [merminVertex_apply] at ha0 ha1 ham1
  by_cases hm : a.1 ∈ p.Ω
  · simp only [hm, ↓reduceIte] at ha1 ham1
    rcases zmod2_cases (p.γ a.1) with hg | hg <;> simp [hg] at ha1 ham1
  · simp [hm] at ha0

private lemma notMem_extremePoints_of_midpoint {S : Set NonLocalVec} {y y1 y2 : NonLocalVec}
    (_hy : y ∈ S) (hy1 : y1 ∈ S) (hy2 : y2 ∈ S) (hne : y1 ≠ y)
    (hmid : (1 / 2 : ℝ) • y1 + (1 / 2 : ℝ) • y2 = y) :
    y ∉ S.extremePoints ℝ := by
  rw [mem_extremePoints]
  rintro ⟨_, hext⟩
  have hseg : y ∈ openSegment ℝ y1 y2 :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, hmid⟩
  exact hne (hext y1 hy1 y2 hy2 hseg).1

private lemma detVertexOfVec6_mem_classicalPolytopeSet (z : Fin 6 → ZMod 2) :
    detVertexOfVec6 z ∈ classicalPolytopeSet := by
  rw [classicalPolytopeSet_def]
  exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (detVertexOfVec6_mem_detVertexFinset z))

private noncomputable def t4LiftPlus : ExpectationVec :=
  (1 / 2 : ℝ) • (detVertexOfVec6 ![0, 0, 0, 0, 0, 0] + detVertexOfVec6 ![0, 1, 1, 0, 0, 0])

private noncomputable def t4LiftMinus : ExpectationVec :=
  (1 / 2 : ℝ) • (detVertexOfVec6 ![0, 0, 0, 0, 0, 0] + detVertexOfVec6 ![1, 1, 0, 0, 0, 0])

private lemma t4LiftPlus_mem_barMP : piProj t4LiftPlus ∈ barMPSet := by
  have hL2 : t4LiftPlus ∈ lambda2Set :=
    mem_lambda2Set_of_intRep (num := ![2, 0, 0, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0]) (den := 2)
      (by decide)
      (fun p => by fin_cases p <;> simp [t4LiftPlus, nzPauliOfFin15] <;> norm_num)
      (by decide)
  have hCL : t4LiftPlus ∈ classicalPolytopeSet := by
    have hconv : Convex ℝ classicalPolytopeSet := by
      rw [classicalPolytopeSet_def]; exact convex_convexHull ℝ _
    have heq : t4LiftPlus = (1 / 2 : ℝ) • detVertexOfVec6 ![0, 0, 0, 0, 0, 0] +
        (1 / 2 : ℝ) • detVertexOfVec6 ![0, 1, 1, 0, 0, 0] := smul_add _ _ _
    rw [heq]
    exact hconv (detVertexOfVec6_mem_classicalPolytopeSet _)
      (detVertexOfVec6_mem_classicalPolytopeSet _) (by norm_num) (by norm_num) (by norm_num)
  rw [← piProj_image_lambda2Set_inter_classicalPolytopeSet]
  exact ⟨t4LiftPlus, ⟨hL2, hCL⟩, rfl⟩

private lemma t4LiftMinus_mem_barMP : piProj t4LiftMinus ∈ barMPSet := by
  have hL2 : t4LiftMinus ∈ lambda2Set :=
    mem_lambda2Set_of_intRep (num := ![0, 0, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 2, 2, 2]) (den := 2)
      (by decide)
      (fun p => by fin_cases p <;> simp [t4LiftMinus, nzPauliOfFin15] <;> norm_num)
      (by decide)
  have hCL : t4LiftMinus ∈ classicalPolytopeSet := by
    have hconv : Convex ℝ classicalPolytopeSet := by
      rw [classicalPolytopeSet_def]; exact convex_convexHull ℝ _
    have heq : t4LiftMinus = (1 / 2 : ℝ) • detVertexOfVec6 ![0, 0, 0, 0, 0, 0] +
        (1 / 2 : ℝ) • detVertexOfVec6 ![1, 1, 0, 0, 0, 0] := smul_add _ _ _
    rw [heq]
    exact hconv (detVertexOfVec6_mem_classicalPolytopeSet _)
      (detVertexOfVec6_mem_classicalPolytopeSet _) (by norm_num) (by norm_num) (by norm_num)
  rw [← piProj_image_lambda2Set_inter_classicalPolytopeSet]
  exact ⟨t4LiftMinus, ⟨hL2, hCL⟩, rfl⟩

/-- The projection $\pi(T_4)$ (`piProj (lambda2RepT 3)`) belongs to $\overline{\mathrm{MP}}$ as a
proper midpoint in $\overline{\mathrm{MP}}$, so it is neither an extreme point of
$\overline{\mathrm{MP}}$, nor a Mermin vertex, nor equal to any $u_i$. -/
theorem piProj_lambda2RepT_three_mem_barMPSet_not_extreme :
    piProj (lambda2RepT 3) ∈ barMPSet ∧
      piProj (lambda2RepT 3) ∉ barMPSet.extremePoints ℝ ∧
      piProj (lambda2RepT 3) ∉ merminVertexFinset ∧
      ∀ i : Fin 4, piProj (lambda2RepT 3) ≠ uVec i := by
  have hmid :
      (1 / 2 : ℝ) • piProj t4LiftPlus + (1 / 2 : ℝ) • piProj t4LiftMinus =
        piProj (lambda2RepT 3) := by
    ext a
    obtain ⟨⟨r, c⟩, rfl⟩ := nonLocalPauliEquiv.symm.surjective a
    change ((1 / 2 : ℝ) • piProj t4LiftPlus + (1 / 2 : ℝ) • piProj t4LiftMinus)
        (jointNonLocal r c) = piProj (lambda2RepT 3) (jointNonLocal r c)
    fin_cases r <;> fin_cases c <;>
      simp [t4LiftPlus, t4LiftMinus] <;> norm_num
  have hconv : Convex ℝ barMPSet := by
    rw [barMPSet_def, merminPolytopeSet_def, barCLSet_eq_convexHull]
    exact (Convex.convex_polyhedron merminHalfspaces).inter (convex_convexHull ℝ _)
  have hmem : piProj (lambda2RepT 3) ∈ barMPSet := by
    rw [← hmid]
    exact hconv t4LiftPlus_mem_barMP t4LiftMinus_mem_barMP
      (by norm_num) (by norm_num) (by norm_num)
  have hne_plus : piProj t4LiftPlus ≠ piProj (lambda2RepT 3) := by
    intro h
    have hev := congrFun h (jointNonLocal 0 0)
    simp [t4LiftPlus] at hev
  have hnot_ext : piProj (lambda2RepT 3) ∉ barMPSet.extremePoints ℝ :=
    notMem_extremePoints_of_midpoint hmem t4LiftPlus_mem_barMP t4LiftMinus_mem_barMP hne_plus hmid
  have hnot_merm : piProj (lambda2RepT 3) ∉ merminVertexFinset :=
    notMem_merminVertexFinset_of_abs_ne_zero_one (a := jointNonLocal 0 0)
      (by simp) (by simp) (by simp; norm_num)
  refine ⟨hmem, hnot_ext, hnot_merm, fun i hi => ?_⟩
  have hev := congrFun hi (jointNonLocal 0 2)
  fin_cases i <;> simp at hev

private noncomputable def t8LiftPlus : ExpectationVec :=
  (1 / 4 : ℝ) • (detVertexOfVec6 ![0, 0, 0, 0, 0, 0] + detVertexOfVec6 ![0, 1, 0, 0, 0, 0] +
    detVertexOfVec6 ![0, 1, 1, 1, 0, 0] + detVertexOfVec6 ![0, 0, 1, 0, 0, 1])

private noncomputable def t8LiftMinus : ExpectationVec :=
  (1 / 4 : ℝ) • (detVertexOfVec6 ![0, 0, 0, 0, 0, 0] + detVertexOfVec6 ![0, 1, 0, 0, 0, 0] +
    detVertexOfVec6 ![0, 1, 1, 1, 0, 1] + detVertexOfVec6 ![0, 0, 1, 0, 1, 1])

private lemma fourAvg_mem_classicalPolytopeSet (z0 z1 z2 z3 : Fin 6 → ZMod 2) :
    (1 / 4 : ℝ) • (detVertexOfVec6 z0 + detVertexOfVec6 z1 +
      detVertexOfVec6 z2 + detVertexOfVec6 z3) ∈ classicalPolytopeSet := by
  have hconv : Convex ℝ classicalPolytopeSet := by
    rw [classicalPolytopeSet_def]; exact convex_convexHull ℝ _
  let c : Fin 4 → ExpectationVec :=
    ![detVertexOfVec6 z0, detVertexOfVec6 z1, detVertexOfVec6 z2, detVertexOfVec6 z3]
  have heq :
      (1 / 4 : ℝ) • (detVertexOfVec6 z0 + detVertexOfVec6 z1 +
        detVertexOfVec6 z2 + detVertexOfVec6 z3) =
      ∑ k : Fin 4, (1 / 4 : ℝ) • c k := by
    simp [Fin.sum_univ_four, c, smul_add, add_assoc]
  rw [heq]
  refine hconv.sum_mem (fun _ _ => by norm_num) (by norm_num) fun k _ => ?_
  fin_cases k <;> exact detVertexOfVec6_mem_classicalPolytopeSet _

private lemma t8LiftPlus_mem_barMP : piProj t8LiftPlus ∈ barMPSet := by
  have hL2 : t8LiftPlus ∈ lambda2Set :=
    mem_lambda2Set_of_intRep (num := ![4, 0, 0, 2, 4, 2, 2, 4, 2, 2, 0, -2, 2, 0, 2]) (den := 4)
      (by decide)
      (fun p => by fin_cases p <;> simp [t8LiftPlus, nzPauliOfFin15] <;> norm_num)
      (by decide)
  rw [← piProj_image_lambda2Set_inter_classicalPolytopeSet]
  exact ⟨t8LiftPlus, ⟨hL2, fourAvg_mem_classicalPolytopeSet _ _ _ _⟩, rfl⟩

private lemma t8LiftMinus_mem_barMP : piProj t8LiftMinus ∈ barMPSet := by
  have hL2 : t8LiftMinus ∈ lambda2Set :=
    mem_lambda2Set_of_intRep (num := ![4, 0, 0, 2, 2, 0, 2, 2, 0, 2, -2, 0, 2, 2, 4]) (den := 4)
      (by decide)
      (fun p => by fin_cases p <;> simp [t8LiftMinus, nzPauliOfFin15] <;> norm_num)
      (by decide)
  rw [← piProj_image_lambda2Set_inter_classicalPolytopeSet]
  exact ⟨t8LiftMinus, ⟨hL2, fourAvg_mem_classicalPolytopeSet _ _ _ _⟩, rfl⟩

/-- The projection $\pi(T_8)$ (`piProj (lambda2RepT 7)`) belongs to $\overline{\mathrm{MP}}$ as a
proper midpoint in $\overline{\mathrm{MP}}$, so it is neither an extreme point of
$\overline{\mathrm{MP}}$, nor a Mermin vertex, nor equal to any $u_i$. -/
theorem piProj_lambda2RepT_seven_mem_barMPSet_not_extreme :
    piProj (lambda2RepT 7) ∈ barMPSet ∧
      piProj (lambda2RepT 7) ∉ barMPSet.extremePoints ℝ ∧
      piProj (lambda2RepT 7) ∉ merminVertexFinset ∧
      ∀ i : Fin 4, piProj (lambda2RepT 7) ≠ uVec i := by
  have hmid :
      (1 / 2 : ℝ) • piProj t8LiftPlus + (1 / 2 : ℝ) • piProj t8LiftMinus =
        piProj (lambda2RepT 7) := by
    ext a
    obtain ⟨⟨r, c⟩, rfl⟩ := nonLocalPauliEquiv.symm.surjective a
    change ((1 / 2 : ℝ) • piProj t8LiftPlus + (1 / 2 : ℝ) • piProj t8LiftMinus)
        (jointNonLocal r c) = piProj (lambda2RepT 7) (jointNonLocal r c)
    fin_cases r <;> fin_cases c <;>
      simp [t8LiftPlus, t8LiftMinus] <;> norm_num
  have hconv : Convex ℝ barMPSet := by
    rw [barMPSet_def, merminPolytopeSet_def, barCLSet_eq_convexHull]
    exact (Convex.convex_polyhedron merminHalfspaces).inter (convex_convexHull ℝ _)
  have hmem : piProj (lambda2RepT 7) ∈ barMPSet := by
    rw [← hmid]
    exact hconv t8LiftPlus_mem_barMP t8LiftMinus_mem_barMP
      (by norm_num) (by norm_num) (by norm_num)
  have hne_plus : piProj t8LiftPlus ≠ piProj (lambda2RepT 7) := by
    intro h
    have hev := congrFun h (jointNonLocal 0 1)
    simp [t8LiftPlus] at hev; norm_num at hev
  have hnot_ext : piProj (lambda2RepT 7) ∉ barMPSet.extremePoints ℝ :=
    notMem_extremePoints_of_midpoint hmem t8LiftPlus_mem_barMP t8LiftMinus_mem_barMP hne_plus hmid
  have hnot_merm : piProj (lambda2RepT 7) ∉ merminVertexFinset :=
    notMem_merminVertexFinset_of_abs_ne_zero_one (a := jointNonLocal 0 0)
      (by simp) (by simp) (by simp; norm_num)
  refine ⟨hmem, hnot_ext, hnot_merm, fun i hi => ?_⟩
  have hev := congrFun hi (jointNonLocal 0 2)
  fin_cases i <;> simp at hev

/-! ### 4. Full Two-Qubit Clifford Group $\mathrm{Cl}_2$ (`fullCliffordGroup`) -/

/-- Two-qubit $\mathrm{CNOT}$ permutation matrix on $\mathrm{Fin}\,2 \times \mathrm{Fin}\,2$
(control on qubit $1$, target on qubit $2$). -/
def cnotMat : Qubit2Op :=
  Matrix.of fun (i j : Qubit2Idx) => if i = (j.1, j.1 + j.2) then (1 : ℂ) else 0

/-- Matrix-entry evaluation for `cnotMat`. -/
@[simp]
lemma cnotMat_apply (i j : Qubit2Idx) :
    cnotMat i j = if i = (j.1, j.1 + j.2) then (1 : ℂ) else 0 := by rfl

private lemma cnotMat_conjTranspose : cnotMatᴴ = cnotMat := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  fin_cases i1 <;> fin_cases i2 <;> fin_cases j1 <;> fin_cases j2 <;> simp [cnotMat]

private lemma cnotMat_mul_self : cnotMat * cnotMat = 1 := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  fin_cases i1 <;> fin_cases i2 <;> fin_cases j1 <;> fin_cases j2 <;>
    simp [cnotMat, Matrix.mul_apply]

private lemma cnotMat_conj_kronecker_apply (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (i1 i2 j1 j2 : Fin 2) :
    (cnotMat * Matrix.kroneckerMap (· * ·) A B * cnotMat) (i1, i2) (j1, j2) =
      A i1 j1 * B (i1 + i2) (j1 + j2) := by
  fin_cases i1 <;> fin_cases i2 <;> fin_cases j1 <;> fin_cases j2 <;>
    simp [cnotMat, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

/-- `cnotMat` is a $4 \times 4$ unitary matrix. -/
lemma cnotMat_mem_unitaryGroup : cnotMat ∈ Matrix.unitaryGroup Qubit2Idx ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    cnotMat_conjTranspose, cnotMat_mul_self]

/-- Unitary generator $\mathrm{CNOT} \in U(4)$. -/
noncomputable def uCNOT : Matrix.unitaryGroup Qubit2Idx ℂ :=
  ⟨cnotMat, cnotMat_mem_unitaryGroup⟩

/-- Unapplied definitional expansion of `uCNOT`. -/
lemma uCNOT_def : uCNOT = ⟨cnotMat, cnotMat_mem_unitaryGroup⟩ := by rfl

/-- Underlying $4 \times 4$ matrix of `uCNOT`. -/
@[simp]
lemma coe_uCNOT : (uCNOT : Qubit2Op) = cnotMat := by rfl

/-- Symplectic additive automorphism on `PauliIdx` induced by $\mathrm{CNOT}$:
$((z_1, x_1), (z_2, x_2)) \mapsto ((z_1 + z_2, x_1), (z_2, x_1 + x_2))$. -/
def cnotPerm : PauliIdx ≃+ PauliIdx where
  toFun a := ((a.1.1 + a.2.1, a.1.2), (a.2.1, a.1.2 + a.2.2))
  invFun a := ((a.1.1 + a.2.1, a.1.2), (a.2.1, a.1.2 + a.2.2))
  left_inv a := by revert a; decide
  right_inv a := by revert a; decide
  map_add' a b := by ext <;> simp <;> ring

/-- Evaluation of `cnotPerm` on a two-qubit Pauli index. -/
@[simp]
lemma cnotPerm_apply (a : PauliIdx) :
    cnotPerm a = ((a.1.1 + a.2.1, a.1.2), (a.2.1, a.1.2 + a.2.2)) := by rfl

/-- `cnotPerm` preserves the symplectic form `symplecticOmega`. -/
lemma symplecticOmega_cnotPerm (a b : PauliIdx) :
    symplecticOmega (cnotPerm a) (cnotPerm b) = symplecticOmega a b := by
  have h20 : (2 : ZMod 2) = 0 := rfl
  simp only [symplecticOmega_eq_add_single, singleSymplecticOmega_def, cnotPerm_apply]
  ring_nf
  simp [h20]

/-- Sign exponent $\varepsilon_{\mathrm{CNOT}}(a) = x_1 z_2 (x_2 + z_1 + 1) \in \mathbb{Z}_2$
for conjugation of `pauli2Op a` by `uCNOT`. -/
def cnotSign (a : PauliIdx) : ZMod 2 :=
  a.1.2 * a.2.1 * (a.2.2 + a.1.1 + 1)

/-- Evaluation of `cnotSign`. -/
@[simp]
lemma cnotSign_apply (a : PauliIdx) :
    cnotSign a = a.1.2 * a.2.1 * (a.2.2 + a.1.1 + 1) := by rfl

/-- Conjugation of `pauli2Op a` by `uCNOT` permutes Pauli operators via `cnotPerm` with sign
`cnotSign a`. -/
theorem uCNOT_conj_pauli2Op (a : PauliIdx) :
    (uCNOT : Qubit2Op) * pauli2Op a * star (uCNOT : Qubit2Op) =
      (-1 : ℂ) ^ (cnotSign a).val • pauli2Op (cnotPerm a) := by
  rw [coe_uCNOT, Matrix.star_eq_conjTranspose, cnotMat_conjTranspose]
  rcases a with ⟨a1, a2⟩
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  rw [pauli2Op_def, cnotMat_conj_kronecker_apply, Matrix.smul_apply, pauli2Op_def,
    Matrix.kroneckerMap_apply]
  rcases singlePauliIdx_cases a1 with rfl | rfl | rfl | rfl <;>
    rcases singlePauliIdx_cases a2 with rfl | rfl | rfl | rfl <;>
    (fin_cases i1 <;> fin_cases i2 <;> fin_cases j1 <;> fin_cases j2 <;> simp)

/-- Full two-qubit Clifford group
$\mathrm{Cl}_2 = \langle H \otimes I, S \otimes I, I \otimes H, I \otimes S, \mathrm{SWAP},
\mathrm{CNOT} \rangle \le U(4)$. -/
noncomputable def fullCliffordGroup : Subgroup (Matrix.unitaryGroup Qubit2Idx ℂ) :=
  Subgroup.closure {uHI, uSI, uIH, uIS, uSWAP, uCNOT}

/-- Definitional expansion of `fullCliffordGroup`. -/
lemma fullCliffordGroup_def :
    fullCliffordGroup = Subgroup.closure {uHI, uSI, uIH, uIS, uSWAP, uCNOT} := by rfl

/-- `localCliffordGroup` is a subgroup of `fullCliffordGroup`. -/
lemma localCliffordGroup_le_fullCliffordGroup : localCliffordGroup ≤ fullCliffordGroup := by
  rw [localCliffordGroup_def, fullCliffordGroup_def]
  refine Subgroup.closure_mono fun x hx => ?_
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
  tauto

/-- `uCNOT` belongs to `fullCliffordGroup`. -/
lemma uCNOT_mem_fullCliffordGroup : uCNOT ∈ fullCliffordGroup := by
  rw [fullCliffordGroup_def]
  exact Subgroup.subset_closure (by simp)

/-- Predicate stating that $U \in U(4)$ normalizes the two-qubit Pauli basis up to $\pm 1$ while
preserving `symplecticOmega`. -/
def IsFullPauliNormalizer (U : Matrix.unitaryGroup Qubit2Idx ℂ) : Prop :=
  ∃ (σ : PauliIdx ≃+ PauliIdx) (ε : PauliIdx → ZMod 2),
    (∀ a b : PauliIdx, symplecticOmega (σ a) (σ b) = symplecticOmega a b) ∧
    (∀ a : PauliIdx, U.1 * pauli2Op a * star U.1 = (-1 : ℂ) ^ (ε a).val • pauli2Op (σ a))

/-- Defining equivalence for `IsFullPauliNormalizer`. -/
lemma isFullPauliNormalizer_iff (U : Matrix.unitaryGroup Qubit2Idx ℂ) :
    IsFullPauliNormalizer U ↔
      ∃ (σ : PauliIdx ≃+ PauliIdx) (ε : PauliIdx → ZMod 2),
        (∀ a b : PauliIdx, symplecticOmega (σ a) (σ b) = symplecticOmega a b) ∧
        (∀ a : PauliIdx, U.1 * pauli2Op a * star U.1 = (-1 : ℂ) ^ (ε a).val • pauli2Op (σ a)) := by
  rfl

private lemma isFullPauliNormalizer_one : IsFullPauliNormalizer 1 :=
  ⟨AddEquiv.refl PauliIdx, fun _ => 0, fun _ _ => rfl, fun a => by simp⟩

private lemma isFullPauliNormalizer_mul {U V : Matrix.unitaryGroup Qubit2Idx ℂ}
    (hU : IsFullPauliNormalizer U) (hV : IsFullPauliNormalizer V) :
    IsFullPauliNormalizer (U * V) := by
  obtain ⟨σ1, ε1, hω1, hconj1⟩ := hU
  obtain ⟨σ2, ε2, hω2, hconj2⟩ := hV
  refine ⟨σ2.trans σ1, fun a => ε2 a + ε1 (σ2 a),
    fun a b => (hω1 (σ2 a) (σ2 b)).trans (hω2 a b), fun a => ?_⟩
  simp only [Submonoid.coe_mul, star_mul, AddEquiv.trans_apply]
  calc U.1 * V.1 * pauli2Op a * (star V.1 * star U.1)
      = U.1 * (V.1 * pauli2Op a * star V.1) * star U.1 := by simp [mul_assoc]
    _ = U.1 * ((-1 : ℂ) ^ (ε2 a).val • pauli2Op (σ2 a)) * star U.1 := by rw [hconj2 a]
    _ = (-1 : ℂ) ^ (ε2 a).val • (U.1 * pauli2Op (σ2 a) * star U.1) := by
      rw [mul_smul_comm, smul_mul_assoc]
    _ = (-1 : ℂ) ^ (ε2 a + ε1 (σ2 a)).val • pauli2Op (σ1 (σ2 a)) := by
      rw [hconj1 (σ2 a), smul_smul, ← neg_one_pow_zmod2_add]

private lemma isFullPauliNormalizer_inv {U : Matrix.unitaryGroup Qubit2Idx ℂ}
    (hU : IsFullPauliNormalizer U) :
    IsFullPauliNormalizer U⁻¹ := by
  obtain ⟨σ, ε, hω, hconj⟩ := hU
  have h1 : star U.1 * U.1 = 1 := by simp
  have h1' : U.1 * star U.1 = 1 := by simp
  refine ⟨σ.symm, fun a => ε (σ.symm a),
    fun a b => by simpa using (hω (σ.symm a) (σ.symm b)).symm, fun a => ?_⟩
  have hinv_coe : ((U⁻¹ : Matrix.unitaryGroup Qubit2Idx ℂ) : Qubit2Op) = star U.1 := by
    calc ((U⁻¹ : Matrix.unitaryGroup Qubit2Idx ℂ) : Qubit2Op)
        = ((U⁻¹ : Matrix.unitaryGroup Qubit2Idx ℂ) : Qubit2Op) * (U.1 * star U.1) := by
          rw [h1', mul_one]
      _ = (((U⁻¹ * U : Matrix.unitaryGroup Qubit2Idx ℂ) : Qubit2Op)) * star U.1 := by
          simp only [Submonoid.coe_mul, mul_assoc]
      _ = star U.1 := by rw [inv_mul_cancel, OneMemClass.coe_one, one_mul]
  rw [hinv_coe, star_star]
  have hc := hconj (σ.symm a)
  rw [AddEquiv.apply_symm_apply] at hc
  have hpa : pauli2Op a =
      (-1 : ℂ) ^ (ε (σ.symm a)).val • (U.1 * pauli2Op (σ.symm a) * star U.1) := by
    rw [hc, smul_smul, ← neg_one_pow_zmod2_add, CharTwo.add_self_eq_zero,
      zmod2_val_zero, pow_zero, one_smul]
  rw [hpa, mul_smul_comm, smul_mul_assoc]
  congr 1
  calc star U.1 * (U.1 * pauli2Op (σ.symm a) * star U.1) * U.1
      = (star U.1 * U.1) * pauli2Op (σ.symm a) * (star U.1 * U.1) := by simp only [mul_assoc]
    _ = pauli2Op (σ.symm a) := by rw [h1, one_mul, mul_one]

private lemma isFullPauliNormalizer_of_mem_localCliffordGroup
    {g : Matrix.unitaryGroup Qubit2Idx ℂ} (hg : g ∈ localCliffordGroup) :
    IsFullPauliNormalizer g := by
  obtain ⟨σ, ε, _, _, hω, _, hconj⟩ := exists_pauli2Op_conj_of_mem_localCliffordGroup hg
  exact ⟨σ, ε, hω, hconj⟩

private lemma isFullPauliNormalizer_of_mem_fullCliffordGroup
    {g : Matrix.unitaryGroup Qubit2Idx ℂ} (hg : g ∈ fullCliffordGroup) :
    IsFullPauliNormalizer g := by
  rw [fullCliffordGroup_def] at hg
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact isFullPauliNormalizer_of_mem_localCliffordGroup
        (by rw [localCliffordGroup_def]; exact Subgroup.subset_closure (by simp))
    · exact isFullPauliNormalizer_of_mem_localCliffordGroup
        (by rw [localCliffordGroup_def]; exact Subgroup.subset_closure (by simp))
    · exact isFullPauliNormalizer_of_mem_localCliffordGroup
        (by rw [localCliffordGroup_def]; exact Subgroup.subset_closure (by simp))
    · exact isFullPauliNormalizer_of_mem_localCliffordGroup
        (by rw [localCliffordGroup_def]; exact Subgroup.subset_closure (by simp))
    · exact isFullPauliNormalizer_of_mem_localCliffordGroup
        (by rw [localCliffordGroup_def]; exact Subgroup.subset_closure (by simp))
    · exact ⟨cnotPerm, cnotSign, symplecticOmega_cnotPerm, uCNOT_conj_pauli2Op⟩
  | one => exact isFullPauliNormalizer_one
  | mul _ _ _ _ ih1 ih2 => exact isFullPauliNormalizer_mul ih1 ih2
  | inv _ _ ih => exact isFullPauliNormalizer_inv ih

/-- Conjugation by any $g \in \mathrm{Cl}_2$ permutes the two-qubit Pauli operators up to $\pm 1$,
preserving `symplecticOmega` and shifting `pauliBeta` by the coboundary of $\varepsilon$. -/
theorem exists_pauli2Op_conj_of_mem_fullCliffordGroup
    {g : Matrix.unitaryGroup Qubit2Idx ℂ} (hg : g ∈ fullCliffordGroup) :
    ∃ (σ : PauliIdx ≃+ PauliIdx) (ε : PauliIdx → ZMod 2),
      (∀ a b : PauliIdx, symplecticOmega (σ a) (σ b) = symplecticOmega a b) ∧
      (∀ a b : PauliIdx, symplecticOmega a b = 0 →
        pauliBeta (σ a) (σ b) = pauliBeta a b + ε a + ε b + ε (a + b)) ∧
      (∀ a : PauliIdx, g.1 * pauli2Op a * star g.1 = (-1 : ℂ) ^ (ε a).val • pauli2Op (σ a)) := by
  obtain ⟨σ, ε, hω, hconj⟩ := isFullPauliNormalizer_of_mem_fullCliffordGroup hg
  refine ⟨σ, ε, hω, fun a b hab => ?_, hconj⟩
  have h1 : star g.1 * g.1 = 1 := by simp
  have hωσ : symplecticOmega (σ a) (σ b) = 0 := (hω a b).trans hab
  have hprod1 :
      (g.1 * pauli2Op a * star g.1) * (g.1 * pauli2Op b * star g.1) =
        (-1 : ℂ) ^ (ε a + ε b + pauliBeta (σ a) (σ b)).val • pauli2Op (σ (a + b)) := by
    rw [hconj a, hconj b, smul_mul_assoc, mul_smul_comm, smul_smul,
      pauli2Op_mul_of_commutes hωσ, smul_smul, ← neg_one_pow_zmod2_add,
      ← neg_one_pow_zmod2_add, map_add]
  have hprod2 :
      (g.1 * pauli2Op a * star g.1) * (g.1 * pauli2Op b * star g.1) =
        (-1 : ℂ) ^ (pauliBeta a b + ε (a + b)).val • pauli2Op (σ (a + b)) := by
    calc (g.1 * pauli2Op a * star g.1) * (g.1 * pauli2Op b * star g.1)
        = g.1 * (pauli2Op a * ((star g.1 * g.1) * pauli2Op b)) * star g.1 := by
          simp only [mul_assoc]
      _ = (-1 : ℂ) ^ (pauliBeta a b).val • (g.1 * pauli2Op (a + b) * star g.1) := by
        rw [h1, one_mul, pauli2Op_mul_of_commutes hab, mul_smul_comm, smul_mul_assoc]
      _ = (-1 : ℂ) ^ (pauliBeta a b + ε (a + b)).val • pauli2Op (σ (a + b)) := by
        rw [hconj (a + b), smul_smul, ← neg_one_pow_zmod2_add]
  have htr := congrArg (fun M => Matrix.trace (M * pauli2Op (σ (a + b)))) (hprod1.symm.trans hprod2)
  simp only [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, trace_pauli2Op_mul_pauli2Op,
    ↓reduceIte] at htr
  have hpow :
      (-1 : ℂ) ^ (ε a + ε b + pauliBeta (σ a) (σ b)).val =
        (-1 : ℂ) ^ (pauliBeta a b + ε (a + b)).val :=
    mul_right_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) htr
  have hz : ε a + ε b + pauliBeta (σ a) (σ b) = pauliBeta a b + ε (a + b) := by
    rcases zmod2_cases (ε a + ε b + pauliBeta (σ a) (σ b)) with hx | hx <;>
      rcases zmod2_cases (pauliBeta a b + ε (a + b)) with hy | hy
    · rw [hx, hy]
    · rw [hx, hy] at hpow; norm_num at hpow
    · rw [hx, hy] at hpow; norm_num at hpow
    · rw [hx, hy]
  calc pauliBeta (σ a) (σ b)
      = (ε a + ε b + pauliBeta (σ a) (σ b)) + (ε a + ε b) := by
        rw [add_comm (ε a + ε b), add_assoc, CharTwo.add_self_eq_zero, add_zero]
    _ = pauliBeta a b + ε a + ε b + ε (a + b) := by rw [hz]; ring

/-- Action of a Pauli-normalizing unitary `U` on `pauliSubsetOp Γ χ`. -/
lemma cliffordActOp_pauliSubsetOp (U : Matrix.unitaryGroup Qubit2Idx ℂ)
    {σ : PauliIdx ≃+ PauliIdx} {ε : PauliIdx → ZMod 2}
    (hconj : ∀ a : PauliIdx, U.1 * pauli2Op a * star U.1 = (-1 : ℂ) ^ (ε a).val • pauli2Op (σ a))
    (Γ : Finset PauliIdx) (χ : PauliIdx → ZMod 2) :
    cliffordActOp U (pauliSubsetOp Γ χ) =
      pauliSubsetOp (Γ.map σ.toEquiv.toEmbedding) (fun b => χ (σ.symm b) + ε (σ.symm b)) := by
  rw [cliffordActOp_apply, pauliSubsetOp_def, pauliSubsetOp_def, mul_smul_comm, smul_mul_assoc]
  congr 1
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_map]
  refine Finset.sum_congr rfl fun a _ => ?_
  change U.1 * ((-1 : ℂ) ^ (χ a).val • pauli2Op a) * star U.1 =
    (-1 : ℂ) ^ (χ (σ.symm (σ a)) + ε (σ.symm (σ a))).val • pauli2Op (σ a)
  rw [AddEquiv.symm_apply_apply, mul_smul_comm, smul_mul_assoc, hconj a, smul_smul,
    ← neg_one_pow_zmod2_add]

/-- Conjugation action of $g \in \mathrm{Cl}_2$ on `StabilizerParam`. -/
noncomputable def fullCliffordActStabilizer {g : Matrix.unitaryGroup Qubit2Idx ℂ}
    (hg : g ∈ fullCliffordGroup) (s : StabilizerParam) : StabilizerParam :=
  let h := exists_pauli2Op_conj_of_mem_fullCliffordGroup hg
  let h' := Classical.choose_spec h
  let hspec := Classical.choose_spec h'
  stabilizerParamMap (Classical.choose h) (Classical.choose h') hspec.1 hspec.2.1 s

/-- Conjugation by $g \in \mathrm{Cl}_2$ sends $\Pi_s$ to $\Pi_{g \cdot s}$. -/
theorem cliffordActOp_stabilizerProjector_of_mem_fullCliffordGroup
    {g : Matrix.unitaryGroup Qubit2Idx ℂ} (hg : g ∈ fullCliffordGroup) (s : StabilizerParam) :
    cliffordActOp g (stabilizerProjector s) =
      stabilizerProjector (fullCliffordActStabilizer hg s) := by
  rw [cliffordActOp_apply, stabilizerProjector_def, stabilizerProjector_def]
  let h := exists_pauli2Op_conj_of_mem_fullCliffordGroup hg
  let σ := Classical.choose h
  let h' := Classical.choose_spec h
  let ε := Classical.choose h'
  let hspec := Classical.choose_spec h'
  change g.1 * ((1 / 4 : ℂ) • ∑ a ∈ s.I, (-1 : ℂ) ^ (s.γ a).val • pauli2Op a) * star g.1 =
    (1 / 4 : ℂ) • ∑ b ∈ (stabilizerParamMap σ ε hspec.1 hspec.2.1 s).I,
      (-1 : ℂ) ^ ((stabilizerParamMap σ ε hspec.1 hspec.2.1 s).γ b).val • pauli2Op b
  rw [stabilizerParamMap_I, mul_smul_comm, smul_mul_assoc]
  congr 1
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_map]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha' : σ a ∈ s.I.map σ.toEquiv.toEmbedding := Finset.mem_map.mpr ⟨a, ha, rfl⟩
  change g.1 * ((-1 : ℂ) ^ (s.γ a).val • pauli2Op a) * star g.1 =
    (-1 : ℂ) ^ ((stabilizerParamMap σ ε hspec.1 hspec.2.1 s).γ (σ a)).val • pauli2Op (σ a)
  rw [stabilizerParamMap_gamma]
  simp only [ha', ↓reduceIte]
  rw [AddEquiv.symm_apply_apply, mul_smul_comm, smul_mul_assoc, hspec.2.2 a, smul_smul,
    ← neg_one_pow_zmod2_add]

/-- `fullCliffordActStabilizer hg` is a bijection on the $60$ stabilizer parameters. -/
theorem fullCliffordActStabilizer_bijective {g : Matrix.unitaryGroup Qubit2Idx ℂ}
    (hg : g ∈ fullCliffordGroup) :
    Function.Bijective (fullCliffordActStabilizer hg) := by
  rw [← Finite.injective_iff_bijective]
  intro s1 s2 h
  apply stabilizerProjector_injective
  have hc := congrArg stabilizerProjector h
  rw [← cliffordActOp_stabilizerProjector_of_mem_fullCliffordGroup hg s1,
    ← cliffordActOp_stabilizerProjector_of_mem_fullCliffordGroup hg s2,
    cliffordActOp_apply, cliffordActOp_apply] at hc
  have h1 : star g.1 * g.1 = 1 := by simp
  calc stabilizerProjector s1
      = (star g.1 * g.1) * stabilizerProjector s1 * (star g.1 * g.1) := by
        rw [h1, one_mul, mul_one]
    _ = star g.1 * (g.1 * stabilizerProjector s1 * star g.1) * g.1 := by simp only [mul_assoc]
    _ = star g.1 * (g.1 * stabilizerProjector s2 * star g.1) * g.1 := by rw [hc]
    _ = (star g.1 * g.1) * stabilizerProjector s2 * (star g.1 * g.1) := by simp only [mul_assoc]
    _ = stabilizerProjector s2 := by rw [h1, one_mul, mul_one]

private lemma stabilizerLin_fullCliffordActExpectation {g : Matrix.unitaryGroup Qubit2Idx ℂ}
    (hg : g ∈ fullCliffordGroup) (s : StabilizerParam) (x : ExpectationVec) :
    stabilizerLin (fullCliffordActStabilizer hg s) (cliffordActExpectation g x) =
      stabilizerLin s x := by
  have h4 := congrArg Complex.re
    (four_mul_trace_op_mul_stabilizerProjector (cliffordActExpectation g x)
      (fullCliffordActStabilizer hg s))
  have h4' := congrArg Complex.re (four_mul_trace_op_mul_stabilizerProjector x s)
  have hH : (cliffordActOp g (opOfExpectationVec x)).IsHermitian := by
    rw [Matrix.IsHermitian, cliffordActOp_apply, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul]
    have hstar : star g.1 = (g.1)ᴴ := rfl
    rw [hstar, Matrix.conjTranspose_conjTranspose, (opOfExpectationVec_isHermitian x).eq,
      mul_assoc]
  have hunit : star g.1 * g.1 = 1 := by simp
  have htr : Matrix.trace (cliffordActOp g (opOfExpectationVec x)) = 1 := by
    rw [cliffordActOp_apply, mul_assoc, Matrix.trace_mul_comm, mul_assoc, hunit, mul_one,
      trace_opOfExpectationVec]
  have hop : opOfExpectationVec (cliffordActExpectation g x) =
      cliffordActOp g (opOfExpectationVec x) := by
    rw [cliffordActExpectation_eq_expectationVecOfOp, opOfExpectationVec_expectationVecOfOp hH htr]
  have htr_eq :
      Matrix.trace (cliffordActOp g (opOfExpectationVec x) *
        stabilizerProjector (fullCliffordActStabilizer hg s)) =
      Matrix.trace (opOfExpectationVec x * stabilizerProjector s) := by
    rw [← cliffordActOp_stabilizerProjector_of_mem_fullCliffordGroup hg s,
      cliffordActOp_apply, cliffordActOp_apply]
    calc Matrix.trace ((g.1 * opOfExpectationVec x * star g.1) *
            (g.1 * stabilizerProjector s * star g.1))
        = Matrix.trace ((g.1 * opOfExpectationVec x * ((star g.1 * g.1) *
            stabilizerProjector s)) * star g.1) := by simp only [mul_assoc]
      _ = Matrix.trace (star g.1 * (g.1 * opOfExpectationVec x * stabilizerProjector s)) := by
        rw [hunit, one_mul, Matrix.trace_mul_comm]
      _ = Matrix.trace ((star g.1 * g.1) * (opOfExpectationVec x * stabilizerProjector s)) := by
        simp only [mul_assoc]
      _ = Matrix.trace (opOfExpectationVec x * stabilizerProjector s) := by rw [hunit, one_mul]
  rw [hop, htr_eq] at h4
  simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
    Complex.add_re, Complex.one_re, Complex.ofReal_re] at h4 h4'
  linarith

/-- Membership in $\Lambda_2$ is invariant under the full two-qubit Clifford group
$\mathrm{Cl}_2$. -/
theorem cliffordActExpectation_mem_lambda2Set_iff_of_mem_fullCliffordGroup
    {g : Matrix.unitaryGroup Qubit2Idx ℂ} (hg : g ∈ fullCliffordGroup) (x : ExpectationVec) :
    cliffordActExpectation g x ∈ lambda2Set ↔ x ∈ lambda2Set := by
  simp only [lambda2Set_def, Convex.mem_polyhedron_iff, mem_lambda2Halfspaces_iff,
    forall_exists_index, forall_apply_eq_imp_iff, stabilizerHalfspace_lin,
    stabilizerHalfspace_rhs]
  refine ⟨fun h s => ?_, fun h s' => ?_⟩
  · simpa [stabilizerLin_fullCliffordActExpectation hg s x] using
      h (fullCliffordActStabilizer hg s)
  · obtain ⟨s, rfl⟩ := (fullCliffordActStabilizer_bijective hg).2 s'
    simpa [stabilizerLin_fullCliffordActExpectation hg s x] using h s

/-- $\Lambda_2$ is setwise invariant under $\mathrm{Cl}_2$. -/
theorem cliffordActExpectation_image_lambda2Set_of_mem_fullCliffordGroup
    {g : Matrix.unitaryGroup Qubit2Idx ℂ} (hg : g ∈ fullCliffordGroup) :
    cliffordActExpectation g '' lambda2Set = lambda2Set := by
  ext x; simp only [Set.mem_image]
  exact ⟨fun ⟨y, hy, hxy⟩ =>
      hxy ▸ (cliffordActExpectation_mem_lambda2Set_iff_of_mem_fullCliffordGroup hg y).mpr hy,
    fun hx => ⟨cliffordActExpectation g⁻¹ x,
      (cliffordActExpectation_mem_lambda2Set_iff_of_mem_fullCliffordGroup (inv_mem hg) x).mpr hx,
      cliffordActExpectation_apply_inv g x⟩⟩

private lemma cliffordActExpectation_mem_extremePoints_imp
    {g : Matrix.unitaryGroup Qubit2Idx ℂ} (hg : g ∈ fullCliffordGroup)
    {x : ExpectationVec} (hx : x ∈ lambda2Set.extremePoints ℝ) :
    cliffordActExpectation g x ∈ lambda2Set.extremePoints ℝ := by
  rw [mem_extremePoints] at hx ⊢
  refine ⟨(cliffordActExpectation_mem_lambda2Set_iff_of_mem_fullCliffordGroup hg x).mpr hx.1, ?_⟩
  rintro y hy z hz ⟨a, b, ha, hb, hab, hcomb⟩
  have hy' : cliffordActExpectation g⁻¹ y ∈ lambda2Set :=
    (cliffordActExpectation_mem_lambda2Set_iff_of_mem_fullCliffordGroup (inv_mem hg) y).mpr hy
  have hz' : cliffordActExpectation g⁻¹ z ∈ lambda2Set :=
    (cliffordActExpectation_mem_lambda2Set_iff_of_mem_fullCliffordGroup (inv_mem hg) z).mpr hz
  have hcomb' :
      a • cliffordActExpectation g⁻¹ y + b • cliffordActExpectation g⁻¹ z = x := by
    have h := congrArg (cliffordActExpectation g⁻¹) hcomb
    simpa [map_add, map_smul, cliffordActExpectation_inv_apply] using h
  obtain ⟨heq1, heq2⟩ := hx.2 _ hy' _ hz' ⟨a, b, ha, hb, hab, hcomb'⟩
  refine ⟨?_, ?_⟩
  · calc y = cliffordActExpectation g (cliffordActExpectation g⁻¹ y) :=
          (cliffordActExpectation_apply_inv g y).symm
      _ = cliffordActExpectation g x := by rw [heq1]
  · calc z = cliffordActExpectation g (cliffordActExpectation g⁻¹ z) :=
          (cliffordActExpectation_apply_inv g z).symm
      _ = cliffordActExpectation g x := by rw [heq2]

/-- Extreme-point membership in $\Lambda_2$ is invariant under the full two-qubit Clifford group
$\mathrm{Cl}_2$. -/
theorem cliffordActExpectation_mem_extremePoints_lambda2Set_iff
    {g : Matrix.unitaryGroup Qubit2Idx ℂ} (hg : g ∈ fullCliffordGroup) (x : ExpectationVec) :
    cliffordActExpectation g x ∈ lambda2Set.extremePoints ℝ ↔ x ∈ lambda2Set.extremePoints ℝ := by
  refine ⟨fun h => ?_, cliffordActExpectation_mem_extremePoints_imp hg⟩
  simpa [cliffordActExpectation_inv_apply] using
    cliffordActExpectation_mem_extremePoints_imp (inv_mem hg) h

end Papers.arxiv_2312_10734
