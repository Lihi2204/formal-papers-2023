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

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Fin.Tuple.Basic
public import Papers.arxiv_2312_10734.StabilizerStates

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# $(2,3,2)$ Bell Polytopes, Deterministic Vertices, and Classical Lifts

This module formalizes the $(2,3,2)$ non-signaling polytope $\mathrm{NS} \subset \mathbb{R}^{15}$
and its equality $\mathrm{NS} = \Lambda_2^{\mathrm{loc}}$, deterministic Pauli value assignments
and the $64$ deterministic vertices $D \subset \mathbb{R}^{15}$ together with their $32$ non-local
projections $\delta^\xi \in \mathbb{R}^9$, the classical polytope $\mathrm{CL} = \mathrm{conv}(D)$,
its non-local projection $\overline{\mathrm{CL}} = \pi(\mathrm{CL})$, the intersection polytope
$\overline{\mathrm{MP}} = \mathrm{MP} \cap \overline{\mathrm{CL}} =
\pi(\Lambda_2 \cap \mathrm{CL})$,
the complete characterization of lifts of $\delta^\xi$ inside $\Lambda_2^{\mathrm{loc}}$ and
$\mathrm{CL}$, and the canonical Hamming-weight bit-string representatives for the $32$ antipodal
pairs $\{d^\xi, d^{\bar\xi}\}$, under standard Lean axioms.

## Main declarations

- `bornProbOfExpectation`, `nonSignalingSet`, `nonSignalingSet_eq_lambda2LocSet`:
  $(2,3,2)$ Born probability distribution $p_x(a, b \mid i, j)$, marginal consistency, and
  identification $\mathrm{NS} = \Lambda_2^{\mathrm{loc}}$.
- `IsEvenOn`, `IsOddOn`, `IsDetAssignment`, `bitAssignOfBits`, `detVertex`, `detVertexOfBits`,
  `detProjVertex`, `detVertexFinset`, `detProjVertexFinset`, `flipBits`:
  deterministic value assignments $\xi : E \to \mathbb{Z}_2$, the $64$ vertices of $D$, the $32$
  projected vertices $\delta^\xi$, and parity dichotomy on $E^{\mathrm{nl}}$.
- `detVertexPrinted`, `detVertexPrinted_notMem_nonSignalingSet`,
  `detVertexPrinted_notMem_lambda2LocSet`: counterexample for the typographical exponent in the
  displayed $(Z, Z)$ entry of the deterministic-vertex tableau.
- `classicalPolytopeSet`, `barCLSet`, `barMPSet`,
  `piProj_image_lambda2Set_inter_classicalPolytopeSet`,
  `not_classicalPolytopeSet_subset_lambda2Set`:
  classical polytopes $\mathrm{CL}$, $\overline{\mathrm{CL}}$, and $\overline{\mathrm{MP}}$,
  inclusions $\mathrm{CL} \subseteq \mathrm{NS} = \Lambda_2^{\mathrm{loc}}$, projection identity
  $\pi(\Lambda_2 \cap \mathrm{CL}) = \overline{\mathrm{MP}}$, and $\mathrm{CL} \not\subseteq
  \Lambda_2$.
- `mem_lambda2LocSet_and_piProj_eq_iff`, `mem_classicalPolytopeSet_and_piProj_eq_iff`:
  characterization of lifts of $\delta^\xi$ as convex combinations
  $\alpha\, d^\xi + (1 - \alpha)\, d^{\bar\xi}$ for $\alpha \in [0, 1]$.
- `detBitVec`, `flipBitVec`, `hammingWeight6`, `IsCanonicalDetBits`,
  `isCanonicalDetBits_flipBitVec_iff`, `card_filter_isCanonicalDetBits`:
  canonical bit-string convention selecting exactly one representative from each of the $32$
  antipodal pairs $\{z, \bar z\} \subset \mathbb{Z}_2^6$.

## Source correspondence

- `ClassInt-v32.tex` (`arXiv:2312.10734v1`):
  - Section 2.2 (lines 430–539), Equations (9), (11), (13)–(15): identification
    $\mathrm{NS} \cong \Lambda_2^{\mathrm{loc}}$, deterministic vertices $D$, classical polytope
    $\mathrm{CL} = \mathrm{conv}(D)$, projected classical polytope
    $\overline{\mathrm{CL}} = \pi(\mathrm{CL})$, and $\overline{\mathrm{MP}} = \mathrm{MP} \cap
    \overline{\mathrm{CL}}$.
  - Section 5.1 (lines 1608–1671), Lemma 5.1 and Remark 5.2: even/odd parity characterization of
    deterministic assignments, classical lifts $\tilde\delta^\xi = \alpha_\xi d^\xi +
    (1 - \alpha_\xi) d^{\bar\xi}$, and canonical Hamming-weight representatives.

## Formalization Notes

- In `ClassInt-v32.tex` (`arXiv:2312.10734v1`), Section 2.2, Equation (11)
  (`\label{eq:deterministic-vertices}`, line 507), the bottom-right $(Z \otimes Z)$ entry of the
  deterministic-vertex tableau is printed as $(-1)^{r_1 + s_1}$ rather than $(-1)^{r_2 + s_2}$.
  Taking $r = (0, 0, 1)$ and $s = (0, 0, 0)$ in the printed tableau yields
  $4 p(0, 1 \mid 2, 2) = -2 < 0$, lying outside $\mathrm{NS} = \Lambda_2^{\mathrm{loc}}$
  (`detVertexPrinted_notMem_nonSignalingSet`, `detVertexPrinted_notMem_lambda2LocSet`). The
  repaired definition `detVertexOfBits` uses $(-1)^{r_i + s_j}$ for all $(i, j)$, matching the
  multiplicative definition $(d^\xi)_a = (-1)^{\xi(a)}$ in Section 5.1 (lines 1611–1612).
-/

public section

namespace Papers.arxiv_2312_10734

@[simp] private lemma zmod2_val_zero : (0 : ZMod 2).val = 0 := rfl
@[simp] private lemma zmod2_val_one : (1 : ZMod 2).val = 1 := rfl

private lemma neg_one_pow_zmod2_sq (a : ZMod 2) :
    (-1 : ℝ) ^ a.val * (-1 : ℝ) ^ a.val = 1 := by
  rcases zmod2_cases a with rfl | rfl <;> norm_num

private lemma nonZeroPauli_cases (p : NonZeroPauli) :
    (∃ i : Fin 3, p = aliceLocalPauli i) ∨
      (∃ j : Fin 3, p = bobLocalPauli j) ∨
      (∃ i j : Fin 3, p = jointNonLocalPauli i j) := by
  revert p; decide

/-! ### 1. $(2,3,2)$ Non-Signaling Polytope -/

/-- Born probability $p_x(a, b \mid i, j)$ of the $(2,3,2)$ Bell scenario induced by expectation
coordinates $x \in \mathbb{R}^{15}$. -/
noncomputable def bornProbOfExpectation (x : ExpectationVec) (i j : Fin 3) (a b : ZMod 2) : ℝ :=
  (1 / 4 : ℝ) * (1 + (-1 : ℝ) ^ a.val * x (aliceLocalPauli i) +
    (-1 : ℝ) ^ b.val * x (bobLocalPauli j) +
    (-1 : ℝ) ^ (a + b).val * x (jointNonLocalPauli i j))

/-- Unapplied definitional expansion of `bornProbOfExpectation`. -/
lemma bornProbOfExpectation_def :
    bornProbOfExpectation = fun x i j a b =>
      (1 / 4 : ℝ) * (1 + (-1 : ℝ) ^ a.val * x (aliceLocalPauli i) +
        (-1 : ℝ) ^ b.val * x (bobLocalPauli j) +
        (-1 : ℝ) ^ (a + b).val * x (jointNonLocalPauli i j)) := by rfl

/-- Evaluation formula for `bornProbOfExpectation`. -/
@[simp, grind =] lemma bornProbOfExpectation_apply (x : ExpectationVec) (i j : Fin 3)
    (a b : ZMod 2) :
    bornProbOfExpectation x i j a b =
      (1 / 4 : ℝ) * (1 + (-1 : ℝ) ^ a.val * x (aliceLocalPauli i) +
        (-1 : ℝ) ^ b.val * x (bobLocalPauli j) +
        (-1 : ℝ) ^ (a + b).val * x (jointNonLocalPauli i j)) := by rfl

/-- Normalization of $(2,3,2)$ Born probabilities: $\sum_{a, b} p_x(a, b \mid i, j) = 1$. -/
lemma bornProbOfExpectation_sum_one (x : ExpectationVec) (i j : Fin 3) :
    ∑ a : ZMod 2, ∑ b : ZMod 2, bornProbOfExpectation x i j a b = 1 := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  rw [huniv]
  simp only [Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1), bornProbOfExpectation_apply,
    add_zero, zero_add, h11, zmod2_val_zero, zmod2_val_one, pow_zero, pow_one]
  ring

/-- Non-signaling marginal consistency for Alice: $\sum_b p_x(a, b \mid i, j)$ is independent of
$j$. -/
lemma bornProbOfExpectation_marginal_alice (x : ExpectationVec) (i j1 j2 : Fin 3) (a : ZMod 2) :
    (∑ b : ZMod 2, bornProbOfExpectation x i j1 a b) =
      ∑ b : ZMod 2, bornProbOfExpectation x i j2 a b := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  rw [huniv]
  simp only [Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1), bornProbOfExpectation_apply]
  rcases zmod2_cases a with rfl | rfl <;>
    simp only [add_zero, zero_add, h11, zmod2_val_zero, zmod2_val_one, pow_zero, pow_one] <;> ring

/-- Non-signaling marginal consistency for Bob: $\sum_a p_x(a, b \mid i, j)$ is independent of
$i$. -/
lemma bornProbOfExpectation_marginal_bob (x : ExpectationVec) (i1 i2 j : Fin 3) (b : ZMod 2) :
    (∑ a : ZMod 2, bornProbOfExpectation x i1 j a b) =
      ∑ a : ZMod 2, bornProbOfExpectation x i2 j a b := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  rw [huniv]
  simp only [Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1), bornProbOfExpectation_apply]
  rcases zmod2_cases b with rfl | rfl <;>
    simp only [add_zero, zero_add, h11, zmod2_val_zero, zmod2_val_one, pow_zero, pow_one] <;> ring

/-- The $(2,3,2)$ non-signaling polytope $\mathrm{NS} \subset \mathbb{R}^{15}$ defined by
non-negativity of the normalized Born probabilities $p_x(a, b \mid i, j) \ge 0$. -/
noncomputable def nonSignalingSet : Set ExpectationVec :=
  {x : ExpectationVec | ∀ (i j : Fin 3) (a b : ZMod 2), 0 ≤ bornProbOfExpectation x i j a b}

/-- Definitional expansion of `nonSignalingSet`. -/
lemma nonSignalingSet_def :
    nonSignalingSet =
      {x : ExpectationVec |
        ∀ (i j : Fin 3) (a b : ZMod 2), 0 ≤ bornProbOfExpectation x i j a b} := by rfl

/-- Membership criterion for `nonSignalingSet`. -/
@[simp, grind =] lemma mem_nonSignalingSet_iff (x : ExpectationVec) :
    x ∈ nonSignalingSet ↔
      ∀ (i j : Fin 3) (a b : ZMod 2), 0 ≤ bornProbOfExpectation x i j a b := Iff.rfl

private lemma filter_localIsoSubspace_eq (i j : Fin 3) :
    (Finset.univ.filter (fun p : NonZeroPauli => p.1 ∈ localIsoSubspace i j)) =
      {aliceLocalPauli i, bobLocalPauli j, jointNonLocalPauli i j} := by
  revert i j; decide

private lemma stabilizerLin_local_eq {i j : Fin 3} {s : StabilizerParam}
    (hI : s.I = localIsoSubspace i j) (x : ExpectationVec) :
    1 + stabilizerLin s x =
      4 * bornProbOfExpectation x i j
        (s.γ (aliceLocalPauli i).1) (s.γ (bobLocalPauli j).1) := by
  have hA : (aliceLocalPauli i).1 ∈ s.I := by rw [hI, localIsoSubspace_def]; simp
  have hB : (bobLocalPauli j).1 ∈ s.I := by rw [hI, localIsoSubspace_def]; simp
  have hAB_eq : (aliceLocalPauli i).1 + (bobLocalPauli j).1 = (jointNonLocalPauli i j).1 := by simp
  have hω : symplecticOmega (aliceLocalPauli i).1 (bobLocalPauli j).1 = 0 := by
    fin_cases i <;> fin_cases j <;> decide
  have hβ : pauliBeta (aliceLocalPauli i).1 (bobLocalPauli j).1 = 0 := by
    fin_cases i <;> fin_cases j <;> decide
  have hγAB :
      s.γ (jointNonLocalPauli i j).1 =
        s.γ (aliceLocalPauli i).1 + s.γ (bobLocalPauli j).1 := by
    have h := s.hγ (aliceLocalPauli i).1 hA (bobLocalPauli j).1 hB hω
    rw [hβ, zero_add, hAB_eq] at h
    exact h.symm
  have hne1 : aliceLocalPauli i ≠ bobLocalPauli j := by fin_cases i <;> fin_cases j <;> decide
  have hne2 : aliceLocalPauli i ≠ jointNonLocalPauli i j := by
    fin_cases i <;> fin_cases j <;> decide
  have hne3 : bobLocalPauli j ≠ jointNonLocalPauli i j := by
    fin_cases i <;> fin_cases j <;> decide
  rw [stabilizerLin_apply]
  have hfilter_eq :
      (∑ p : NonZeroPauli, stabilizerCoeff s p.1 * x p) =
        ∑ p ∈ ({aliceLocalPauli i, bobLocalPauli j, jointNonLocalPauli i j} : Finset NonZeroPauli),
          (-1 : ℝ) ^ (s.γ p.1).val * x p := by
    rw [← filter_localIsoSubspace_eq i j, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : p.1 ∈ localIsoSubspace i j
    · have hpI : p.1 ∈ s.I := hI ▸ hp
      simp [hp, stabilizerCoeff_of_mem hpI]
    · have hpI : p.1 ∉ s.I := hI ▸ hp
      simp [hp, stabilizerCoeff_of_notMem hpI]
  rw [hfilter_eq, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · rw [hγAB, bornProbOfExpectation_apply]; ring
  · simp [hne3]
  · simp [hne1, hne2]

/-- Identification of the $(2,3,2)$ non-signaling polytope with $\Lambda_2^{\mathrm{loc}}$:
$\mathrm{NS} = \Lambda_2^{\mathrm{loc}}$. -/
theorem nonSignalingSet_eq_lambda2LocSet : nonSignalingSet = lambda2LocSet := by
  ext x
  rw [mem_nonSignalingSet_iff, lambda2LocSet_def, Convex.mem_polyhedron_iff]
  constructor
  · intro hns h hh
    obtain ⟨s, hs, rfl⟩ := (mem_lambda2LocHalfspaces_iff h).mp hh
    rw [stabilizerHalfspace_rhs, stabilizerHalfspace_lin]
    obtain ⟨i, j, hIeq⟩ := (mem_localMaxIsotropicFinset_iff s.I).mp
      ((isLocalMaxIsotropic_iff_mem s.I).mp hs)
    have h4 := stabilizerLin_local_eq hIeq.symm x
    have hpos := hns i j (s.γ (aliceLocalPauli i).1) (s.γ (bobLocalPauli j).1)
    linarith
  · intro hloc i j a b
    have hspec := mkStabilizerGamma_spec (isMaxIsotropic_localIsoSubspace i j) a b
    let s' : StabilizerParam :=
      ⟨localIsoSubspace i j, mkStabilizerGamma (localIsoSubspace i j) a b,
        isMaxIsotropic_localIsoSubspace i j, hspec.2.2.2.2.1, hspec.2.2.2.2.2⟩
    have hg := isoSubspaceGens_local i j
    have ha' : s'.γ (aliceLocalPauli i).1 = a := by simpa [s', hg] using hspec.2.1
    have hb' : s'.γ (bobLocalPauli j).1 = b := by simpa [s', hg] using hspec.2.2.1
    have h4 := stabilizerLin_local_eq (s := s') rfl x
    rw [ha', hb'] at h4
    have hs'_loc : IsLocalMaxIsotropic s'.I := isLocalMaxIsotropic_localIsoSubspace i j
    have hge := hloc (stabilizerHalfspace s')
      ((mem_lambda2LocHalfspaces_iff _).mpr ⟨s', hs'_loc, rfl⟩)
    rw [stabilizerHalfspace_rhs, stabilizerHalfspace_lin] at hge
    linarith

/-! ### 2. Deterministic Assignments and Vertices -/

/-- A function $\chi : E \to \mathbb{Z}_2$ is even on $S \subseteq E$ if $\chi(0) = 0$ (when
$0 \in S$) and $\chi(a + b) = \chi(a) + \chi(b)$ for all commuting $a, b \in S$ with
$a + b \in S$. -/
def IsEvenOn (S : Set PauliIdx) (χ : PauliIdx → ZMod 2) : Prop :=
  (∀ a ∈ S, a = 0 → χ a = 0) ∧
    ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S → symplecticOmega a b = 0 → χ (a + b) = χ a + χ b

/-- Defining equivalence for `IsEvenOn`. -/
@[simp, grind =] lemma isEvenOn_iff (S : Set PauliIdx) (χ : PauliIdx → ZMod 2) :
    IsEvenOn S χ ↔
      (∀ a ∈ S, a = 0 → χ a = 0) ∧
        ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S → symplecticOmega a b = 0 → χ (a + b) = χ a + χ b :=
  Iff.rfl

/-- A function $\chi : E \to \mathbb{Z}_2$ is odd on $S \subseteq E$ if $\chi(0) = 0$ (when
$0 \in S$) and $\chi(a + b) = \chi(a) + \chi(b) + 1$ for all commuting $a, b \in S$ with
$a + b \in S$. -/
def IsOddOn (S : Set PauliIdx) (χ : PauliIdx → ZMod 2) : Prop :=
  (∀ a ∈ S, a = 0 → χ a = 0) ∧
    ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S → symplecticOmega a b = 0 → χ (a + b) = χ a + χ b + 1

/-- Defining equivalence for `IsOddOn`. -/
@[simp, grind =] lemma isOddOn_iff (S : Set PauliIdx) (χ : PauliIdx → ZMod 2) :
    IsOddOn S χ ↔
      (∀ a ∈ S, a = 0 → χ a = 0) ∧
        ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S → symplecticOmega a b = 0 → χ (a + b) = χ a + χ b + 1 :=
  Iff.rfl

/-- Predicate characterizing deterministic value assignments $\xi : E \to \mathbb{Z}_2$:
$\xi(0) = 0$ and $\xi(a + b) = \xi(a) + \xi(b)$ whenever $a, b \in E^{\mathrm{loc}}$ commute. -/
def IsDetAssignment (ξ : PauliIdx → ZMod 2) : Prop :=
  ξ 0 = 0 ∧
    ∀ a ∈ localPauliFinset, ∀ b ∈ localPauliFinset,
      symplecticOmega a b = 0 → ξ (a + b) = ξ a + ξ b

/-- Defining equivalence for `IsDetAssignment`. -/
@[simp, grind =] lemma isDetAssignment_iff (ξ : PauliIdx → ZMod 2) :
    IsDetAssignment ξ ↔
      ξ 0 = 0 ∧
        ∀ a ∈ localPauliFinset, ∀ b ∈ localPauliFinset,
          symplecticOmega a b = 0 → ξ (a + b) = ξ a + ξ b :=
  Iff.rfl

/-- Extension of $r : \mathrm{Fin}\,3 \to \mathbb{Z}_2$ to `SinglePauliIdx` sending
$0 \mapsto 0$. -/
def extSingleBits (r : Fin 3 → ZMod 2) (u : SinglePauliIdx) : ZMod 2 :=
  if hu : u = 0 then 0 else r (singleNonZeroEquiv ⟨u, hu⟩)

/-- `extSingleBits r` maps `0` to `0`. -/
@[simp] lemma extSingleBits_zero (r : Fin 3 → ZMod 2) : extSingleBits r 0 = 0 := by rfl

/-- `extSingleBits r` maps `(0, 0)` to `0`. -/
@[simp] lemma extSingleBits_zero_zero (r : Fin 3 → ZMod 2) : extSingleBits r (0, 0) = 0 := by rfl

/-- `extSingleBits r` evaluates at $X = (0, 1)$ to $r_0$. -/
@[simp] lemma extSingleBits_X (r : Fin 3 → ZMod 2) : extSingleBits r (0, 1) = r 0 := by
  have hne : ((0, 1) : SinglePauliIdx) ≠ 0 := by decide
  simp only [extSingleBits, hne, ↓reduceDIte, singleNonZeroEquiv_X]

/-- `extSingleBits r` evaluates at $Y = (1, 1)$ to $r_1$. -/
@[simp] lemma extSingleBits_Y (r : Fin 3 → ZMod 2) : extSingleBits r (1, 1) = r 1 := by
  have hne : ((1, 1) : SinglePauliIdx) ≠ 0 := by decide
  simp only [extSingleBits, hne, ↓reduceDIte, singleNonZeroEquiv_Y]

/-- `extSingleBits r` evaluates at $Z = (1, 0)$ to $r_2$. -/
@[simp] lemma extSingleBits_Z (r : Fin 3 → ZMod 2) : extSingleBits r (1, 0) = r 2 := by
  have hne : ((1, 0) : SinglePauliIdx) ≠ 0 := by decide
  simp only [extSingleBits, hne, ↓reduceDIte, singleNonZeroEquiv_Z]

/-- Deterministic assignment $\xi_{r, s} : E \to \mathbb{Z}_2$ associated with local outcome bits
$r, s : \mathrm{Fin}\,3 \to \mathbb{Z}_2$. -/
def bitAssignOfBits (r s : Fin 3 → ZMod 2) (a : PauliIdx) : ZMod 2 :=
  extSingleBits r a.1 + extSingleBits s a.2

/-- Evaluation formula for `bitAssignOfBits`. -/
@[simp, grind =] lemma bitAssignOfBits_apply (r s : Fin 3 → ZMod 2) (a : PauliIdx) :
    bitAssignOfBits r s a = extSingleBits r a.1 + extSingleBits s a.2 := by rfl

/-- Deterministic vertex $d^\xi \in \mathbb{R}^{15}$ with coordinates
$(d^\xi)_a = (-1)^{\xi(a)}$. -/
noncomputable def detVertex (ξ : PauliIdx → ZMod 2) : ExpectationVec :=
  fun a => (-1 : ℝ) ^ (ξ a.1).val

/-- Unapplied definitional expansion of `detVertex`. -/
lemma detVertex_def :
    detVertex = fun (ξ : PauliIdx → ZMod 2) (a : NonZeroPauli) => (-1 : ℝ) ^ (ξ a.1).val := by rfl

/-- Coordinate evaluation of `detVertex`. -/
@[simp, grind =] lemma detVertex_apply (ξ : PauliIdx → ZMod 2) (a : NonZeroPauli) :
    detVertex ξ a = (-1 : ℝ) ^ (ξ a.1).val := by rfl

/-- Deterministic vertex $d(r, s) \in \mathbb{R}^{15}$ parameterized by outcome bits
$r, s : \mathrm{Fin}\,3 \to \mathbb{Z}_2$. -/
noncomputable def detVertexOfBits (r s : Fin 3 → ZMod 2) : ExpectationVec :=
  detVertex (bitAssignOfBits r s)

/-- Unapplied definitional expansion of `detVertexOfBits`. -/
lemma detVertexOfBits_def :
    detVertexOfBits = fun r s => detVertex (bitAssignOfBits r s) := by rfl

/-- Evaluation of `detVertexOfBits r s` on Alice's $i$-th local Pauli is $(-1)^{r_i}$. -/
@[simp] lemma detVertexOfBits_alice (r s : Fin 3 → ZMod 2) (i : Fin 3) :
    detVertexOfBits r s (aliceLocalPauli i) = (-1 : ℝ) ^ (r i).val := by
  have h0 : aliceIdx 0 = ((0, 1), 0) := rfl
  have h1 : aliceIdx 1 = ((1, 1), 0) := rfl
  have h2 : aliceIdx 2 = ((1, 0), 0) := rfl
  fin_cases i <;> simp [detVertexOfBits, h0, h1, h2]

/-- Evaluation of `detVertexOfBits r s` on Bob's $j$-th local Pauli is $(-1)^{s_j}$. -/
@[simp] lemma detVertexOfBits_bob (r s : Fin 3 → ZMod 2) (j : Fin 3) :
    detVertexOfBits r s (bobLocalPauli j) = (-1 : ℝ) ^ (s j).val := by
  have k0 : bobIdx 0 = (0, (0, 1)) := rfl
  have k1 : bobIdx 1 = (0, (1, 1)) := rfl
  have k2 : bobIdx 2 = (0, (1, 0)) := rfl
  fin_cases j <;> simp [detVertexOfBits, k0, k1, k2]

/-- Evaluation of `detVertexOfBits r s` on $A_i \otimes B_j$ is $(-1)^{r_i + s_j}$. -/
@[simp] lemma detVertexOfBits_joint (r s : Fin 3 → ZMod 2) (i j : Fin 3) :
    detVertexOfBits r s (jointNonLocalPauli i j) = (-1 : ℝ) ^ (r i + s j).val := by
  have h0 : aliceIdx 0 = ((0, 1), 0) := rfl
  have h1 : aliceIdx 1 = ((1, 1), 0) := rfl
  have h2 : aliceIdx 2 = ((1, 0), 0) := rfl
  have k0 : bobIdx 0 = (0, (0, 1)) := rfl
  have k1 : bobIdx 1 = (0, (1, 1)) := rfl
  have k2 : bobIdx 2 = (0, (1, 0)) := rfl
  fin_cases i <;> fin_cases j <;> simp [detVertexOfBits, h0, h1, h2, k0, k1, k2]

/-- Projected deterministic vertex $\delta^\xi = \pi(d^\xi) \in \mathbb{R}^9$. -/
noncomputable def detProjVertex (ξ : PauliIdx → ZMod 2) : NonLocalVec :=
  piProj (detVertex ξ)

/-- Unapplied definitional expansion of `detProjVertex`. -/
lemma detProjVertex_def : detProjVertex = fun ξ => piProj (detVertex ξ) := by rfl

/-- Coordinate evaluation of `detProjVertex`. -/
@[simp, grind =] lemma detProjVertex_apply (ξ : PauliIdx → ZMod 2) (a : NonLocalPauli) :
    detProjVertex ξ a = (-1 : ℝ) ^ (ξ a.1).val := by rfl

private lemma detVertexOfBits_injective :
    Function.Injective
      (fun p : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2) => detVertexOfBits p.1 p.2) := by
  rintro ⟨r1, s1⟩ ⟨r2, s2⟩ h
  ext i
  · have hi := congrFun h (aliceLocalPauli i)
    dsimp only at hi ⊢
    rw [detVertexOfBits_alice, detVertexOfBits_alice] at hi
    exact (neg_one_pow_real_eq_iff _ _).mp hi
  · have hi := congrFun h (bobLocalPauli i)
    dsimp only at hi ⊢
    rw [detVertexOfBits_bob, detVertexOfBits_bob] at hi
    exact (neg_one_pow_real_eq_iff _ _).mp hi

/-- Finite set $D$ of the $64$ deterministic vertices of $\mathrm{CL}$. -/
noncomputable def detVertexFinset : Finset ExpectationVec :=
  Finset.univ.image (fun p : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2) => detVertexOfBits p.1 p.2)

/-- Membership criterion for `detVertexFinset`. -/
@[simp] lemma mem_detVertexFinset_iff (x : ExpectationVec) :
    x ∈ detVertexFinset ↔ ∃ r s : Fin 3 → ZMod 2, detVertexOfBits r s = x := by
  simp [detVertexFinset, Prod.exists]

/-- Finite set of the $32$ projected deterministic vertices $\delta^\xi = \pi(d^\xi)$ in
$\mathbb{R}^9$. -/
noncomputable def detProjVertexFinset : Finset NonLocalVec :=
  detVertexFinset.image piProj

/-- Membership criterion for `detProjVertexFinset`. -/
@[simp] lemma mem_detProjVertexFinset_iff (y : NonLocalVec) :
    y ∈ detProjVertexFinset ↔ ∃ r s : Fin 3 → ZMod 2, piProj (detVertexOfBits r s) = y := by
  simp only [detProjVertexFinset, Finset.mem_image, mem_detVertexFinset_iff]
  exact ⟨fun ⟨_, ⟨r, s, h⟩, h'⟩ => ⟨r, s, h ▸ h'⟩, fun ⟨r, s, h⟩ => ⟨_, ⟨r, s, rfl⟩, h⟩⟩

/-- There are $64$ deterministic vertices in $D$. -/
theorem detVertexFinset_card : detVertexFinset.card = 64 := by
  rw [detVertexFinset, Finset.card_image_of_injective _ detVertexOfBits_injective,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  norm_num

/-- Bitwise complement $r_i \mapsto r_i + 1$ on $3$-bit local outcome vectors. -/
def flipBits (r : Fin 3 → ZMod 2) : Fin 3 → ZMod 2 :=
  fun i => r i + 1

/-- Coordinate evaluation of `flipBits`. -/
@[simp, grind =] lemma flipBits_apply (r : Fin 3 → ZMod 2) (i : Fin 3) :
    flipBits r i = r i + 1 := by rfl

/-- Flipping all bits $r_i \mapsto r_i + 1$ and $s_j \mapsto s_j + 1$ preserves the non-local
projection $\pi(d(r, s))$. -/
lemma piProj_detVertexOfBits_flip (r s : Fin 3 → ZMod 2) :
    piProj (detVertexOfBits (flipBits r) (flipBits s)) = piProj (detVertexOfBits r s) := by
  ext a
  rcases a with ⟨⟨a1, a2⟩, ha1, ha2⟩
  simp only [piProj_apply, detVertexOfBits, detVertex_apply, NonLocalPauli.coe_toNonZeroPauli,
    bitAssignOfBits_apply, extSingleBits, flipBits_apply, ha1, ha2, ↓reduceDIte]
  congr 2
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  calc (r (singleNonZeroEquiv ⟨a1, ha1⟩) + 1) + (s (singleNonZeroEquiv ⟨a2, ha2⟩) + 1)
      = (r (singleNonZeroEquiv ⟨a1, ha1⟩) + s (singleNonZeroEquiv ⟨a2, ha2⟩)) + (1 + 1) := by ring
    _ = r (singleNonZeroEquiv ⟨a1, ha1⟩) + s (singleNonZeroEquiv ⟨a2, ha2⟩) := by rw [h11, add_zero]

/-- There are $32$ distinct projected deterministic vertices $\delta^\xi \in \mathbb{R}^9$. -/
theorem detProjVertexFinset_card : detProjVertexFinset.card = 32 := by
  let S : Finset ((Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)) :=
    Finset.univ.filter (fun p => p.1 0 = 0)
  have hS_eq : detProjVertexFinset = S.image (fun p => piProj (detVertexOfBits p.1 p.2)) := by
    ext y
    simp only [mem_detProjVertexFinset_iff, Finset.mem_image, S, Finset.mem_filter,
      Finset.mem_univ, true_and, Prod.exists]
    constructor
    · rintro ⟨r, s, rfl⟩
      rcases zmod2_cases (r 0) with hr0 | hr0
      · exact ⟨r, s, hr0, rfl⟩
      · refine ⟨flipBits r, flipBits s, ?_, piProj_detVertexOfBits_flip r s⟩
        rw [flipBits_apply, hr0]; decide
    · rintro ⟨r, s, _, rfl⟩
      exact ⟨r, s, rfl⟩
  have hinj :
      Set.InjOn
        (fun p : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2) => piProj (detVertexOfBits p.1 p.2))
        (S : Set ((Fin 3 → ZMod 2) × (Fin 3 → ZMod 2))) := by
    rintro ⟨r1, s1⟩ h1 ⟨r2, s2⟩ h2 heq
    have hr1 : r1 0 = 0 := (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2
    have hr2 : r2 0 = 0 := (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2
    have hs : s1 = s2 := by
      ext j
      have hj := congrFun heq (jointNonLocal 0 j)
      simp only [piProj_apply, jointNonLocal_toNonZeroPauli, detVertexOfBits_joint, hr1, hr2,
        zero_add] at hj
      exact (neg_one_pow_real_eq_iff _ _).mp hj
    have hr : r1 = r2 := by
      ext i
      have hi := congrFun heq (jointNonLocal i 0)
      simp only [piProj_apply, jointNonLocal_toNonZeroPauli, detVertexOfBits_joint, hs] at hi
      exact add_right_cancel ((neg_one_pow_real_eq_iff _ _).mp hi)
    exact Prod.ext hr hs
  rw [hS_eq, Finset.card_image_of_injOn hinj]
  have heqS :
      {p : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2) // p.1 0 = 0} ≃
        (Fin 2 → ZMod 2) × (Fin 3 → ZMod 2) :=
    { toFun := fun p => (fun i => p.1.1 i.succ, p.1.2)
      invFun := fun q => ⟨(Fin.cons 0 q.1, q.2), rfl⟩
      left_inv := fun ⟨⟨_, _⟩, hr⟩ => by
        ext i
        · exact Fin.cases hr.symm (fun _ => rfl) i
        · rfl
      right_inv := fun ⟨_, _⟩ => by ext i <;> rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr heqS]
  decide

private lemma pauliIdx_add_self (a : PauliIdx) : a + a = 0 := by revert a; decide

private lemma localPauli_comm_cases {a b : PauliIdx}
    (ha : a ∈ localPauliFinset) (hb : b ∈ localPauliFinset)
    (hab : a ≠ b) (hω : symplecticOmega a b = 0) :
    (a.1 = 0 ∧ b.2 = 0) ∨ (a.2 = 0 ∧ b.1 = 0) := by
  have hdec : ∀ x ∈ localPauliFinset, ∀ y ∈ localPauliFinset,
      x ≠ y → symplecticOmega x y = 0 → (x.1 = 0 ∧ y.2 = 0) ∨ (x.2 = 0 ∧ y.1 = 0) := by decide
  exact hdec a ha b hb hab hω

/-- `bitAssignOfBits r s` satisfies `IsDetAssignment`. -/
lemma isDetAssignment_bitAssignOfBits (r s : Fin 3 → ZMod 2) :
    IsDetAssignment (bitAssignOfBits r s) := by
  refine ⟨by simp [bitAssignOfBits], fun a ha b hb hω => ?_⟩
  by_cases hab : a = b
  · subst hab
    rw [pauliIdx_add_self, bitAssignOfBits_apply, CharTwo.add_self_eq_zero]
    simp
  · rcases localPauli_comm_cases ha hb hab hω with ⟨ha1, hb2⟩ | ⟨ha2, hb1⟩
    · rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
      dsimp only at ha1 hb2; subst ha1; subst hb2
      simp only [bitAssignOfBits_apply, Prod.mk_add_mk, add_zero, zero_add, extSingleBits_zero]
      exact add_comm _ _
    · rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
      dsimp only at ha2 hb1; subst ha2; subst hb1
      simp only [bitAssignOfBits_apply, Prod.mk_add_mk, add_zero, zero_add, extSingleBits_zero]

/-- Characterization of deterministic vertices `detVertex ξ ∈ detVertexFinset`: holds if and only
if $\xi$ is additive on distinct commuting local Pauli indices. -/
theorem detVertex_mem_detVertexFinset_iff (ξ : PauliIdx → ZMod 2) :
    detVertex ξ ∈ detVertexFinset ↔
      ∀ a ∈ localPauliFinset, ∀ b ∈ localPauliFinset,
        a ≠ b → symplecticOmega a b = 0 → ξ (a + b) = ξ a + ξ b := by
  constructor
  · intro hmem a ha b hb hab hω
    obtain ⟨r, s, hrs⟩ := (mem_detVertexFinset_iff _).mp hmem
    have hξ : ∀ c : NonZeroPauli, ξ c.1 = bitAssignOfBits r s c.1 := fun c =>
      (neg_one_pow_real_eq_iff _ _).mp (congrFun hrs c).symm
    have ha0 : a ≠ 0 := (mem_localPauliFinset_iff.mp ha).ne_zero
    have hb0 : b ≠ 0 := (mem_localPauliFinset_iff.mp hb).ne_zero
    have hab0 : a + b ≠ 0 := fun h0 =>
      hab (by calc a = a + (b + b) := by rw [pauliIdx_add_self, add_zero]
        _ = (a + b) + b := (add_assoc a b b).symm
        _ = b := by rw [h0, zero_add])
    rw [hξ ⟨a + b, hab0⟩, hξ ⟨a, ha0⟩, hξ ⟨b, hb0⟩]
    exact (isDetAssignment_bitAssignOfBits r s).2 a ha b hb hω
  · intro hξ
    let r : Fin 3 → ZMod 2 := fun i => ξ (aliceLocalPauli i).1
    let s : Fin 3 → ZMod 2 := fun j => ξ (bobLocalPauli j).1
    rw [mem_detVertexFinset_iff]
    refine ⟨r, s, ?_⟩
    ext p
    rcases nonZeroPauli_cases p with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨i, j, rfl⟩
    · simp [r]
    · simp [s]
    · have hA : (aliceLocalPauli i).1 ∈ localPauliFinset :=
        mem_localPauliFinset_iff.mpr (isLocalPauli_aliceLocalPauli i)
      have hB : (bobLocalPauli j).1 ∈ localPauliFinset :=
        mem_localPauliFinset_iff.mpr (isLocalPauli_bobLocalPauli j)
      have hne : (aliceLocalPauli i).1 ≠ (bobLocalPauli j).1 := by
        fin_cases i <;> fin_cases j <;> decide
      have hω : symplecticOmega (aliceLocalPauli i).1 (bobLocalPauli j).1 = 0 := by
        fin_cases i <;> fin_cases j <;> decide
      have hj : (jointNonLocalPauli i j).1 = (aliceLocalPauli i).1 + (bobLocalPauli j).1 := by simp
      rw [detVertexOfBits_joint, detVertex_apply, hj, hξ _ hA _ hB hne hω]

/-- When $\xi(0) = 0$, `detVertex ξ ∈ detVertexFinset` is equivalent to `IsDetAssignment ξ`. -/
theorem detVertex_mem_detVertexFinset_iff_of_map_zero {ξ : PauliIdx → ZMod 2} (h0 : ξ 0 = 0) :
    detVertex ξ ∈ detVertexFinset ↔ IsDetAssignment ξ := by
  rw [detVertex_mem_detVertexFinset_iff, isDetAssignment_iff]
  refine ⟨fun h => ⟨h0, fun a ha b hb hω => ?_⟩, fun h a ha b hb _ hω => h.2 a ha b hb hω⟩
  by_cases hab : a = b
  · subst hab
    rw [pauliIdx_add_self, h0, CharTwo.add_self_eq_zero]
  · exact h a ha b hb hab hω

/-- Every deterministic assignment $\xi$ is either even or odd on $E^{\mathrm{nl}}$. -/
theorem isEvenOn_or_isOddOn_nonLocal_of_isDetAssignment {ξ : PauliIdx → ZMod 2}
    (hξ : IsDetAssignment ξ) :
    IsEvenOn (nonLocalPauliFinset : Set PauliIdx) ξ ∨
      IsOddOn (nonLocalPauliFinset : Set PauliIdx) ξ := by
  obtain ⟨r', s', hrs⟩ :=
    (mem_detVertexFinset_iff _).mp ((detVertex_mem_detVertexFinset_iff_of_map_zero hξ.1).mpr hξ)
  have hval : ∀ c : NonZeroPauli, ξ c.1 = bitAssignOfBits r' s' c.1 := fun c =>
    (neg_one_pow_real_eq_iff _ _).mp (congrFun hrs c).symm
  let t : ZMod 2 := (r' 0 + r' 1 + r' 2) + (s' 0 + s' 1 + s' 2)
  have htriple :
      ∀ a b : PauliIdx, IsNonLocalPauli a → IsNonLocalPauli b → IsNonLocalPauli (a + b) →
        symplecticOmega a b = 0 → ξ (a + b) = ξ a + ξ b + t := by
    intro a b ha hb hab _
    rw [hval ⟨a + b, hab.ne_zero⟩, hval ⟨a, ha.ne_zero⟩, hval ⟨b, hb.ne_zero⟩]
    rcases (isNonLocalPauli_iff a).mp ha with ⟨ha1, ha2⟩
    rcases (isNonLocalPauli_iff b).mp hb with ⟨hb1, hb2⟩
    rcases (isNonLocalPauli_iff (a + b)).mp hab with ⟨hab1, hab2⟩
    rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
    dsimp only at ha1 ha2 hb1 hb2
    rcases singlePauliIdx_cases a1 with rfl | rfl | rfl | rfl <;>
      rcases singlePauliIdx_cases a2 with rfl | rfl | rfl | rfl <;>
      rcases singlePauliIdx_cases b1 with rfl | rfl | rfl | rfl <;>
      rcases singlePauliIdx_cases b2 with rfl | rfl | rfl | rfl
    all_goals
      first
      | exact absurd rfl ha1
      | exact absurd rfl ha2
      | exact absurd rfl hb1
      | exact absurd rfl hb2
      | (exfalso; revert hab1; decide)
      | (exfalso; revert hab2; decide)
      | (have h11 : (1 : ZMod 2) + 1 = 0 := rfl
         have h20 : (2 : ZMod 2) = 0 := rfl
         simp only [bitAssignOfBits_apply, Prod.fst_add, Prod.snd_add, singlePauliIdx_add_mk, h11,
           add_zero, zero_add, extSingleBits_X, extSingleBits_Y, extSingleBits_Z, t]
         ring_nf
         simp only [h20, mul_zero, add_zero])
  rcases zmod2_cases t with ht | ht
  · left
    refine ⟨fun a ha ha0 => absurd ha0 (mem_nonLocalPauliFinset_iff.mp ha).ne_zero,
      fun a ha b hb hab hω => ?_⟩
    rw [htriple a b (mem_nonLocalPauliFinset_iff.mp ha) (mem_nonLocalPauliFinset_iff.mp hb)
      (mem_nonLocalPauliFinset_iff.mp hab) hω, ht, add_zero]
  · right
    refine ⟨fun a ha ha0 => absurd ha0 (mem_nonLocalPauliFinset_iff.mp ha).ne_zero,
      fun a ha b hb hab hω => ?_⟩
    rw [htriple a b (mem_nonLocalPauliFinset_iff.mp ha) (mem_nonLocalPauliFinset_iff.mp hb)
      (mem_nonLocalPauliFinset_iff.mp hab) hω, ht]

/-! ### 3. Printed Deterministic Tableau Counterexample -/

/-- Expectation vector matching the printed deterministic-vertex tableau in the source text, where
the $(Z \otimes Z)$ coordinate uses $(-1)^{r_1 + s_1}$ instead of $(-1)^{r_2 + s_2}$ while all
other $14$ coordinates agree with `detVertexOfBits r s`. -/
noncomputable def detVertexPrinted (r s : Fin 3 → ZMod 2) : ExpectationVec :=
  fun a => if a = nzZZ then (-1 : ℝ) ^ (r 1 + s 1).val else detVertexOfBits r s a

/-- Coordinate evaluation of `detVertexPrinted`. -/
@[simp] lemma detVertexPrinted_apply (r s : Fin 3 → ZMod 2) (a : NonZeroPauli) :
    detVertexPrinted r s a =
      if a = nzZZ then (-1 : ℝ) ^ (r 1 + s 1).val else detVertexOfBits r s a := by rfl

/-- The printed deterministic-vertex formula does not always lie in `nonSignalingSet`: for
$r = (0, 0, 1)$ and $s = (0, 0, 0)$, the Born probability $p(0, 1 \mid 2, 2)$ equals $-1/2 < 0$. -/
theorem detVertexPrinted_notMem_nonSignalingSet :
    ∃ r s : Fin 3 → ZMod 2, detVertexPrinted r s ∉ nonSignalingSet := by
  let r : Fin 3 → ZMod 2 := fun i => if i = 2 then 1 else 0
  let s : Fin 3 → ZMod 2 := fun _ => 0
  refine ⟨r, s, fun hmem => ?_⟩
  have hprob := (mem_nonSignalingSet_iff _).mp hmem 2 2 0 1
  have hA : aliceLocalPauli 2 ≠ nzZZ := by decide
  have hB : bobLocalPauli 2 ≠ nzZZ := by decide
  have hJ : jointNonLocalPauli 2 2 = nzZZ := Subtype.ext (by decide)
  simp only [bornProbOfExpectation_apply, detVertexPrinted_apply, hA, hB, hJ, ↓reduceIte,
    detVertexOfBits_alice, detVertexOfBits_bob, r, s] at hprob
  norm_num at hprob

/-- The printed deterministic-vertex formula does not always lie in $\Lambda_2^{\mathrm{loc}}$. -/
theorem detVertexPrinted_notMem_lambda2LocSet :
    ∃ r s : Fin 3 → ZMod 2, detVertexPrinted r s ∉ lambda2LocSet := by
  rw [← nonSignalingSet_eq_lambda2LocSet]
  exact detVertexPrinted_notMem_nonSignalingSet

/-! ### 4. Classical Polytopes $\mathrm{CL}$, $\overline{\mathrm{CL}}$, and
$\overline{\mathrm{MP}}$ -/

/-- The classical polytope $\mathrm{CL} = \mathrm{conv}(D) \subset \mathbb{R}^{15}$. -/
noncomputable def classicalPolytopeSet : Set ExpectationVec :=
  convexHull ℝ (detVertexFinset : Set ExpectationVec)

/-- Definitional expansion of `classicalPolytopeSet`. -/
lemma classicalPolytopeSet_def :
    classicalPolytopeSet = convexHull ℝ (detVertexFinset : Set ExpectationVec) := by rfl

/-- The projected classical polytope $\overline{\mathrm{CL}} = \pi(\mathrm{CL}) \subset
\mathbb{R}^9$. -/
noncomputable def barCLSet : Set NonLocalVec :=
  piProj '' classicalPolytopeSet

/-- Definitional expansion of `barCLSet`. -/
lemma barCLSet_def : barCLSet = piProj '' classicalPolytopeSet := by rfl

/-- Membership criterion for `barCLSet`. -/
@[simp] lemma mem_barCLSet_iff (y : NonLocalVec) :
    y ∈ barCLSet ↔ ∃ x ∈ classicalPolytopeSet, piProj x = y := Iff.rfl

/-- $\overline{\mathrm{CL}}$ equals the convex hull of the $32$ projected deterministic vertices
$\delta^\xi$. -/
theorem barCLSet_eq_convexHull :
    barCLSet = convexHull ℝ (detProjVertexFinset : Set NonLocalVec) := by
  rw [barCLSet_def, classicalPolytopeSet_def, LinearMap.image_convexHull, detProjVertexFinset,
    Finset.coe_image]

/-- The intersection polytope $\overline{\mathrm{MP}} = \mathrm{MP} \cap \overline{\mathrm{CL}}
\subset \mathbb{R}^9$. -/
noncomputable def barMPSet : Set NonLocalVec :=
  merminPolytopeSet ∩ barCLSet

/-- Definitional expansion of `barMPSet`. -/
lemma barMPSet_def : barMPSet = merminPolytopeSet ∩ barCLSet := by rfl

/-- Membership criterion for `barMPSet`. -/
@[simp] lemma mem_barMPSet_iff (y : NonLocalVec) :
    y ∈ barMPSet ↔ y ∈ merminPolytopeSet ∧ y ∈ barCLSet := Iff.rfl

/-- Every deterministic vertex belongs to $\mathrm{NS}$. -/
lemma detVertexOfBits_mem_nonSignalingSet (r s : Fin 3 → ZMod 2) :
    detVertexOfBits r s ∈ nonSignalingSet := by
  rw [mem_nonSignalingSet_iff]
  intro i j a b
  rw [bornProbOfExpectation_apply, detVertexOfBits_alice, detVertexOfBits_bob,
    detVertexOfBits_joint, neg_one_pow_real_zmod2_add, neg_one_pow_real_zmod2_add]
  have h1 : (1 : ℝ) + (-1 : ℝ) ^ a.val * (-1 : ℝ) ^ (r i).val +
      (-1 : ℝ) ^ b.val * (-1 : ℝ) ^ (s j).val +
      (-1 : ℝ) ^ a.val * (-1 : ℝ) ^ b.val *
        ((-1 : ℝ) ^ (r i).val * (-1 : ℝ) ^ (s j).val) =
      (1 + (-1 : ℝ) ^ a.val * (-1 : ℝ) ^ (r i).val) *
        (1 + (-1 : ℝ) ^ b.val * (-1 : ℝ) ^ (s j).val) := by ring
  rw [h1]
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    rcases zmod2_cases (r i) with hr | hr <;> rcases zmod2_cases (s j) with hs | hs <;>
    rw [hr, hs] <;> norm_num

/-- $\mathrm{CL} \subseteq \mathrm{NS}$. -/
theorem classicalPolytopeSet_subset_nonSignalingSet :
    classicalPolytopeSet ⊆ nonSignalingSet := by
  rw [classicalPolytopeSet_def, nonSignalingSet_eq_lambda2LocSet, lambda2LocSet_def]
  refine convexHull_min ?_ (Convex.convex_polyhedron lambda2LocHalfspaces)
  intro x hx
  obtain ⟨r, s, rfl⟩ := (mem_detVertexFinset_iff x).mp (Finset.mem_coe.mp hx)
  rw [← lambda2LocSet_def, ← nonSignalingSet_eq_lambda2LocSet]
  exact detVertexOfBits_mem_nonSignalingSet r s

/-- $\mathrm{CL} \subseteq \Lambda_2^{\mathrm{loc}}$. -/
theorem classicalPolytopeSet_subset_lambda2LocSet :
    classicalPolytopeSet ⊆ lambda2LocSet := by
  rw [← nonSignalingSet_eq_lambda2LocSet]
  exact classicalPolytopeSet_subset_nonSignalingSet

/-- Any point $x \in \mathrm{CL}$ whose projection $\pi(x)$ lies in $\mathrm{MP}$ belongs to
$\Lambda_2$. -/
theorem mem_lambda2Set_of_mem_classicalPolytopeSet_of_piProj_mem {x : ExpectationVec}
    (hx : x ∈ classicalPolytopeSet) (hpi : piProj x ∈ merminPolytopeSet) :
    x ∈ lambda2Set := by
  rw [lambda2Set_eq_inter]
  refine ⟨classicalPolytopeSet_subset_lambda2LocSet hx, ?_⟩
  rw [lambda2NlocSet_def, Convex.mem_polyhedron_iff]
  rw [merminPolytopeSet_def, Convex.mem_polyhedron_iff] at hpi
  intro h hh
  obtain ⟨s, hs', rfl⟩ := (mem_lambda2NlocHalfspaces_iff h).mp hh
  have hm : merminHalfspace ⟨s, hs'⟩ ∈ merminHalfspaces :=
    (mem_merminHalfspaces_iff _).mpr ⟨⟨s, hs'⟩, rfl⟩
  have hge := hpi (merminHalfspace ⟨s, hs'⟩) hm
  rw [merminHalfspace_rhs, merminHalfspace_lin_piProj] at hge
  rw [stabilizerHalfspace_rhs, stabilizerHalfspace_lin]
  exact hge

/-- The projection of $\Lambda_2 \cap \mathrm{CL}$ under $\pi$ equals $\overline{\mathrm{MP}}$:
$\pi(\Lambda_2 \cap \mathrm{CL}) = \overline{\mathrm{MP}}$. -/
theorem piProj_image_lambda2Set_inter_classicalPolytopeSet :
    piProj '' (lambda2Set ∩ classicalPolytopeSet) = barMPSet := by
  ext y
  simp only [Set.mem_image, Set.mem_inter_iff, mem_barMPSet_iff, mem_barCLSet_iff]
  exact ⟨fun ⟨x, ⟨hxL, hxC⟩, h⟩ => ⟨h ▸ piProj_image_lambda2Set_subset ⟨x, hxL, rfl⟩, ⟨x, hxC, h⟩⟩,
    fun ⟨hyM, ⟨x, hxC, h⟩⟩ =>
      ⟨x, ⟨mem_lambda2Set_of_mem_classicalPolytopeSet_of_piProj_mem hxC (h ▸ hyM), hxC⟩, h⟩⟩

/-- $\mathrm{CL}$ is not contained in $\Lambda_2$ (by the Peres–Mermin contradiction on
deterministic vertices). -/
theorem not_classicalPolytopeSet_subset_lambda2Set : ¬ (classicalPolytopeSet ⊆ lambda2Set) := by
  intro hsub
  let r : Fin 3 → ZMod 2 := fun i => if i = 0 then 0 else 1
  let s : Fin 3 → ZMod 2 := fun _ => 0
  have hxCL : detVertexOfBits r s ∈ classicalPolytopeSet :=
    subset_convexHull ℝ (detVertexFinset : Set ExpectationVec)
      (Finset.mem_coe.mpr ((mem_detVertexFinset_iff _).mpr ⟨r, s, rfl⟩))
  have hxL : detVertexOfBits r s ∈ lambda2Set := hsub hxCL
  rw [lambda2Set_def, Convex.mem_polyhedron_iff] at hxL
  have hspec := mkStabilizerGamma_spec (isMaxIsotropic_nonLocalIsoSubspace 5) 0 0
  let stab : StabilizerParam :=
    ⟨nonLocalIsoSubspace 5, mkStabilizerGamma (nonLocalIsoSubspace 5) 0 0,
      isMaxIsotropic_nonLocalIsoSubspace 5, hspec.2.2.2.2.1, hspec.2.2.2.2.2⟩
  have hge := hxL (stabilizerHalfspace stab) ((mem_lambda2Halfspaces_iff _).mpr ⟨stab, rfl⟩)
  rw [stabilizerHalfspace_rhs, stabilizerHalfspace_lin] at hge
  have hfilter :
      (Finset.univ.filter (fun a : NonZeroPauli => a.1 ∈ nonLocalIsoSubspace 5)) =
        {nzZZ, nzYY, nzXX} := by decide
  have hg : isoSubspaceGens (nonLocalIsoSubspace 5) = (idxZZ, idxYY) :=
    isoSubspaceGens_nonLocal 5
  have hβ : pauliBeta idxZZ idxYY = 1 := by decide
  have hsum : idxZZ + idxYY = idxXX := by decide
  have hγZZ : stab.γ idxZZ = 0 := by have h := hspec.2.1; rw [hg] at h; exact h
  have hγYY : stab.γ idxYY = 0 := by have h := hspec.2.2.1; rw [hg] at h; exact h
  have hγXX : stab.γ idxXX = 1 := by
    have h := hspec.2.2.2.1; rw [hg, hsum, hβ] at h; simpa using h
  have hZZ_mem : nzZZ.1 ∈ stab.I := by change nzZZ.1 ∈ nonLocalIsoSubspace 5; decide
  have hYY_mem : nzYY.1 ∈ stab.I := by change nzYY.1 ∈ nonLocalIsoSubspace 5; decide
  have hXX_mem : nzXX.1 ∈ stab.I := by change nzXX.1 ∈ nonLocalIsoSubspace 5; decide
  have hlin : stabilizerLin stab (detVertexOfBits r s) = -3 := by
    rw [stabilizerLin_apply]
    have hsum_eq :
        (∑ a : NonZeroPauli, stabilizerCoeff stab a.1 * detVertexOfBits r s a) =
          ∑ a ∈ Finset.univ.filter (fun a : NonZeroPauli => a.1 ∈ nonLocalIsoSubspace 5),
            stabilizerCoeff stab a.1 * detVertexOfBits r s a := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hm : a.1 ∈ nonLocalIsoSubspace 5
      · simp [hm]
      · have hm' : a.1 ∉ stab.I := hm
        simp [hm, stabilizerCoeff_of_notMem hm']
    rw [hsum_eq, hfilter, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · rw [stabilizerCoeff_of_mem hZZ_mem, stabilizerCoeff_of_mem hYY_mem,
        stabilizerCoeff_of_mem hXX_mem]
      have h1 : nzZZ.1 = idxZZ := rfl
      have h2 : nzYY.1 = idxYY := rfl
      have h3 : nzXX.1 = idxXX := rfl
      rw [h1, h2, h3, hγZZ, hγYY, hγXX]
      have hdZZ : detVertexOfBits r s nzZZ = -1 := by
        rw [show nzZZ = jointNonLocalPauli 2 2 from Subtype.ext (by decide), detVertexOfBits_joint]
        simp [r, s]
      have hdYY : detVertexOfBits r s nzYY = -1 := by
        rw [show nzYY = jointNonLocalPauli 1 1 from Subtype.ext (by decide), detVertexOfBits_joint]
        simp [r, s]
      have hdXX : detVertexOfBits r s nzXX = 1 := by
        rw [show nzXX = jointNonLocalPauli 0 0 from Subtype.ext (by decide), detVertexOfBits_joint]
        simp [r, s]
      rw [hdZZ, hdYY, hdXX]; norm_num
    · decide
    · decide
  linarith

/-! ### 5. Classical Lifts of Projected Deterministic Vertices -/

private lemma convexComb_detVertexOfBits_mem_and_piProj {r s : Fin 3 → ZMod 2} {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    α • detVertexOfBits r s + (1 - α) • detVertexOfBits (flipBits r) (flipBits s) ∈
        classicalPolytopeSet ∧
      piProj (α • detVertexOfBits r s + (1 - α) • detVertexOfBits (flipBits r) (flipBits s)) =
        piProj (detVertexOfBits r s) := by
  have hd1 : detVertexOfBits r s ∈ classicalPolytopeSet :=
    subset_convexHull ℝ (detVertexFinset : Set ExpectationVec)
      (Finset.mem_coe.mpr ((mem_detVertexFinset_iff _).mpr ⟨r, s, rfl⟩))
  have hd2 : detVertexOfBits (flipBits r) (flipBits s) ∈ classicalPolytopeSet :=
    subset_convexHull ℝ (detVertexFinset : Set ExpectationVec)
      (Finset.mem_coe.mpr ((mem_detVertexFinset_iff _).mpr ⟨flipBits r, flipBits s, rfl⟩))
  have hconv : Convex ℝ classicalPolytopeSet := by
    rw [classicalPolytopeSet_def]; exact convex_convexHull ℝ _
  refine ⟨hconv hd1 hd2 hα.1 (by linarith [hα.2]) (by ring), ?_⟩
  rw [map_add, map_smul, map_smul, piProj_detVertexOfBits_flip, ← add_smul]
  rw [show α + (1 - α) = (1 : ℝ) by ring, one_smul]

/-- Characterization of lifts of $\delta^\xi = \pi(d(r, s))$ inside $\Lambda_2^{\mathrm{loc}}$:
$x \in \Lambda_2^{\mathrm{loc}}$ satisfies $\pi(x) = \pi(d(r, s))$ if and only if
$x = \alpha\, d(r, s) + (1 - \alpha)\, d(\bar r, \bar s)$ for some $\alpha \in [0, 1]$. -/
theorem mem_lambda2LocSet_and_piProj_eq_iff (r s : Fin 3 → ZMod 2) (x : ExpectationVec) :
    x ∈ lambda2LocSet ∧ piProj x = piProj (detVertexOfBits r s) ↔
      ∃ α ∈ Set.Icc (0 : ℝ) 1,
        x = α • detVertexOfBits r s + (1 - α) • detVertexOfBits (flipBits r) (flipBits s) := by
  constructor
  · rintro ⟨hxLoc, hpi⟩
    have hns : ∀ (i j : Fin 3) (a b : ZMod 2), 0 ≤ bornProbOfExpectation x i j a b := by
      rwa [← nonSignalingSet_eq_lambda2LocSet, mem_nonSignalingSet_iff] at hxLoc
    have hjoint : ∀ i j : Fin 3, x (jointNonLocalPauli i j) = (-1 : ℝ) ^ (r i + s j).val := by
      intro i j
      simpa only [piProj_apply, jointNonLocal_toNonZeroPauli, detVertexOfBits_joint] using
        congrFun hpi (jointNonLocal i j)
    have heq_ab :
        ∀ i j : Fin 3,
          (-1 : ℝ) ^ (r i).val * x (aliceLocalPauli i) =
            (-1 : ℝ) ^ (s j).val * x (bobLocalPauli j) := by
      intro i j
      have hp1 := hns i j (r i) (s j + 1)
      have hp2 := hns i j (r i + 1) (s j)
      rw [bornProbOfExpectation_apply, hjoint] at hp1 hp2
      have hs1 : (-1 : ℝ) ^ (s j + 1).val = -(-1 : ℝ) ^ (s j).val := by
        rw [neg_one_pow_real_zmod2_add]; norm_num
      have hr1 : (-1 : ℝ) ^ (r i + 1).val = -(-1 : ℝ) ^ (r i).val := by
        rw [neg_one_pow_real_zmod2_add]; norm_num
      have hprod1 : (-1 : ℝ) ^ (r i + (s j + 1)).val * (-1 : ℝ) ^ (r i + s j).val = -1 := by
        rw [show r i + (s j + 1) = (r i + s j) + 1 by ring, neg_one_pow_real_zmod2_add]
        have hsq := neg_one_pow_zmod2_sq (r i + s j); norm_num; linarith
      have hprod2 : (-1 : ℝ) ^ ((r i + 1) + s j).val * (-1 : ℝ) ^ (r i + s j).val = -1 := by
        rw [show (r i + 1) + s j = (r i + s j) + 1 by ring, neg_one_pow_real_zmod2_add]
        have hsq := neg_one_pow_zmod2_sq (r i + s j); norm_num; linarith
      rw [hs1, hprod1] at hp1; rw [hr1, hprod2] at hp2; linarith
    let c : ℝ := (-1 : ℝ) ^ (r 0).val * x (aliceLocalPauli 0)
    have hB : ∀ j : Fin 3, x (bobLocalPauli j) = c * (-1 : ℝ) ^ (s j).val := fun j => by
      calc x (bobLocalPauli j)
          = (-1 : ℝ) ^ (s j).val * ((-1 : ℝ) ^ (s j).val * x (bobLocalPauli j)) := by
              rw [← mul_assoc, neg_one_pow_zmod2_sq, one_mul]
        _ = c * (-1 : ℝ) ^ (s j).val := by rw [(heq_ab 0 j).symm, mul_comm]
    have hA : ∀ i : Fin 3, x (aliceLocalPauli i) = c * (-1 : ℝ) ^ (r i).val := fun i => by
      have hi : (-1 : ℝ) ^ (r i).val * x (aliceLocalPauli i) = c :=
        (heq_ab i 0).trans (heq_ab 0 0).symm
      calc x (aliceLocalPauli i)
          = (-1 : ℝ) ^ (r i).val * ((-1 : ℝ) ^ (r i).val * x (aliceLocalPauli i)) := by
              rw [← mul_assoc, neg_one_pow_zmod2_sq, one_mul]
        _ = c * (-1 : ℝ) ^ (r i).val := by rw [hi, mul_comm]
    have hc_lo : -1 ≤ c := by
      have hp := hns 0 0 (r 0) (s 0)
      rw [bornProbOfExpectation_apply, hjoint, neg_one_pow_zmod2_sq, ← heq_ab 0 0] at hp
      change 0 ≤ (1 / 4 : ℝ) * (1 + c + c + 1) at hp; linarith
    have hc_hi : c ≤ 1 := by
      have hp := hns 0 0 (r 0 + 1) (s 0 + 1)
      rw [bornProbOfExpectation_apply, hjoint] at hp
      have hr0 : (-1 : ℝ) ^ (r 0 + 1).val * x (aliceLocalPauli 0) = -c := by
        rw [neg_one_pow_real_zmod2_add]; change ((-1 : ℝ) ^ (r 0).val * (-1) ^ 1) * _ = -c
        dsimp [c]; ring
      have hs0 : (-1 : ℝ) ^ (s 0 + 1).val * x (bobLocalPauli 0) = -c := by
        rw [neg_one_pow_real_zmod2_add]
        calc ((-1 : ℝ) ^ (s 0).val * (-1 : ℝ) ^ (1 : ZMod 2).val) * x (bobLocalPauli 0)
            = -((-1 : ℝ) ^ (s 0).val * x (bobLocalPauli 0)) := by norm_num
          _ = -c := by rw [(heq_ab 0 0).symm]
      have h11 : (1 : ZMod 2) + 1 = 0 := rfl
      have hsum0 : (r 0 + 1) + (s 0 + 1) = r 0 + s 0 := by
        calc (r 0 + 1) + (s 0 + 1) = (r 0 + s 0) + (1 + 1) := by ring
          _ = r 0 + s 0 := by rw [h11, add_zero]
      rw [hr0, hs0, hsum0, neg_one_pow_zmod2_sq] at hp; linarith
    refine ⟨(1 + c) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    ext p
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases nonZeroPauli_cases p with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨i, j, rfl⟩
    · rw [hA i, detVertexOfBits_alice, detVertexOfBits_alice, flipBits_apply,
        neg_one_pow_real_zmod2_add]; norm_num; ring
    · rw [hB j, detVertexOfBits_bob, detVertexOfBits_bob, flipBits_apply,
        neg_one_pow_real_zmod2_add]; norm_num; ring
    · rw [hjoint i j, detVertexOfBits_joint, detVertexOfBits_joint, flipBits_apply, flipBits_apply]
      have h11 : (1 : ZMod 2) + 1 = 0 := rfl
      have hsum : (r i + 1) + (s j + 1) = r i + s j := by
        calc (r i + 1) + (s j + 1) = (r i + s j) + (1 + 1) := by ring
          _ = r i + s j := by rw [h11, add_zero]
      rw [hsum]; ring
  · rintro ⟨α, hα, rfl⟩
    obtain ⟨hmem, hpi⟩ := convexComb_detVertexOfBits_mem_and_piProj (r := r) (s := s) hα
    exact ⟨classicalPolytopeSet_subset_lambda2LocSet hmem, hpi⟩

/-- Characterization of classical lifts of $\delta^\xi = \pi(d(r, s))$ inside $\mathrm{CL}$:
$x \in \mathrm{CL}$ satisfies $\pi(x) = \pi(d(r, s))$ if and only if
$x = \alpha\, d(r, s) + (1 - \alpha)\, d(\bar r, \bar s)$ for some $\alpha \in [0, 1]$. -/
theorem mem_classicalPolytopeSet_and_piProj_eq_iff (r s : Fin 3 → ZMod 2) (x : ExpectationVec) :
    x ∈ classicalPolytopeSet ∧ piProj x = piProj (detVertexOfBits r s) ↔
      ∃ α ∈ Set.Icc (0 : ℝ) 1,
        x = α • detVertexOfBits r s + (1 - α) • detVertexOfBits (flipBits r) (flipBits s) := by
  refine ⟨fun ⟨hxCL, hpi⟩ => (mem_lambda2LocSet_and_piProj_eq_iff r s x).mp
    ⟨classicalPolytopeSet_subset_lambda2LocSet hxCL, hpi⟩, ?_⟩
  rintro ⟨α, hα, rfl⟩
  exact convexComb_detVertexOfBits_mem_and_piProj (r := r) (s := s) hα

/-! ### 6. Canonical Bit-String Representatives -/

/-- Concatenated $6$-bit vector $z = (r_0, r_1, r_2, s_0, s_1, s_2) \in \mathbb{Z}_2^6$ of local
outcome bits $r, s : \mathrm{Fin}\,3 \to \mathbb{Z}_2$. -/
def detBitVec (r s : Fin 3 → ZMod 2) : Fin 6 → ZMod 2 :=
  Fin.append r s

/-- Bitwise complement $\bar z_k = z_k + 1$ on $6$-bit strings $z \in \mathbb{Z}_2^6$. -/
def flipBitVec (z : Fin 6 → ZMod 2) : Fin 6 → ZMod 2 :=
  fun k => z k + 1

/-- Coordinate evaluation of `flipBitVec`. -/
@[simp, grind =] lemma flipBitVec_apply (z : Fin 6 → ZMod 2) (k : Fin 6) :
    flipBitVec z k = z k + 1 := by rfl

/-- `flipBitVec` is an involution on $\mathbb{Z}_2^6$. -/
@[simp] lemma flipBitVec_flipBitVec (z : Fin 6 → ZMod 2) : flipBitVec (flipBitVec z) = z := by
  ext k
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  rw [flipBitVec_apply, flipBitVec_apply, add_assoc, h11, add_zero]

/-- Compatibility of `flipBitVec` and `detBitVec` with `flipBits`. -/
lemma flipBitVec_detBitVec (r s : Fin 3 → ZMod 2) :
    flipBitVec (detBitVec r s) = detBitVec (flipBits r) (flipBits s) := by
  ext k; fin_cases k <;> rfl

/-- Hamming weight $|\{k \in \mathrm{Fin}\,6 \mid z_k \ne 0\}|$ of a $6$-bit vector
$z \in \mathbb{Z}_2^6$. -/
def hammingWeight6 (z : Fin 6 → ZMod 2) : ℕ :=
  (Finset.univ.filter (fun k : Fin 6 => z k ≠ 0)).card

private lemma hammingWeight6_flipBitVec_add (z : Fin 6 → ZMod 2) :
    hammingWeight6 (flipBitVec z) + hammingWeight6 z = 6 := by
  revert z; decide

/-- Canonical representative predicate on $6$-bit strings $z \in \mathbb{Z}_2^6$: either
$\mathrm{wt}(z) < 3$, or $\mathrm{wt}(z) = 3$ and $z_0 = 0$. -/
def IsCanonicalDetBits (z : Fin 6 → ZMod 2) : Prop :=
  hammingWeight6 z < 3 ∨ (hammingWeight6 z = 3 ∧ z 0 = 0)

/-- Defining equivalence for `IsCanonicalDetBits`. -/
@[simp, grind =] lemma isCanonicalDetBits_iff (z : Fin 6 → ZMod 2) :
    IsCanonicalDetBits z ↔ hammingWeight6 z < 3 ∨ (hammingWeight6 z = 3 ∧ z 0 = 0) :=
  Iff.rfl

/-- Decidability of `IsCanonicalDetBits`. -/
instance instDecidablePredIsCanonicalDetBits : DecidablePred IsCanonicalDetBits := fun z =>
  inferInstanceAs (Decidable (hammingWeight6 z < 3 ∨ (hammingWeight6 z = 3 ∧ z 0 = 0)))

/-- Between $z$ and $\bar z = \mathrm{flipBitVec}\, z$, exactly one satisfies
`IsCanonicalDetBits`. -/
theorem isCanonicalDetBits_flipBitVec_iff (z : Fin 6 → ZMod 2) :
    IsCanonicalDetBits (flipBitVec z) ↔ ¬ IsCanonicalDetBits z := by
  have hsum := hammingWeight6_flipBitVec_add z
  rw [isCanonicalDetBits_iff, isCanonicalDetBits_iff, flipBitVec_apply]
  rcases zmod2_cases (z 0) with hz0 | hz0
  · have h10 : ((0 : ZMod 2) + 1 = 0) ↔ False := by decide
    have h00 : ((0 : ZMod 2) = 0) ↔ True := by decide
    rw [hz0, h10, h00, and_false, or_false, and_true]; omega
  · have h11 : ((1 : ZMod 2) + 1 = 0) ↔ True := by decide
    have h10 : ((1 : ZMod 2) = 0) ↔ False := by decide
    rw [hz0, h11, h10, and_true, and_false, or_false]; omega

/-- Exactly $32$ of the $64$ bit strings in $\mathbb{Z}_2^6$ satisfy `IsCanonicalDetBits`. -/
theorem card_filter_isCanonicalDetBits :
    (Finset.univ.filter IsCanonicalDetBits).card = 32 := by
  decide

end Papers.arxiv_2312_10734
