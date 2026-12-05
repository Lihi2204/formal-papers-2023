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

public import PaperLib.Geometry.Convex.DoubleDescription
public import Papers.arxiv_2312_10734.ChshHalfspaces

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Extreme
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Classical Lifts, Tight-Facet Decompositions, and Lifted Deterministic Tableaux

This module formalizes the classical lifting procedure from $\overline{\mathrm{MP}}$ to
$\Lambda_2 \cap \mathrm{CL}$, the tight non-negativity and CHSH facets at $u_0, u_1, u_2, u_3$,
the tight deterministic vertex matrices $R_2^{(i)}$ and their convex-decomposition polytopes,
and the lifted deterministic tableaux realizing $T_3, T_5, T_6, T_7$, under standard Lean axioms.

## Main declarations

- `CanonDetBits`, `canonDetVertex`, `flippedDetVertex`, `canonDetProjVertex`, `classicalLift`,
  `classicalLift_mem_and_piProj`, `halfspaceSlack_eq_zero_of_pos_weight`:
  canonical $32$-element deterministic representative indexing, classical lifts into
  $\Lambda_2 \cap \mathrm{CL}$, and the tight-facet support theorem.
- `activeNnParams`, `activeChshParams`, `activeHalfspaces_nnHalfspaces_uVec`,
  `activeHalfspaces_chshHalfspaces_uVec`, `card_activeHalfspaces_barCLHalfspaces_uVec`:
  characterization and counts ($1, 3, 1, 1$ NN; $6, 6, 3, 3$ CHSH; $7, 9, 4, 4$ total) of the
  facets of $\overline{\mathrm{CL}}$ tight at $u_0, u_1, u_2, u_3$.
- `tightDetVertices`, `r2ColCount`, `r2BitVec`, `r2Cols`, `r2Parity`, `r2Weights`,
  `image_r2Cols_eq_tightDetVertices`, `r2Weights_spec`, `r2Weights_unique_of_ne_two`,
  `r2FeasibleSet`, `r2TwoExtremeVec`, `r2FeasibleSet_two_eq_convexHull`,
  `extremePoints_r2FeasibleSet_two`:
  tight deterministic vertex matrices $R_2^{(i)}$, parity classification, unique solutions for
  $i = 0, 1, 3$, and the $3$-vertex simplex of convex decompositions for $i = 2$.
- `table5ColCount`, `table5Alpha`, `table5LiftCols`, `uniformMix_table5LiftCols`,
  `u0AlphaPrinted`, `u0PrintedLift`:
  lifted deterministic columns realizing $T_3, T_5, T_6, T_7$ together with the alternative
  fourth-column sign witness for $u_0$.

## Source correspondence

- `ClassInt-v32.tex` (`arXiv:2312.10734v1`):
  - Section 1 (lines 236–279), Equation (1): classical-lift
    representatives $T_3, T_5, T_6, T_7$.
  - Section 5.1–5.2 (lines 1592–2192), Equations (22)–(29), Lemma 5.3,
    Tables 2–5, Proposition 5.4, Remark 5.5: classical lifts,
    tight facets, tight deterministic decompositions, and lifted tableaux.
  - Appendices C & D (lines 2719–2746): proofs of Lemma 5.3 and Proposition 5.4, including the
    $4 \times 4$ linear system for $u_0$.

## Formalization Notes

- In Appendix D (line 2743), the fourth equation of the $u_0$ decomposition system (corresponding
  to $Y \otimes X$) is printed as $\frac{1}{2} = q_1 + q_2 + q_3 + q_4$ rather than
  $\frac{1}{2} = -q_1 + q_2 + q_3 + q_4$; we prove both the inconsistency of the literal system
  (`u0LinearSystemPrinted_inconsistent`) and the unique solution $(1/4)^4$ of the repaired system
  (`u0LinearSystem_unique`).
- In Section 5.2 (line 2185), the binary parameter tuple for $u_0$ under the least-Hamming-weight
  convention of Remark 5.2 is printed as $\alpha = (0, 0, 1, 1)$, whereas Table 5(a) and $T_3$ use
  $\alpha = (0, 0, 1, 0)$ (since column 4 has canonical weight-$3$ bit string $(0,0,1,0,1,1)$ with
  first bit $0$, and Table 5(a) selects its bitwise complement $(1,1,0,1,0,0)$). Both tuples are
  formalized (`table5Alpha 0` and `u0AlphaPrinted`).
-/

public section

namespace Papers.arxiv_2312_10734

open scoped Matrix

@[simp] private lemma zmod2_val_zero : (0 : ZMod 2).val = 0 := rfl
@[simp] private lemma zmod2_val_one : (1 : ZMod 2).val = 1 := rfl
@[simp] private lemma zmod2_two_eq_zero : (2 : ZMod 2) = 0 := rfl
@[simp] private lemma zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := rfl

/-! ### 1. Canonical Deterministic Representatives and Classical Lifts -/

/-- Subtype of the $32$ canonical $6$-bit deterministic outcome representatives. -/
abbrev CanonDetBits : Type :=
  {z : Fin 6 → ZMod 2 // IsCanonicalDetBits z}

/-- Cardinality of `CanonDetBits` is $32$. -/
theorem card_canonDetBits : Fintype.card CanonDetBits = 32 := by
  rw [Fintype.card_subtype]
  exact card_filter_isCanonicalDetBits

/-- Deterministic assignment $\xi_z : E \to \mathbb{Z}_2$ associated with a $6$-bit string
$z = (r_0, r_1, r_2, s_0, s_1, s_2) \in \mathbb{Z}_2^6$. -/
def bitAssignOfVec6 (z : Fin 6 → ZMod 2) : PauliIdx → ZMod 2 :=
  bitAssignOfBits (fun i => z (Fin.castAdd 3 i)) (fun j => z (Fin.natAdd 3 j))

/-- Unapplied definitional expansion of `bitAssignOfVec6`. -/
lemma bitAssignOfVec6_def (z : Fin 6 → ZMod 2) :
    bitAssignOfVec6 z =
      bitAssignOfBits (fun i => z (Fin.castAdd 3 i)) (fun j => z (Fin.natAdd 3 j)) := by rfl

/-- Deterministic vertex $d(z) \in \mathbb{R}^{15}$ associated with $z \in \mathbb{Z}_2^6$. -/
noncomputable def detVertexOfVec6 (z : Fin 6 → ZMod 2) : ExpectationVec :=
  detVertexOfBits (fun i => z (Fin.castAdd 3 i)) (fun j => z (Fin.natAdd 3 j))

/-- Unapplied definitional expansion of `detVertexOfVec6`. -/
lemma detVertexOfVec6_def (z : Fin 6 → ZMod 2) :
    detVertexOfVec6 z =
      detVertexOfBits (fun i => z (Fin.castAdd 3 i)) (fun j => z (Fin.natAdd 3 j)) := by rfl

/-- Evaluation of `detVertexOfVec6` on Alice's $i$-th local Pauli. -/
@[simp]
lemma detVertexOfVec6_alice (z : Fin 6 → ZMod 2) (i : Fin 3) :
    detVertexOfVec6 z (aliceLocalPauli i) = (-1 : ℝ) ^ (z (Fin.castAdd 3 i)).val := by
  rw [detVertexOfVec6_def, detVertexOfBits_alice]

/-- Evaluation of `detVertexOfVec6` on Bob's $j$-th local Pauli. -/
@[simp]
lemma detVertexOfVec6_bob (z : Fin 6 → ZMod 2) (j : Fin 3) :
    detVertexOfVec6 z (bobLocalPauli j) = (-1 : ℝ) ^ (z (Fin.natAdd 3 j)).val := by
  rw [detVertexOfVec6_def, detVertexOfBits_bob]

/-- Evaluation of `detVertexOfVec6` on $A_i \otimes B_j$. -/
@[simp]
lemma detVertexOfVec6_joint (z : Fin 6 → ZMod 2) (i j : Fin 3) :
    detVertexOfVec6 z (jointNonLocalPauli i j) =
      (-1 : ℝ) ^ (z (Fin.castAdd 3 i) + z (Fin.natAdd 3 j)).val := by
  rw [detVertexOfVec6_def, detVertexOfBits_joint]

private lemma detVertexOfVec6_flipBitVec (z : Fin 6 → ZMod 2) :
    detVertexOfVec6 (flipBitVec z) =
      detVertexOfBits (flipBits (fun i => z (Fin.castAdd 3 i)))
        (flipBits (fun j => z (Fin.natAdd 3 j))) := by
  rw [detVertexOfVec6_def]
  congr 1 <;> ext k <;> simp

/-- Every `detVertexOfVec6 z` belongs to `detVertexFinset`. -/
lemma detVertexOfVec6_mem_detVertexFinset (z : Fin 6 → ZMod 2) :
    detVertexOfVec6 z ∈ detVertexFinset :=
  (mem_detVertexFinset_iff _).mpr ⟨_, _, (detVertexOfVec6_def z).symm⟩

/-- Every `piProj (detVertexOfVec6 z)` belongs to `detProjVertexFinset`. -/
lemma piProj_detVertexOfVec6_mem_detProjVertexFinset (z : Fin 6 → ZMod 2) :
    piProj (detVertexOfVec6 z) ∈ detProjVertexFinset :=
  (mem_detProjVertexFinset_iff _).mpr ⟨_, _, congrArg piProj (detVertexOfVec6_def z).symm⟩

/-- Canonical deterministic vertex $d^z \in \mathbb{R}^{15}$ for $z \in \mathrm{CanonDetBits}$. -/
noncomputable def canonDetVertex (z : CanonDetBits) : ExpectationVec :=
  detVertexOfVec6 z.1

/-- Unapplied definitional expansion of `canonDetVertex`. -/
lemma canonDetVertex_def (z : CanonDetBits) : canonDetVertex z = detVertexOfVec6 z.1 := by rfl

/-- Antipodal (outcome-flipped) deterministic vertex $d^{\bar z} \in \mathbb{R}^{15}$ for
$z \in \mathrm{CanonDetBits}$. -/
noncomputable def flippedDetVertex (z : CanonDetBits) : ExpectationVec :=
  detVertexOfVec6 (flipBitVec z.1)

/-- Unapplied definitional expansion of `flippedDetVertex`. -/
lemma flippedDetVertex_def (z : CanonDetBits) :
    flippedDetVertex z = detVertexOfVec6 (flipBitVec z.1) := by rfl

/-- Projected deterministic vertex $\delta^z = \pi(d^z) \in \mathbb{R}^9$ for
$z \in \mathrm{CanonDetBits}$. -/
noncomputable def canonDetProjVertex (z : CanonDetBits) : NonLocalVec :=
  piProj (canonDetVertex z)

/-- Unapplied definitional expansion of `canonDetProjVertex`. -/
lemma canonDetProjVertex_def (z : CanonDetBits) :
    canonDetProjVertex z = piProj (canonDetVertex z) := by rfl

/-- Both $d^z$ and $d^{\bar z}$ project under $\pi$ to $\delta^z$. -/
@[simp]
lemma piProj_flippedDetVertex (z : CanonDetBits) :
    piProj (flippedDetVertex z) = canonDetProjVertex z := by
  rw [flippedDetVertex_def, canonDetProjVertex_def, canonDetVertex_def,
    detVertexOfVec6_flipBitVec, detVertexOfVec6_def, piProj_detVertexOfBits_flip]

private lemma eq_or_flipBitVec_of_piProj_detVertexOfVec6_eq {z1 z2 : Fin 6 → ZMod 2}
    (h : piProj (detVertexOfVec6 z1) = piProj (detVertexOfVec6 z2)) :
    z1 = z2 ∨ z1 = flipBitVec z2 := by
  let t : ZMod 2 := z1 (Fin.castAdd 3 0) + z2 (Fin.castAdd 3 0)
  have hjoint : ∀ i j : Fin 3,
      z1 (Fin.castAdd 3 i) + z1 (Fin.natAdd 3 j) =
        z2 (Fin.castAdd 3 i) + z2 (Fin.natAdd 3 j) := by
    intro i j
    have hij := congrFun h (jointNonLocal i j)
    simp only [piProj_apply, jointNonLocal_toNonZeroPauli, detVertexOfVec6_joint] at hij
    exact (neg_one_pow_real_eq_iff _ _).mp hij
  have h20 : (2 : ZMod 2) = 0 := rfl
  have hs : ∀ j : Fin 3, z1 (Fin.natAdd 3 j) = z2 (Fin.natAdd 3 j) + t := fun j => by
    have h0j := hjoint 0 j
    dsimp only [t]
    calc z1 (Fin.natAdd 3 j)
        = (z1 (Fin.castAdd 3 0) + z1 (Fin.natAdd 3 j)) + z1 (Fin.castAdd 3 0) := by
          ring_nf; simp [h20]
      _ = (z2 (Fin.castAdd 3 0) + z2 (Fin.natAdd 3 j)) + z1 (Fin.castAdd 3 0) := by rw [h0j]
      _ = z2 (Fin.natAdd 3 j) + (z1 (Fin.castAdd 3 0) + z2 (Fin.castAdd 3 0)) := by ring
  have hr : ∀ i : Fin 3, z1 (Fin.castAdd 3 i) = z2 (Fin.castAdd 3 i) + t := fun i => by
    have hi0 := hjoint i 0
    rw [hs 0] at hi0
    let b0 : Fin 6 := Fin.natAdd 3 (0 : Fin 3)
    change z1 (Fin.castAdd 3 i) + (z2 b0 + t) = z2 (Fin.castAdd 3 i) + z2 b0 at hi0
    calc z1 (Fin.castAdd 3 i)
        = (z1 (Fin.castAdd 3 i) + (z2 b0 + t)) + (z2 b0 + t) := by ring_nf; simp [h20]
      _ = (z2 (Fin.castAdd 3 i) + z2 b0) + (z2 b0 + t) := by rw [hi0]
      _ = z2 (Fin.castAdd 3 i) + t := by ring_nf; simp [h20]
  rcases zmod2_cases t with ht | ht
  · left
    ext k
    fin_cases k
    · simpa [ht] using hr 0
    · simpa [ht] using hr 1
    · simpa [ht] using hr 2
    · simpa [ht] using hs 0
    · simpa [ht] using hs 1
    · simpa [ht] using hs 2
  · right
    ext k
    fin_cases k
    · simpa [ht] using hr 0
    · simpa [ht] using hr 1
    · simpa [ht] using hr 2
    · simpa [ht] using hs 0
    · simpa [ht] using hs 1
    · simpa [ht] using hs 2

/-- Distinct canonical bit strings yield distinct projected deterministic vertices $\delta^z$. -/
theorem canonDetProjVertex_injective : Function.Injective canonDetProjVertex := by
  intro z1 z2 h
  rcases eq_or_flipBitVec_of_piProj_detVertexOfVec6_eq h with heq | hflip
  · exact Subtype.ext heq
  · exfalso
    have hc : IsCanonicalDetBits (flipBitVec z2.1) := hflip ▸ z1.2
    exact (isCanonicalDetBits_flipBitVec_iff z2.1).mp hc z2.2

/-- `canonDetProjVertex` enumerates `detProjVertexFinset` without repetition. -/
theorem image_canonDetProjVertex :
    Finset.univ.image canonDetProjVertex = detProjVertexFinset := by
  refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) ?_
  · obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hy
    exact piProj_detVertexOfVec6_mem_detProjVertexFinset z.1
  · rw [Finset.card_image_of_injective _ canonDetProjVertex_injective, Finset.card_univ,
      card_canonDetBits, detProjVertexFinset_card]

/-- Classical lift $\tilde x = \sum_z q_z \bigl(\alpha_z d^z + (1 - \alpha_z) d^{\bar z}\bigr)
\in \mathbb{R}^{15}$ parameterized by convex weights $q$ and segment coordinates $\alpha$. -/
noncomputable def classicalLift (q α : CanonDetBits → ℝ) : ExpectationVec :=
  ∑ z : CanonDetBits, q z • (α z • canonDetVertex z + (1 - α z) • flippedDetVertex z)

/-- Unapplied definitional expansion of `classicalLift`. -/
lemma classicalLift_def (q α : CanonDetBits → ℝ) :
    classicalLift q α =
      ∑ z : CanonDetBits, q z • (α z • canonDetVertex z + (1 - α z) • flippedDetVertex z) := by
  rfl

/-- Classical lift theorem: if $x = \sum_z q_z \delta^z$ is a convex decomposition of
$x \in \mathrm{MP}$ (so $x \in \overline{\mathrm{MP}}$) and $\alpha_z \in [0, 1]$ for all $z$,
then $\mathrm{classicalLift}\, q\, \alpha \in \Lambda_2 \cap \mathrm{CL}$ and
$\pi(\mathrm{classicalLift}\, q\, \alpha) = x$. -/
theorem classicalLift_mem_and_piProj {q α : CanonDetBits → ℝ} {x : NonLocalVec}
    (hq_nn : ∀ z, 0 ≤ q z) (hq_sum : ∑ z, q z = 1)
    (hq_proj : ∑ z, q z • canonDetProjVertex z = x)
    (hα : ∀ z, α z ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ merminPolytopeSet) :
    classicalLift q α ∈ lambda2Set ∩ classicalPolytopeSet ∧
      piProj (classicalLift q α) = x := by
  have hterm : ∀ z : CanonDetBits,
      α z • canonDetVertex z + (1 - α z) • flippedDetVertex z ∈ classicalPolytopeSet ∧
        piProj (α z • canonDetVertex z + (1 - α z) • flippedDetVertex z) =
          canonDetProjVertex z := by
    intro z
    rw [canonDetVertex_def, flippedDetVertex_def, canonDetProjVertex_def, canonDetVertex_def,
      detVertexOfVec6_flipBitVec, detVertexOfVec6_def]
    exact (mem_classicalPolytopeSet_and_piProj_eq_iff _ _ _).mpr ⟨α z, hα z, rfl⟩
  have hconv : Convex ℝ classicalPolytopeSet := by
    rw [classicalPolytopeSet_def]; exact convex_convexHull ℝ _
  have hCL : classicalLift q α ∈ classicalPolytopeSet := by
    rw [classicalLift_def]
    exact hconv.sum_mem (fun z _ => hq_nn z) hq_sum (fun z _ => (hterm z).1)
  have hpi : piProj (classicalLift q α) = x := by
    rw [classicalLift_def, map_sum]
    have hsum_eq :
        (∑ z : CanonDetBits,
          piProj (q z • (α z • canonDetVertex z + (1 - α z) • flippedDetVertex z))) =
          ∑ z : CanonDetBits, q z • canonDetProjVertex z :=
      Finset.sum_congr rfl fun z _ => by rw [map_smul, (hterm z).2]
    exact hsum_eq.trans hq_proj
  exact ⟨⟨mem_lambda2Set_of_mem_classicalPolytopeSet_of_piProj_mem hCL (hpi.symm ▸ hx), hCL⟩, hpi⟩

/-- Tight-facet support lemma: if $x = \sum_i q_i \delta_i$ with $q_i \ge 0$ and $\sum_i q_i = 1$,
and $h$ has non-negative slack on every $\delta_i$ and zero slack at $x$, then every index $i$
with $q_i > 0$ satisfies `halfspaceSlack h (δ i) = 0`. -/
theorem halfspaceSlack_eq_zero_of_pos_weight {ι : Type*} [Fintype ι]
    {δ : ι → NonLocalVec} {q : ι → ℝ} {x : NonLocalVec}
    (hq_nn : ∀ i, 0 ≤ q i) (hq_sum : ∑ i, q i = 1) (hx : ∑ i, q i • δ i = x)
    {h : Convex.AffineHalfspace ℝ NonLocalVec}
    (hval : ∀ i, 0 ≤ halfspaceSlack h (δ i)) (htight : halfspaceSlack h x = 0)
    {i : ι} (hpos : 0 < q i) :
    halfspaceSlack h (δ i) = 0 := by
  have hsum_slack : ∑ j : ι, q j * halfspaceSlack h (δ j) = 0 := by
    calc ∑ j : ι, q j * halfspaceSlack h (δ j)
        = ∑ j : ι, q j * h.lin (δ j) - (∑ j : ι, q j) * h.rhs := by
          simp only [halfspaceSlack_apply, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
      _ = h.lin (∑ j : ι, q j • δ j) - 1 * h.rhs := by
          rw [hq_sum, map_sum]; simp [map_smul, smul_eq_mul]
      _ = halfspaceSlack h x := by rw [hx, one_mul, halfspaceSlack_apply]
      _ = 0 := htight
  have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_nonneg (hq_nn j) (hval j))).mp hsum_slack i (Finset.mem_univ i)
  exact (mul_eq_zero.mp hterm_zero).resolve_left hpos.ne'

/-- Specialization of `halfspaceSlack_eq_zero_of_pos_weight` to `CanonDetBits` and
`canonDetProjVertex`. -/
theorem halfspaceSlack_canonDetProjVertex_eq_zero_of_pos_weight
    {q : CanonDetBits → ℝ} {x : NonLocalVec}
    (hq_nn : ∀ z, 0 ≤ q z) (hq_sum : ∑ z, q z = 1)
    (hx : ∑ z, q z • canonDetProjVertex z = x)
    {h : Convex.AffineHalfspace ℝ NonLocalVec}
    (hval : ∀ z, 0 ≤ halfspaceSlack h (canonDetProjVertex z))
    (htight : halfspaceSlack h x = 0) {z : CanonDetBits} (hpos : 0 < q z) :
    halfspaceSlack h (canonDetProjVertex z) = 0 :=
  halfspaceSlack_eq_zero_of_pos_weight hq_nn hq_sum hx hval htight hpos

/-! ### 2. Tight Non-Negativity and CHSH Facets at $u_0, u_1, u_2, u_3$ -/

/-- Explicit $4$-term evaluation of `(chshHalfspace (chshParamEquiv.symm ((i, j), c))).lin y`. -/
lemma chshHalfspace_lin_symm_apply (i j : Fin 3) (c : ZMod 2 × ZMod 2 × ZMod 2)
    (y : NonLocalVec) :
    (chshHalfspace (chshParamEquiv.symm ((i, j), c))).lin y =
      (-1 : ℝ) ^ c.1.val * y (jointNonLocal (fin3OtherTwo i).1 (fin3OtherTwo j).1) +
        (-1 : ℝ) ^ c.2.1.val * y (jointNonLocal (fin3OtherTwo i).1 (fin3OtherTwo j).2) +
        (-1 : ℝ) ^ c.2.2.val * y (jointNonLocal (fin3OtherTwo i).2 (fin3OtherTwo j).1) +
        (-1 : ℝ) ^ (c.1 + c.2.1 + c.2.2 + 1).val *
          y (jointNonLocal (fin3OtherTwo i).2 (fin3OtherTwo j).2) := by
  rw [chshHalfspace_lin_apply, chshParamEquiv_symm_Ω, chshParamEquiv_symm_γ,
    ← Equiv.sum_comp nonLocalPauliEquiv.symm]
  have heq_symm : ∀ q : Fin 3 × Fin 3, nonLocalPauliEquiv.symm q = jointNonLocal q.1 q.2 :=
    fun _ => rfl
  simp only [heq_symm]
  have hg :
      mkChshGamma i j c (jointNonLocal (fin3OtherTwo i).1 (fin3OtherTwo j).1).1 = c.1 ∧
      mkChshGamma i j c (jointNonLocal (fin3OtherTwo i).1 (fin3OtherTwo j).2).1 = c.2.1 ∧
      mkChshGamma i j c (jointNonLocal (fin3OtherTwo i).2 (fin3OtherTwo j).1).1 = c.2.2 ∧
      mkChshGamma i j c (jointNonLocal (fin3OtherTwo i).2 (fin3OtherTwo j).2).1 =
        c.1 + c.2.1 + c.2.2 + 1 := by
    rcases c with ⟨c1, c2, c3⟩
    fin_cases i <;> fin_cases j <;> fin_cases c1 <;> fin_cases c2 <;> fin_cases c3 <;> decide
  set r := fin3OtherTwo i
  set col := fin3OtherTwo j
  have hfilter :
      (Finset.univ.filter (fun q : Fin 3 × Fin 3 =>
        (jointNonLocal q.1 q.2).1 ∈ cncBoundary (t2BarCncOf i j))) =
        {(r.1, col.1), (r.1, col.2), (r.2, col.1), (r.2, col.2)} := by
    dsimp only [r, col]; fin_cases i <;> fin_cases j <;> decide +revert
  have hdist :
      (r.1, col.1) ≠ (r.1, col.2) ∧ (r.1, col.1) ≠ (r.2, col.1) ∧
      (r.1, col.1) ≠ (r.2, col.2) ∧ (r.1, col.2) ≠ (r.2, col.1) ∧
      (r.1, col.2) ≠ (r.2, col.2) ∧ (r.2, col.1) ≠ (r.2, col.2) := by
    dsimp only [r, col]; fin_cases i <;> fin_cases j <;> decide +revert
  have hsum_eq :
      (∑ q : Fin 3 × Fin 3,
        (if (jointNonLocal q.1 q.2).1 ∈ cncBoundary (t2BarCncOf i j) then
          (-1 : ℝ) ^ (mkChshGamma i j c (jointNonLocal q.1 q.2).1).val else 0) *
          y (jointNonLocal q.1 q.2)) =
        ∑ q ∈ Finset.univ.filter (fun q : Fin 3 × Fin 3 =>
          (jointNonLocal q.1 q.2).1 ∈ cncBoundary (t2BarCncOf i j)),
          (-1 : ℝ) ^ (mkChshGamma i j c (jointNonLocal q.1 q.2).1).val *
            y (jointNonLocal q.1 q.2) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs <;> simp
  rw [hsum_eq, hfilter, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
    Finset.sum_singleton]
  · rw [hg.1, hg.2.1, hg.2.2.1, hg.2.2.2]; ring
  · simp [hdist.2.2.2.2.2]
  · simp [hdist.2.2.2.1, hdist.2.2.2.2.1]
  · simp [hdist.1, hdist.2.1, hdist.2.2.1]

/-- Every halfspace $h \in H_2$ (`barCLHalfspaces`) has non-negative slack on every projected
deterministic vertex $\delta \in V_2$ (`detProjVertexFinset`). -/
lemma halfspaceSlack_nonneg_of_mem_barCLHalfspaces {h : Convex.AffineHalfspace ℝ NonLocalVec}
    (hh : h ∈ barCLHalfspaces) {y : NonLocalVec} (hy : y ∈ detProjVertexFinset) :
    0 ≤ halfspaceSlack h y := by
  obtain ⟨r, s, rfl⟩ := (mem_detProjVertexFinset_iff y).mp hy
  rcases (mem_barCLHalfspaces_iff h).mp hh with hchsh | hnn
  · obtain ⟨p, rfl⟩ := (mem_chshHalfspaces_iff h).mp hchsh
    rcases hp : chshParamEquiv p with ⟨⟨i, j⟩, ⟨g1, g2, g3⟩⟩
    have hp' : p = chshParamEquiv.symm ((i, j), (g1, g2, g3)) := by
      rw [← hp, Equiv.symm_apply_apply]
    rw [hp', halfspaceSlack_apply, chshHalfspace_rhs, chshHalfspace_lin_symm_apply]
    simp only [piProj_apply, jointNonLocal_toNonZeroPauli, detVertexOfBits_joint,
      ← neg_one_pow_real_zmod2_add]
    set u1 : ZMod 2 := g1 + (r (fin3OtherTwo i).1 + s (fin3OtherTwo j).1)
    set u2 : ZMod 2 := g2 + (r (fin3OtherTwo i).1 + s (fin3OtherTwo j).2)
    set u3 : ZMod 2 := g3 + (r (fin3OtherTwo i).2 + s (fin3OtherTwo j).1)
    have h4 : g1 + g2 + g3 + 1 + (r (fin3OtherTwo i).2 + s (fin3OtherTwo j).2) =
        u1 + u2 + u3 + 1 := by
      have h20 : (2 : ZMod 2) = 0 := rfl
      dsimp only [u1, u2, u3]; ring_nf; simp [h20]
    rw [h4]
    rcases zmod2_cases u1 with h1 | h1 <;> rcases zmod2_cases u2 with h2 | h2 <;>
      rcases zmod2_cases u3 with h3 | h3 <;> rw [h1, h2, h3] <;>
      simp [show (1 : ZMod 2) + 1 = 0 from rfl] <;> norm_num
  · obtain ⟨a, b, rfl⟩ := (mem_nnHalfspaces_iff h).mp hnn
    obtain ⟨⟨i, j⟩, rfl⟩ := nonLocalPauliEquiv.symm.surjective a
    change 0 ≤ halfspaceSlack (nnHalfspace (jointNonLocal i j) b) (piProj (detVertexOfBits r s))
    rw [halfspaceSlack_apply, nnHalfspace_lin_apply, nnHalfspace_rhs, piProj_apply,
      jointNonLocal_toNonZeroPauli, detVertexOfBits_joint, ← neg_one_pow_real_zmod2_add]
    rcases zmod2_cases (b + (r i + s j)) with hb | hb <;> simp [hb]

/-- Parameter set of tight NN box inequalities `((i, j), s)` at `uVec k` ($k = 0, 1, 2, 3$). -/
def activeNnParams : Fin 4 → Finset ((Fin 3 × Fin 3) × ZMod 2)
  | 0 => {((0, 0), 1)}
  | 1 => {((0, 0), 1), ((1, 1), 0), ((2, 2), 1)}
  | 2 => {((1, 1), 0)}
  | 3 => {((2, 2), 1)}

/-- Parameter set of tight CHSH inequalities `((i, j), (g1, g2, g3))` at `uVec k`
($k = 0, 1, 2, 3$). -/
def activeChshParams : Fin 4 → Finset ((Fin 3 × Fin 3) × (ZMod 2 × ZMod 2 × ZMod 2))
  | 0 => {((0, 0), (0, 0, 0)), ((0, 2), (1, 0, 0)), ((1, 1), (1, 1, 0)),
          ((1, 2), (1, 0, 0)), ((2, 1), (1, 1, 1)), ((2, 2), (1, 1, 1))}
  | 1 => {((0, 0), (0, 0, 0)), ((0, 0), (0, 1, 1)), ((1, 1), (1, 0, 1)),
          ((1, 1), (1, 1, 0)), ((2, 2), (1, 0, 0)), ((2, 2), (1, 1, 1))}
  | 2 => {((0, 0), (0, 0, 0)), ((0, 2), (1, 0, 0)), ((2, 2), (1, 1, 1))}
  | 3 => {((0, 0), (0, 0, 0)), ((1, 1), (1, 1, 0)), ((2, 2), (1, 1, 1))}

private def uIntMat6 : Fin 4 → Fin 3 → Fin 3 → ℤ
  | 0 => ![![6, 0, 0], ![3, -3, -3], ![-3, -3, 3]]
  | 1 => ![![6, 0, 0], ![0, -6, 0], ![0, 0, 6]]
  | 2 => ![![3, 0, 0], ![3, -6, 0], ![0, -3, 3]]
  | 3 => ![![4, 2, 0], ![2, -4, -2], ![-2, 0, 6]]

private lemma uVec_jointNonLocal_eq_div6 (k : Fin 4) (i j : Fin 3) :
    uVec k (jointNonLocal i j) = (uIntMat6 k i j : ℝ) / 6 := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [uIntMat6] <;> norm_num

private def nnSlackInt6 (p : (Fin 3 × Fin 3) × ZMod 2) (m : Fin 3 → Fin 3 → ℤ) : ℤ :=
  6 + (-1 : ℤ) ^ p.2.val * m p.1.1 p.1.2

private def chshSlackInt6 (p : (Fin 3 × Fin 3) × (ZMod 2 × ZMod 2 × ZMod 2))
    (m : Fin 3 → Fin 3 → ℤ) : ℤ :=
  let r := fin3OtherTwo p.1.1
  let c := fin3OtherTwo p.1.2
  12 + (-1 : ℤ) ^ p.2.1.val * m r.1 c.1 +
    (-1 : ℤ) ^ p.2.2.1.val * m r.1 c.2 +
    (-1 : ℤ) ^ p.2.2.2.val * m r.2 c.1 +
    (-1 : ℤ) ^ (p.2.1 + p.2.2.1 + p.2.2.2 + 1).val * m r.2 c.2

private lemma nnHalfspace_active_uVec_iff (k : Fin 4) (p : (Fin 3 × Fin 3) × ZMod 2) :
    (nnHalfspace (jointNonLocal p.1.1 p.1.2) p.2).lin (uVec k) =
      (nnHalfspace (jointNonLocal p.1.1 p.1.2) p.2).rhs ↔ p ∈ activeNnParams k := by
  have hdec : ∀ (k : Fin 4) (p : (Fin 3 × Fin 3) × ZMod 2),
      nnSlackInt6 p (uIntMat6 k) = 0 ↔ p ∈ activeNnParams k := by decide
  rw [← hdec k p, nnHalfspace_lin_apply, nnHalfspace_rhs, uVec_jointNonLocal_eq_div6]
  have hreal :
      ((-1 : ℝ) ^ p.2.val * ((uIntMat6 k p.1.1 p.1.2 : ℝ) / 6) = -1) ↔
        ((nnSlackInt6 p (uIntMat6 k) : ℝ) = 0) := by
    simp only [nnSlackInt6, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_ofNat]
    constructor <;> intro h <;> linarith
  exact hreal.trans Int.cast_eq_zero

private lemma chshHalfspace_active_uVec_iff (k : Fin 4)
    (p : (Fin 3 × Fin 3) × (ZMod 2 × ZMod 2 × ZMod 2)) :
    (chshHalfspace (chshParamEquiv.symm p)).lin (uVec k) =
      (chshHalfspace (chshParamEquiv.symm p)).rhs ↔ p ∈ activeChshParams k := by
  have hdec : ∀ (k' : Fin 4) (p' : (Fin 3 × Fin 3) × (ZMod 2 × ZMod 2 × ZMod 2)),
      chshSlackInt6 p' (uIntMat6 k') = 0 ↔ p' ∈ activeChshParams k' := by
    rintro k' ⟨⟨i, j⟩, c⟩
    fin_cases k' <;> fin_cases i <;> fin_cases j <;> decide +revert
  rw [← hdec k p, chshHalfspace_lin_symm_apply, chshHalfspace_rhs]
  simp only [uVec_jointNonLocal_eq_div6]
  have hreal :
      ((-1 : ℝ) ^ p.2.1.val * ((uIntMat6 k (fin3OtherTwo p.1.1).1 (fin3OtherTwo p.1.2).1 : ℝ) / 6) +
        (-1 : ℝ) ^ p.2.2.1.val *
          ((uIntMat6 k (fin3OtherTwo p.1.1).1 (fin3OtherTwo p.1.2).2 : ℝ) / 6) +
        (-1 : ℝ) ^ p.2.2.2.val *
          ((uIntMat6 k (fin3OtherTwo p.1.1).2 (fin3OtherTwo p.1.2).1 : ℝ) / 6) +
        (-1 : ℝ) ^ (p.2.1 + p.2.2.1 + p.2.2.2 + 1).val *
          ((uIntMat6 k (fin3OtherTwo p.1.1).2 (fin3OtherTwo p.1.2).2 : ℝ) / 6) = -2) ↔
        ((chshSlackInt6 p (uIntMat6 k) : ℝ) = 0) := by
    simp only [chshSlackInt6, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_neg,
      Int.cast_one, Int.cast_ofNat]
    constructor <;> intro h <;> linarith
  exact hreal.trans Int.cast_eq_zero

/-- Exact characterization of the tight NN box halfspaces at `uVec k` ($k = 0, 1, 2, 3$). -/
theorem activeHalfspaces_nnHalfspaces_uVec (k : Fin 4) :
    Convex.activeHalfspaces nnHalfspaces (uVec k) =
      by
        classical
        exact (activeNnParams k).image
          (fun p => nnHalfspace (jointNonLocal p.1.1 p.1.2) p.2) := by
  classical
  ext h
  simp only [Convex.mem_activeHalfspaces_iff, mem_nnHalfspaces_iff, Finset.mem_image]
  constructor
  · rintro ⟨⟨a, s, rfl⟩, hact⟩
    obtain ⟨⟨i, j⟩, rfl⟩ := nonLocalPauliEquiv.symm.surjective a
    exact ⟨((i, j), s), (nnHalfspace_active_uVec_iff k ((i, j), s)).mp hact, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨⟨jointNonLocal p.1.1 p.1.2, p.2, rfl⟩, (nnHalfspace_active_uVec_iff k p).mpr hp⟩

/-- Exact characterization of the tight CHSH halfspaces at `uVec k` ($k = 0, 1, 2, 3$). -/
theorem activeHalfspaces_chshHalfspaces_uVec (k : Fin 4) :
    Convex.activeHalfspaces chshHalfspaces (uVec k) =
      by
        classical
        exact (activeChshParams k).image (fun p => chshHalfspace (chshParamEquiv.symm p)) := by
  classical
  ext h
  simp only [Convex.mem_activeHalfspaces_iff, mem_chshHalfspaces_iff, Finset.mem_image]
  constructor
  · rintro ⟨⟨q, rfl⟩, hact⟩
    have hq : q = chshParamEquiv.symm (chshParamEquiv q) := (Equiv.symm_apply_apply _ _).symm
    rw [hq] at hact
    exact ⟨chshParamEquiv q, (chshHalfspace_active_uVec_iff k _).mp hact,
      congrArg chshHalfspace hq.symm⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨⟨chshParamEquiv.symm p, rfl⟩, (chshHalfspace_active_uVec_iff k p).mpr hp⟩

/-- Counts of tight NN box halfspaces at `uVec 0..3`: $1, 3, 1, 1$. -/
theorem card_activeHalfspaces_nnHalfspaces_uVec (k : Fin 4) :
    (Convex.activeHalfspaces nnHalfspaces (uVec k)).card = ![1, 3, 1, 1] k := by
  classical
  rw [activeHalfspaces_nnHalfspaces_uVec, Finset.card_image_of_injective]
  · fin_cases k <;> decide
  · rintro ⟨q1, s1⟩ ⟨q2, s2⟩ h
    have hinj := @nnHalfspace_injective (jointNonLocal q1.1 q1.2, s1)
      (jointNonLocal q2.1 q2.2, s2) h
    rcases Prod.mk.inj hinj with ⟨hj, rfl⟩
    have hq : q1 = q2 := nonLocalPauliEquiv.symm.injective hj
    exact Prod.ext hq rfl

/-- Counts of tight CHSH halfspaces at `uVec 0..3`: $6, 6, 3, 3$. -/
theorem card_activeHalfspaces_chshHalfspaces_uVec (k : Fin 4) :
    (Convex.activeHalfspaces chshHalfspaces (uVec k)).card = ![6, 6, 3, 3] k := by
  classical
  rw [activeHalfspaces_chshHalfspaces_uVec, Finset.card_image_of_injective]
  · fin_cases k <;> decide
  · intro p1 p2 h
    exact chshParamEquiv.symm.injective (chshHalfspace_injective h)

/-- Counts of all tight `barCLHalfspaces` at `uVec 0..3`: $7, 9, 4, 4$. -/
theorem card_activeHalfspaces_barCLHalfspaces_uVec (k : Fin 4) :
    (Convex.activeHalfspaces barCLHalfspaces (uVec k)).card = ![7, 9, 4, 4] k := by
  classical
  have hunion :
      Convex.activeHalfspaces barCLHalfspaces (uVec k) =
        Convex.activeHalfspaces chshHalfspaces (uVec k) ∪
          Convex.activeHalfspaces nnHalfspaces (uVec k) := by
    ext h
    simp only [Convex.mem_activeHalfspaces_iff, mem_barCLHalfspaces_iff, Finset.mem_union]
    tauto
  have hdisj :
      Disjoint (Convex.activeHalfspaces chshHalfspaces (uVec k))
        (Convex.activeHalfspaces nnHalfspaces (uVec k)) :=
    Disjoint.mono (Convex.activeHalfspaces_subset _ _) (Convex.activeHalfspaces_subset _ _)
      disjoint_chshHalfspaces_nnHalfspaces
  rw [hunion, Finset.card_union_of_disjoint hdisj, card_activeHalfspaces_chshHalfspaces_uVec,
    card_activeHalfspaces_nnHalfspaces_uVec]
  fin_cases k <;> rfl

/-! ### 3. Tight Deterministic Vertex Matrices $R_2^{(i)}$ and Decomposition Polytopes -/

/-- Subset $V_2^{(i)} \subseteq V_2$ of projected deterministic vertices tight at all facets of
$\overline{\mathrm{CL}}$ active at $u_i$. -/
noncomputable def tightDetVertices (i : Fin 4) : Finset NonLocalVec := by
  classical
  exact detProjVertexFinset.filter fun δ =>
    ∀ h ∈ Convex.activeHalfspaces barCLHalfspaces (uVec i), halfspaceSlack h δ = 0

/-- Membership in `tightDetVertices i`. -/
@[simp]
lemma mem_tightDetVertices_iff (i : Fin 4) (δ : NonLocalVec) :
    δ ∈ tightDetVertices i ↔
      δ ∈ detProjVertexFinset ∧
        ∀ h ∈ Convex.activeHalfspaces barCLHalfspaces (uVec i), halfspaceSlack h δ = 0 := by
  classical
  simp [tightDetVertices]

/-- Column counts $\kappa_i = 4, 4, 8, 6$ of the matrices $R_2^{(i)}$ ($i = 0, 1, 2, 3$). -/
abbrev r2ColCount : Fin 4 → ℕ
  | 0 => 4
  | 1 => 4
  | 2 => 8
  | 3 => 6

/-- Least-Hamming-weight $6$-bit outcome vectors representing the columns of $R_2^{(i)}$. -/
@[expose] def r2BitVec : (i : Fin 4) → Fin (r2ColCount i) → (Fin 6 → ZMod 2)
  | 0 => ![![0, 1, 1, 0, 0, 0], ![0, 0, 1, 0, 0, 1],
           ![0, 0, 0, 0, 1, 0], ![0, 0, 1, 0, 1, 1]]
  | 1 => ![![0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0],
           ![0, 0, 1, 0, 1, 1], ![0, 1, 1, 0, 0, 1]]
  | 2 => ![![0, 1, 1, 0, 0, 0], ![1, 0, 0, 0, 1, 0],
           ![0, 1, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 1],
           ![0, 1, 1, 1, 0, 0], ![0, 0, 0, 0, 1, 0],
           ![0, 0, 1, 0, 1, 1], ![0, 1, 1, 0, 0, 1]]
  | 3 => ![![0, 1, 0, 1, 0, 0], ![0, 0, 1, 0, 0, 1],
           ![0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0],
           ![0, 0, 1, 0, 1, 1], ![0, 1, 1, 0, 0, 1]]

/-- Evaluation of `r2BitVec 0`. -/
@[simp] lemma r2BitVec_zero :
    r2BitVec 0 = ![![0, 1, 1, 0, 0, 0], ![0, 0, 1, 0, 0, 1],
      ![0, 0, 0, 0, 1, 0], ![0, 0, 1, 0, 1, 1]] := by rfl

/-- Evaluation of `r2BitVec 1`. -/
@[simp] lemma r2BitVec_one :
    r2BitVec 1 = ![![0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0],
      ![0, 0, 1, 0, 1, 1], ![0, 1, 1, 0, 0, 1]] := by rfl

/-- Evaluation of `r2BitVec 2`. -/
@[simp] lemma r2BitVec_two :
    r2BitVec 2 = ![![0, 1, 1, 0, 0, 0], ![1, 0, 0, 0, 1, 0],
      ![0, 1, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 1],
      ![0, 1, 1, 1, 0, 0], ![0, 0, 0, 0, 1, 0],
      ![0, 0, 1, 0, 1, 1], ![0, 1, 1, 0, 0, 1]] := by rfl

/-- Evaluation of `r2BitVec 3`. -/
@[simp] lemma r2BitVec_three :
    r2BitVec 3 = ![![0, 1, 0, 1, 0, 0], ![0, 0, 1, 0, 0, 1],
      ![0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0],
      ![0, 0, 1, 0, 1, 1], ![0, 1, 1, 0, 0, 1]] := by rfl

/-- Ordered columns $R_2^{(i)}[:, k] \in \mathbb{R}^9$ of tight projected deterministic
vertices. -/
noncomputable def r2Cols (i : Fin 4) (k : Fin (r2ColCount i)) : NonLocalVec :=
  piProj (detVertexOfVec6 (r2BitVec i k))

/-- Unapplied definitional expansion of `r2Cols`. -/
lemma r2Cols_def (i : Fin 4) (k : Fin (r2ColCount i)) :
    r2Cols i k = piProj (detVertexOfVec6 (r2BitVec i k)) := by rfl

/-- Non-local parity bits (`0` even, `1` odd) of the columns of $R_2^{(i)}$. -/
@[expose] def r2Parity : (i : Fin 4) → Fin (r2ColCount i) → ZMod 2
  | 0 => ![0, 0, 1, 1]
  | 1 => ![1, 1, 1, 1]
  | 2 => ![0, 0, 0, 0, 1, 1, 1, 1]
  | 3 => ![0, 0, 1, 1, 1, 1]

/-- Non-local parity law for `bitAssignOfVec6`: whenever $a, b, a + b \in E^{\mathrm{nl}}$,
$\xi_z(a + b) = \xi_z(a) + \xi_z(b) + \sum_{m : \mathrm{Fin}\,6} z_m$. -/
lemma bitAssignOfVec6_nonLocal_add (z : Fin 6 → ZMod 2) {a b : PauliIdx}
    (ha : a ∈ nonLocalPauliFinset) (hb : b ∈ nonLocalPauliFinset)
    (hab : a + b ∈ nonLocalPauliFinset) :
    bitAssignOfVec6 z (a + b) = bitAssignOfVec6 z a + bitAssignOfVec6 z b + ∑ m : Fin 6, z m := by
  rcases (isNonLocalPauli_iff a).mp (mem_nonLocalPauliFinset_iff.mp ha) with ⟨ha1, ha2⟩
  rcases (isNonLocalPauli_iff b).mp (mem_nonLocalPauliFinset_iff.mp hb) with ⟨hb1, hb2⟩
  rcases (isNonLocalPauli_iff (a + b)).mp (mem_nonLocalPauliFinset_iff.mp hab) with ⟨hab1, hab2⟩
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  dsimp only at ha1 ha2 hb1 hb2
  have hc0 : Fin.castAdd 3 (0 : Fin 3) = 0 := rfl
  have hc1 : Fin.castAdd 3 (1 : Fin 3) = 1 := rfl
  have hc2 : Fin.castAdd 3 (2 : Fin 3) = 2 := rfl
  have hn0 : Fin.natAdd 3 (0 : Fin 3) = 3 := rfl
  have hn1 : Fin.natAdd 3 (1 : Fin 3) = 4 := rfl
  have hn2 : Fin.natAdd 3 (2 : Fin 3) = 5 := rfl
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
    | (simp only [bitAssignOfVec6_def, Fin.sum_univ_six, bitAssignOfBits_apply, Prod.fst_add,
         Prod.snd_add, singlePauliIdx_add_mk, zmod2_one_add_one, add_zero, zero_add,
         extSingleBits_X, extSingleBits_Y, extSingleBits_Z, hc0, hc1, hc2, hn0, hn1, hn2]
       ring_nf
       simp only [zmod2_two_eq_zero, mul_zero, add_zero])

/-- Each column `r2BitVec i k` has sum of outcome bits equal to `r2Parity i k`, so its
deterministic assignment is even on $E^{\mathrm{nl}}$ when `r2Parity i k = 0` and odd on
$E^{\mathrm{nl}}$ when `r2Parity i k = 1`. -/
theorem r2BitVec_parity_spec (i : Fin 4) (k : Fin (r2ColCount i)) :
    (∑ m : Fin 6, r2BitVec i k m = r2Parity i k) ∧
      (if r2Parity i k = 0 then
        IsEvenOn (nonLocalPauliFinset : Set PauliIdx) (bitAssignOfVec6 (r2BitVec i k))
      else
        IsOddOn (nonLocalPauliFinset : Set PauliIdx) (bitAssignOfVec6 (r2BitVec i k))) := by
  have hsum : ∑ m : Fin 6, r2BitVec i k m = r2Parity i k := by
    fin_cases i <;> fin_cases k <;> decide
  refine ⟨hsum, ?_⟩
  split_ifs with hp
  · rw [isEvenOn_iff]
    refine ⟨fun a ha ha0 => absurd ha0 (mem_nonLocalPauliFinset_iff.mp ha).ne_zero,
      fun a ha b hb hab _ => ?_⟩
    rw [bitAssignOfVec6_nonLocal_add (r2BitVec i k) ha hb hab, hsum, hp, add_zero]
  · rw [isOddOn_iff]
    have hp1 : r2Parity i k = 1 := by
      rcases zmod2_cases (r2Parity i k) with h0 | h1
      · exact absurd h0 hp
      · exact h1
    refine ⟨fun a ha ha0 => absurd ha0 (mem_nonLocalPauliFinset_iff.mp ha).ne_zero,
      fun a ha b hb hab _ => ?_⟩
    rw [bitAssignOfVec6_nonLocal_add (r2BitVec i k) ha hb hab, hsum, hp1]

private def isLeastWeightBits6 (z : Fin 6 → ZMod 2) : Bool :=
  let wt := (Finset.univ.filter (fun m : Fin 6 => z m ≠ 0)).card
  decide (wt < 3 ∨ (wt = 3 ∧ z 0 = 0))

private lemma isLeastWeightBits6_flipBitVec (z : Fin 6 → ZMod 2) :
    isLeastWeightBits6 (flipBitVec z) = !isLeastWeightBits6 z := by
  have h : ∀ w : Fin 6 → ZMod 2,
      isLeastWeightBits6 (fun m => w m + 1) = !isLeastWeightBits6 w := by decide
  have hfv : flipBitVec z = fun m => z m + 1 := by ext m; simp
  rw [hfv]
  exact h z

private def detIntMat6 (z : Fin 6 → ZMod 2) (r c : Fin 3) : ℤ :=
  6 * (-1 : ℤ) ^ (z (Fin.castAdd 3 r) + z (Fin.natAdd 3 c)).val

private lemma piProj_detVertexOfVec6_jointNonLocal (z : Fin 6 → ZMod 2) (r c : Fin 3) :
    piProj (detVertexOfVec6 z) (jointNonLocal r c) = (detIntMat6 z r c : ℝ) / 6 := by
  rw [piProj_apply, jointNonLocal_toNonZeroPauli, detVertexOfVec6_joint]
  simp only [detIntMat6, Int.cast_mul, Int.cast_ofNat, Int.cast_pow, Int.cast_neg, Int.cast_one]
  ring

private lemma detVertexOfVec6_tight_uVec_iff (i : Fin 4) (z : Fin 6 → ZMod 2) :
    (∀ h ∈ Convex.activeHalfspaces barCLHalfspaces (uVec i),
      halfspaceSlack h (piProj (detVertexOfVec6 z)) = 0) ↔
      ((∀ p ∈ activeNnParams i, nnSlackInt6 p (detIntMat6 z) = 0) ∧
        (∀ p ∈ activeChshParams i, chshSlackInt6 p (detIntMat6 z) = 0)) := by
  classical
  have hunion :
      Convex.activeHalfspaces barCLHalfspaces (uVec i) =
        Convex.activeHalfspaces nnHalfspaces (uVec i) ∪
          Convex.activeHalfspaces chshHalfspaces (uVec i) := by
    ext h
    simp only [Convex.mem_activeHalfspaces_iff, mem_barCLHalfspaces_iff, Finset.mem_union]
    tauto
  rw [hunion, activeHalfspaces_nnHalfspaces_uVec, activeHalfspaces_chshHalfspaces_uVec]
  simp only [Finset.mem_union, or_imp, forall_and, Finset.mem_image, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂]
  refine and_congr (forall₂_congr fun p _ => ?_) (forall₂_congr fun p _ => ?_)
  · rw [halfspaceSlack_apply, nnHalfspace_lin_apply, nnHalfspace_rhs,
      piProj_detVertexOfVec6_jointNonLocal]
    have hreal :
        ((-1 : ℝ) ^ p.2.val * ((detIntMat6 z p.1.1 p.1.2 : ℝ) / 6) - -1 = 0) ↔
          ((nnSlackInt6 p (detIntMat6 z) : ℝ) = 0) := by
      simp only [nnSlackInt6, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_neg,
        Int.cast_one, Int.cast_ofNat]
      constructor <;> intro h <;> linarith
    exact hreal.trans Int.cast_eq_zero
  · rw [halfspaceSlack_apply, chshHalfspace_lin_symm_apply, chshHalfspace_rhs]
    simp only [piProj_detVertexOfVec6_jointNonLocal]
    have hreal :
        ((-1 : ℝ) ^ p.2.1.val *
            ((detIntMat6 z (fin3OtherTwo p.1.1).1 (fin3OtherTwo p.1.2).1 : ℝ) / 6) +
          (-1 : ℝ) ^ p.2.2.1.val *
            ((detIntMat6 z (fin3OtherTwo p.1.1).1 (fin3OtherTwo p.1.2).2 : ℝ) / 6) +
          (-1 : ℝ) ^ p.2.2.2.val *
            ((detIntMat6 z (fin3OtherTwo p.1.1).2 (fin3OtherTwo p.1.2).1 : ℝ) / 6) +
          (-1 : ℝ) ^ (p.2.1 + p.2.2.1 + p.2.2.2 + 1).val *
            ((detIntMat6 z (fin3OtherTwo p.1.1).2 (fin3OtherTwo p.1.2).2 : ℝ) / 6) - -2 = 0) ↔
          ((chshSlackInt6 p (detIntMat6 z) : ℝ) = 0) := by
      simp only [chshSlackInt6, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_neg,
        Int.cast_one, Int.cast_ofNat]
      constructor <;> intro h <;> linarith
    exact hreal.trans Int.cast_eq_zero

/-- Distinct column indices of $R_2^{(i)}$ give distinct vectors in $\mathbb{R}^9$. -/
lemma r2Cols_injective (i : Fin 4) : Function.Injective (r2Cols i) := by
  have hlw : ∀ k' : Fin (r2ColCount i), isLeastWeightBits6 (r2BitVec i k') = true := by
    fin_cases i <;> decide
  have hinj_z : ∀ k1 k2 : Fin (r2ColCount i),
      (∀ m : Fin 6, r2BitVec i k1 m = r2BitVec i k2 m) → k1 = k2 := by
    fin_cases i <;> decide
  intro k1 k2 h
  rcases eq_or_flipBitVec_of_piProj_detVertexOfVec6_eq h with hz | hflip
  · exact hinj_z k1 k2 (congrFun hz)
  · exfalso
    have h1 := hlw k1
    rw [hflip, isLeastWeightBits6_flipBitVec, hlw k2] at h1
    exact Bool.false_ne_true h1

private def isTightVec6Bool (i : Fin 4) (z : Fin 6 → ZMod 2) : Bool :=
  decide (∀ p ∈ activeNnParams i, nnSlackInt6 p (detIntMat6 z) = 0) &&
    decide (∀ p ∈ activeChshParams i, chshSlackInt6 p (detIntMat6 z) = 0)

private def isR2ColBool (i : Fin 4) (z : Fin 6 → ZMod 2) : Bool :=
  (List.finRange (r2ColCount i)).any fun k => decide (∀ m : Fin 6, r2BitVec i k m = z m)

/-- The columns `r2Cols i` enumerate `tightDetVertices i` ($V_2^{(i)}$). -/
theorem image_r2Cols_eq_tightDetVertices (i : Fin 4) :
    (by classical exact Finset.univ.image (r2Cols i)) = tightDetVertices i := by
  have hdec : ∀ r0 r1 r2 s0 s1 s2 : ZMod 2,
      isLeastWeightBits6 ![r0, r1, r2, s0, s1, s2] = true →
        isTightVec6Bool i ![r0, r1, r2, s0, s1, s2] =
          isR2ColBool i ![r0, r1, r2, s0, s1, s2] := by
    fin_cases i <;> decide
  have hiff : ∀ (z : Fin 6 → ZMod 2),
      isLeastWeightBits6 z = true →
      (((∀ p ∈ activeNnParams i, nnSlackInt6 p (detIntMat6 z) = 0) ∧
        (∀ p ∈ activeChshParams i, chshSlackInt6 p (detIntMat6 z) = 0)) ↔
        ∃ k : Fin (r2ColCount i), ∀ m : Fin 6, r2BitVec i k m = z m) := by
    intro z hlw
    have hz : ![z 0, z 1, z 2, z 3, z 4, z 5] = z := by ext m; fin_cases m <;> rfl
    have hb : (isTightVec6Bool i z = true) ↔ (isR2ColBool i z = true) := by
      rw [← hz] at hlw ⊢
      rw [hdec (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) hlw]
    simpa [isTightVec6Bool, isR2ColBool, List.any_eq_true] using hb
  have hlw_col : ∀ k : Fin (r2ColCount i), isLeastWeightBits6 (r2BitVec i k) = true := by
    fin_cases i <;> decide
  classical
  ext δ
  simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_tightDetVertices_iff]
  constructor
  · rintro ⟨k, rfl⟩
    rw [r2Cols_def]
    refine ⟨piProj_detVertexOfVec6_mem_detProjVertexFinset _, ?_⟩
    rw [detVertexOfVec6_tight_uVec_iff]
    exact (hiff (r2BitVec i k) (hlw_col k)).mpr ⟨k, fun _ => rfl⟩
  · rintro ⟨hδ, htight⟩
    obtain ⟨r, s, rfl⟩ := (mem_detProjVertexFinset_iff δ).mp hδ
    let z0 : Fin 6 → ZMod 2 := Fin.append r s
    have hz0 : detVertexOfVec6 z0 = detVertexOfBits r s := by
      rw [detVertexOfVec6_def]
      congr 1 <;> (ext m; fin_cases m <;> rfl)
    rw [← hz0] at htight ⊢
    by_cases hlw : isLeastWeightBits6 z0 = true
    · obtain ⟨k, hk⟩ := (hiff z0 hlw).mp ((detVertexOfVec6_tight_uVec_iff i z0).mp htight)
      exact ⟨k, by rw [r2Cols_def, funext hk]⟩
    · have hlw_flip : isLeastWeightBits6 (flipBitVec z0) = true := by
        rw [isLeastWeightBits6_flipBitVec]
        simpa using hlw
      have hpi_flip : piProj (detVertexOfVec6 (flipBitVec z0)) = piProj (detVertexOfVec6 z0) := by
        rw [detVertexOfVec6_flipBitVec, detVertexOfVec6_def, piProj_detVertexOfBits_flip]
      rw [← hpi_flip] at htight
      obtain ⟨k, hk⟩ := (hiff (flipBitVec z0) hlw_flip).mp
        ((detVertexOfVec6_tight_uVec_iff i (flipBitVec z0)).mp htight)
      exact ⟨k, by rw [r2Cols_def, funext hk, hpi_flip]⟩

/-- Cardinalities of `tightDetVertices 0..3`: $\kappa_i = 4, 4, 8, 6$. -/
theorem card_tightDetVertices (i : Fin 4) :
    (tightDetVertices i).card = r2ColCount i := by
  classical
  rw [← image_r2Cols_eq_tightDetVertices, Finset.card_image_of_injective _ (r2Cols_injective i),
    Finset.card_univ, Fintype.card_fin]

/-- Explicit convex decomposition weights $q_i \in \mathbb{R}^{\kappa_i}$ for $u_0, u_1, u_2, u_3$:
$(1/4)^4$, $(1/4)^4$, $(0,0,0,0,1/4,1/4,1/4,1/4)$, and $(1/6)^6$. -/
noncomputable def r2Weights : (i : Fin 4) → Fin (r2ColCount i) → ℝ
  | 0 => ![1 / 4, 1 / 4, 1 / 4, 1 / 4]
  | 1 => ![1 / 4, 1 / 4, 1 / 4, 1 / 4]
  | 2 => ![0, 0, 0, 0, 1 / 4, 1 / 4, 1 / 4, 1 / 4]
  | 3 => ![1 / 6, 1 / 6, 1 / 6, 1 / 6, 1 / 6, 1 / 6]

/-- `r2Weights i` has non-negative entries, sums to $1$, and satisfies
$\sum_k q_{i, k} R_2^{(i)}[:, k] = u_i$. -/
theorem r2Weights_spec (i : Fin 4) :
    (∀ k, 0 ≤ r2Weights i k) ∧
      (∑ k, r2Weights i k = 1) ∧
      (∑ k, r2Weights i k • r2Cols i k = uVec i) := by
  refine ⟨fun k => by fin_cases i <;> fin_cases k <;> norm_num [r2Weights],
    by
      fin_cases i
      · simp [Fin.sum_univ_four, r2Weights]; norm_num
      · simp [Fin.sum_univ_four, r2Weights]; norm_num
      · simp [Fin.sum_univ_eight, r2Weights]; norm_num
      · simp [Fin.sum_univ_six, r2Weights]; norm_num, ?_⟩
  ext a
  obtain ⟨⟨r, c⟩, rfl⟩ := nonLocalPauliEquiv.symm.surjective a
  change (∑ k, r2Weights i k • r2Cols i k) (jointNonLocal r c) = uVec i (jointNonLocal r c)
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, r2Cols_def, piProj_apply, jointNonLocal_toNonZeroPauli,
    detVertexOfVec6_joint]
  fin_cases i
  · fin_cases r <;> fin_cases c <;>
      simp [Fin.sum_univ_four, r2Weights, r2BitVec] <;> norm_num
  · fin_cases r <;> fin_cases c <;>
      simp [Fin.sum_univ_four, r2Weights, r2BitVec] <;> norm_num
  · fin_cases r <;> fin_cases c <;>
      simp [Fin.sum_univ_eight, r2Weights, r2BitVec] <;> norm_num
  · fin_cases r <;> fin_cases c <;>
      simp [Fin.sum_univ_six, r2Weights, r2BitVec] <;> norm_num

/-- The repaired $4 \times 4$ linear system for $u_0$ on components $I \otimes I$, $X \otimes Y$,
$X \otimes Z$, and $Y \otimes X$ has the unique solution $(1/4, 1/4, 1/4, 1/4)$. -/
theorem u0LinearSystem_unique (q : Fin 4 → ℝ) :
    (q 0 + q 1 + q 2 + q 3 = 1 ∧
      q 0 + q 1 - q 2 - q 3 = 0 ∧
      q 0 - q 1 + q 2 - q 3 = 0 ∧
      -q 0 + q 1 + q 2 + q 3 = 1 / 2) ↔
      q = ![1 / 4, 1 / 4, 1 / 4, 1 / 4] := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have hq0 : q 0 = 1 / 4 := by linarith
    have hq1 : q 1 = 1 / 4 := by linarith
    have hq2 : q 2 = 1 / 4 := by linarith
    have hq3 : q 3 = 1 / 4 := by linarith
    ext k
    fin_cases k
    · exact hq0
    · exact hq1
    · exact hq2
    · exact hq3
  · rintro rfl
    simp; norm_num

/-- The literal printed fourth equation $q_1 + q_2 + q_3 + q_4 = 1/2$ in the $u_0$ decomposition
system is inconsistent with normalization $q_1 + q_2 + q_3 + q_4 = 1$. -/
theorem u0LinearSystemPrinted_inconsistent :
    ¬ ∃ q : Fin 4 → ℝ,
      q 0 + q 1 + q 2 + q 3 = 1 ∧
      q 0 + q 1 - q 2 - q 3 = 0 ∧
      q 0 - q 1 + q 2 - q 3 = 0 ∧
      q 0 + q 1 + q 2 + q 3 = 1 / 2 := by
  rintro ⟨q, h1, _, _, h4⟩
  linarith

/-- Feasible convex-decomposition polytope $\{q \in \mathbb{R}^{\kappa_i}_{\ge 0} \mid
\sum_k q_k = 1,\; R_2^{(i)} q = u_i\}$. -/
def r2FeasibleSet (i : Fin 4) : Set (Fin (r2ColCount i) → ℝ) :=
  {q | (∀ k, 0 ≤ q k) ∧ (∑ k, q k = 1) ∧ (∑ k, q k • r2Cols i k = uVec i)}

/-- Membership in `r2FeasibleSet i`. -/
@[simp]
lemma mem_r2FeasibleSet_iff (i : Fin 4) (q : Fin (r2ColCount i) → ℝ) :
    q ∈ r2FeasibleSet i ↔
      (∀ k, 0 ≤ q k) ∧ (∑ k, q k = 1) ∧ (∑ k, q k • r2Cols i k = uVec i) := Iff.rfl

private lemma r2Col_eval_eq (i : Fin 4) (q : Fin (r2ColCount i) → ℝ)
    (hq : ∑ k, q k • r2Cols i k = uVec i) (r c : Fin 3) :
    ∑ k, q k * (-1 : ℝ) ^ (r2BitVec i k (Fin.castAdd 3 r) + r2BitVec i k (Fin.natAdd 3 c)).val =
      uVec i (jointNonLocal r c) := by
  have hev := congrFun hq (jointNonLocal r c)
  simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, r2Cols_def] using hev

/-- Uniqueness of the affine (hence convex) decomposition $R_2^{(i)} q = u_i$, $\sum_k q_k = 1$
for $i = 0, 1, 3$: `r2Weights i` is the unique solution. -/
theorem r2Weights_unique_of_ne_two {i : Fin 4} (hi : i ≠ 2) (q : Fin (r2ColCount i) → ℝ)
    (hsum : ∑ k, q k = 1) (hq : ∑ k, q k • r2Cols i k = uVec i) :
    q = r2Weights i := by
  fin_cases i
  · have eXY := r2Col_eval_eq 0 q hq 0 1
    have eXZ := r2Col_eval_eq 0 q hq 0 2
    have eYX := r2Col_eval_eq 0 q hq 1 0
    simp only [Fin.sum_univ_four, r2BitVec, uVec_zero, mkNonLocalVec_jointNonLocal]
      at hsum eXY eXZ eYX
    norm_num at eXY eXZ eYX
    have hq0 : q 0 = 1 / 4 := by linarith
    have hq1 : q 1 = 1 / 4 := by linarith
    have hq2 : q 2 = 1 / 4 := by linarith
    have hq3 : q 3 = 1 / 4 := by linarith
    ext k; fin_cases k
    · exact hq0
    · exact hq1
    · exact hq2
    · exact hq3
  · have eXY := r2Col_eval_eq 1 q hq 0 1
    have eXZ := r2Col_eval_eq 1 q hq 0 2
    have eYZ := r2Col_eval_eq 1 q hq 1 2
    simp only [Fin.sum_univ_four, r2BitVec, uVec_one, mkNonLocalVec_jointNonLocal]
      at hsum eXY eXZ eYZ
    norm_num at eXY eXZ eYZ
    have hq0 : q 0 = 1 / 4 := by linarith
    have hq1 : q 1 = 1 / 4 := by linarith
    have hq2 : q 2 = 1 / 4 := by linarith
    have hq3 : q 3 = 1 / 4 := by linarith
    ext k; fin_cases k
    · exact hq0
    · exact hq1
    · exact hq2
    · exact hq3
  · exact absurd rfl hi
  · have eXX := r2Col_eval_eq 3 q hq 0 0
    have eXY := r2Col_eval_eq 3 q hq 0 1
    have eXZ := r2Col_eval_eq 3 q hq 0 2
    have eYX := r2Col_eval_eq 3 q hq 1 0
    have eYY := r2Col_eval_eq 3 q hq 1 1
    have eYZ := r2Col_eval_eq 3 q hq 1 2
    simp only [Fin.sum_univ_six, r2BitVec, uVec_three, mkNonLocalVec_jointNonLocal]
      at hsum eXX eXY eXZ eYX eYY eYZ
    norm_num at eXX eXY eXZ eYX eYY eYZ
    have hq0 : q 0 = 1 / 6 := by linarith
    have hq1 : q 1 = 1 / 6 := by linarith
    have hq2 : q 2 = 1 / 6 := by linarith
    have hq3 : q 3 = 1 / 6 := by linarith
    have hq4 : q 4 = 1 / 6 := by linarith
    have hq5 : q 5 = 1 / 6 := by linarith
    ext k; fin_cases k
    · exact hq0
    · exact hq1
    · exact hq2
    · exact hq3
    · exact hq4
    · exact hq5

/-- For $i = 0, 1, 3$, `r2FeasibleSet i` is the singleton `{r2Weights i}`. -/
theorem r2FeasibleSet_eq_singleton_of_ne_two {i : Fin 4} (hi : i ≠ 2) :
    r2FeasibleSet i = {r2Weights i} := by
  ext q
  simp only [mem_r2FeasibleSet_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, hsum, hq⟩ => r2Weights_unique_of_ne_two hi q hsum hq,
    fun h => h ▸ r2Weights_spec i⟩

/-- The three extreme decomposition vectors of `r2FeasibleSet 2` in $\mathbb{R}^8$, each of which
is a uniform $1/4$ mixture of four columns of $R_2^{(2)}$. -/
noncomputable def r2TwoExtremeVec : Fin 3 → (Fin 8 → ℝ)
  | 0 => ![1 / 4, 1 / 4, 0, 0, 0, 1 / 4, 1 / 4, 0]
  | 1 => ![0, 0, 1 / 4, 1 / 4, 0, 1 / 4, 0, 1 / 4]
  | 2 => ![0, 0, 0, 0, 1 / 4, 1 / 4, 1 / 4, 1 / 4]

/-- Each `r2TwoExtremeVec m` has support of size $4$ with uniform weight $1/4$ and lies in
`r2FeasibleSet 2`. -/
lemma r2TwoExtremeVec_mem_and_support (m : Fin 3) :
    r2TwoExtremeVec m ∈ r2FeasibleSet 2 ∧
      (by classical
        exact (Finset.univ.filter (fun k : Fin 8 => r2TwoExtremeVec m k ≠ 0)).card) = 4 ∧
      ∀ k : Fin 8, r2TwoExtremeVec m k = 0 ∨ r2TwoExtremeVec m k = 1 / 4 := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro k; fin_cases m <;> fin_cases k <;> norm_num [r2TwoExtremeVec]
  · change ∑ k : Fin 8, r2TwoExtremeVec m k = 1
    fin_cases m <;> simp [Fin.sum_univ_eight, r2TwoExtremeVec] <;> norm_num
  · ext a
    obtain ⟨⟨r, c⟩, rfl⟩ := nonLocalPauliEquiv.symm.surjective a
    change (∑ k : Fin 8, r2TwoExtremeVec m k • r2Cols 2 k) (jointNonLocal r c) =
      uVec 2 (jointNonLocal r c)
    rw [Finset.sum_apply]
    have hterm : ∀ k : Fin 8,
        (r2TwoExtremeVec m k • r2Cols 2 k) (jointNonLocal r c) =
          r2TwoExtremeVec m k *
            (-1 : ℝ) ^ (r2BitVec 2 k (Fin.castAdd 3 r) + r2BitVec 2 k (Fin.natAdd 3 c)).val := by
      intro k
      rw [Pi.smul_apply, smul_eq_mul, r2Cols_def, piProj_apply, jointNonLocal_toNonZeroPauli,
        detVertexOfVec6_joint]
    simp only [hterm]
    fin_cases m <;> fin_cases r <;> fin_cases c <;>
      simp [Fin.sum_univ_eight, r2TwoExtremeVec, r2BitVec] <;> norm_num
  · classical
    fin_cases m <;> simp [Finset.card_filter, Fin.sum_univ_eight, r2TwoExtremeVec]
  · intro k
    fin_cases m <;> fin_cases k <;> simp [r2TwoExtremeVec]

/-- Every solution $q \in \mathrm{r2FeasibleSet}\, 2$ decomposes uniquely as
$q = (4 q_0) e_0 + (4 q_2) e_1 + (4 q_4) e_2$. -/
lemma r2FeasibleSet_two_barycentric {q : Fin 8 → ℝ} (hq : q ∈ r2FeasibleSet 2) :
    4 * q 0 + 4 * q 2 + 4 * q 4 = 1 ∧
      q = (4 * q 0) • r2TwoExtremeVec 0 + (4 * q 2) • r2TwoExtremeVec 1 +
        (4 * q 4) • r2TwoExtremeVec 2 := by
  obtain ⟨_, hsum, hcol⟩ := hq
  change ∑ k : Fin 8, q k = 1 at hsum
  have eXX := r2Col_eval_eq 2 q hcol 0 0
  have eXY := r2Col_eval_eq 2 q hcol 0 1
  have eXZ := r2Col_eval_eq 2 q hcol 0 2
  have eYX := r2Col_eval_eq 2 q hcol 1 0
  have eYZ := r2Col_eval_eq 2 q hcol 1 2
  have eZX := r2Col_eval_eq 2 q hcol 2 0
  simp only [Fin.sum_univ_eight, r2BitVec, uVec_two, mkNonLocalVec_jointNonLocal]
    at hsum eXX eXY eXZ eYX eYZ eZX
  norm_num at eXX eXY eXZ eYX eYZ eZX
  have h01 : q 1 = q 0 := by linarith
  have h23 : q 3 = q 2 := by linarith
  have h5 : q 5 = 1 / 4 := by linarith
  have h6 : q 6 = q 0 + q 4 := by linarith
  have h7 : q 7 = q 2 + q 4 := by linarith
  have hbw : 4 * q 0 + 4 * q 2 + 4 * q 4 = 1 := by linarith
  refine ⟨hbw, ?_⟩
  let rhs : Fin 8 → ℝ :=
    (4 * q 0) • r2TwoExtremeVec 0 + (4 * q 2) • r2TwoExtremeVec 1 +
      (4 * q 4) • r2TwoExtremeVec 2
  have hr0 : q 0 = rhs 0 := by simp [rhs, r2TwoExtremeVec]; ring
  have hr1 : q 1 = rhs 1 := by simp [rhs, r2TwoExtremeVec, h01]; ring
  have hr2 : q 2 = rhs 2 := by simp [rhs, r2TwoExtremeVec]; ring
  have hr3 : q 3 = rhs 3 := by simp [rhs, r2TwoExtremeVec, h23]; ring
  have hr4 : q 4 = rhs 4 := by simp [rhs, r2TwoExtremeVec]; ring
  have hr5 : q 5 = rhs 5 := by simp [rhs, r2TwoExtremeVec, h5]; linarith
  have hr6 : q 6 = rhs 6 := by simp [rhs, r2TwoExtremeVec, h6]; ring
  have hr7 : q 7 = rhs 7 := by simp [rhs, r2TwoExtremeVec, h7]; ring
  ext k
  fin_cases k
  · exact hr0
  · exact hr1
  · exact hr2
  · exact hr3
  · exact hr4
  · exact hr5
  · exact hr6
  · exact hr7

/-- For $i = 2$, the feasible decomposition polytope `r2FeasibleSet 2` equals the convex hull of
the three uniform $4$-column mixtures `r2TwoExtremeVec 0..2`. -/
theorem r2FeasibleSet_two_eq_convexHull :
    r2FeasibleSet 2 = convexHull ℝ (Set.range r2TwoExtremeVec) := by
  have hconv : Convex ℝ (r2FeasibleSet 2) := by
    intro q1 h1 q2 h2 a b ha hb hab
    refine ⟨fun k => add_nonneg (mul_nonneg ha (h1.1 k)) (mul_nonneg hb (h2.1 k)), ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, h1.2.1, h2.2.1, ← add_mul, hab, one_mul]
    · calc ∑ k, (a • q1 + b • q2) k • r2Cols 2 k
          = ∑ k, (a • (q1 k • r2Cols 2 k) + b • (q2 k • r2Cols 2 k)) :=
            Finset.sum_congr rfl fun k _ => by simp [add_smul, mul_smul]
        _ = a • (∑ k, q1 k • r2Cols 2 k) + b • (∑ k, q2 k • r2Cols 2 k) := by
            rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum]
        _ = uVec 2 := by rw [h1.2.2, h2.2.2, ← add_smul, hab, one_smul]
  refine Set.Subset.antisymm (fun q hq => ?_) ?_
  · obtain ⟨hw, hq_eq⟩ := r2FeasibleSet_two_barycentric hq
    have hsum3 :
        q = ∑ m : Fin 3, (![4 * q 0, 4 * q 2, 4 * q 4] m) • r2TwoExtremeVec m := by
      rw [Fin.sum_univ_three]
      simpa [add_assoc] using hq_eq
    rw [hsum3]
    refine (convex_convexHull ℝ (Set.range r2TwoExtremeVec)).sum_mem ?_ ?_ fun m _ =>
      subset_convexHull ℝ _ ⟨m, rfl⟩
    · intro m _; fin_cases m <;> simp <;> linarith [hq.1 0, hq.1 2, hq.1 4]
    · rw [Fin.sum_univ_three]
      simpa [add_assoc] using hw
  · refine convexHull_min ?_ hconv
    rintro _ ⟨m, rfl⟩
    exact (r2TwoExtremeVec_mem_and_support m).1

/-- The extreme points of `r2FeasibleSet 2` are precisely the $3$ distinct uniform $4$-column
mixtures `r2TwoExtremeVec 0, 1, 2`. -/
theorem extremePoints_r2FeasibleSet_two :
    (r2FeasibleSet 2).extremePoints ℝ = Set.range r2TwoExtremeVec ∧
      Function.Injective r2TwoExtremeVec := by
  have hinj : Function.Injective r2TwoExtremeVec := by
    intro m1 m2 h
    have h0 := congrFun h 0
    have h2 := congrFun h 2
    fin_cases m1 <;> fin_cases m2 <;> simp [r2TwoExtremeVec] at h0 h2 <;> rfl
  refine ⟨Set.Subset.antisymm ?_ ?_, hinj⟩
  · rw [r2FeasibleSet_two_eq_convexHull]
    exact extremePoints_convexHull_subset
  · rintro _ ⟨m, rfl⟩
    rw [mem_extremePoints_iff_left]
    refine ⟨(r2TwoExtremeVec_mem_and_support m).1, fun x hx y hy hseg => ?_⟩
    rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩
    have hx0 := hx.1 0; have hx2 := hx.1 2; have hx4 := hx.1 4
    have hy0 := hy.1 0; have hy2 := hy.1 2; have hy4 := hy.1 4
    obtain ⟨hwx, hx_eq⟩ := r2FeasibleSet_two_barycentric hx
    obtain ⟨hwy, hy_eq⟩ := r2FeasibleSet_two_barycentric hy
    have hc0 := congrFun hcomb 0
    have hc2 := congrFun hcomb 2
    have hc4 := congrFun hcomb 4
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hc0 hc2 hc4
    fin_cases m
    · simp only [r2TwoExtremeVec, Matrix.cons_val_zero, Matrix.cons_val] at hc0 hc2 hc4
      have hx20 : x 2 = 0 := by nlinarith
      have hx40 : x 4 = 0 := by nlinarith
      have hx0q : x 0 = 1 / 4 := by linarith
      rw [hx_eq, hx0q, hx20, hx40]; norm_num
    · simp only [r2TwoExtremeVec, Matrix.cons_val_zero, Matrix.cons_val] at hc0 hc2 hc4
      have hx00 : x 0 = 0 := by nlinarith
      have hx40 : x 4 = 0 := by nlinarith
      have hx2q : x 2 = 1 / 4 := by linarith
      rw [hx_eq, hx00, hx2q, hx40]; norm_num
    · simp only [r2TwoExtremeVec, Matrix.cons_val_zero, Matrix.cons_val] at hc0 hc2 hc4
      have hx00 : x 0 = 0 := by nlinarith
      have hx20 : x 2 = 0 := by nlinarith
      have hx4q : x 4 = 1 / 4 := by linarith
      rw [hx_eq, hx00, hx20, hx4q]; norm_num

/-! ### 4. Lifted Deterministic Tableaux for $T_3, T_5, T_6, T_7$ -/

/-- Number of active support columns ($4, 4, 4, 6$) in the lifted tableaux for $u_0..u_3$. -/
abbrev table5ColCount : Fin 4 → ℕ
  | 0 => 4
  | 1 => 4
  | 2 => 4
  | 3 => 6

/-- Least-Hamming-weight $6$-bit vectors for the support columns of `r2Weights` ($q_{i, k} > 0$). -/
@[expose] def table5CanonBitVec : (i : Fin 4) → Fin (table5ColCount i) → (Fin 6 → ZMod 2)
  | 0 => r2BitVec 0
  | 1 => r2BitVec 1
  | 2 => ![r2BitVec 2 4, r2BitVec 2 5, r2BitVec 2 6, r2BitVec 2 7]
  | 3 => r2BitVec 3

/-- Binary lift selectors $\alpha \in \{0, 1\}^{\kappa_i^+}$ producing Table 5(a)–(d):
`(0, 0, 1, 0)`, `(0, 0, 1, 0)`, `(1, 0, 0, 0)`, and `(1, 0, 1, 0, 0, 0)`. -/
def table5Alpha : (i : Fin 4) → Fin (table5ColCount i) → ℝ
  | 0 => ![0, 0, 1, 0]
  | 1 => ![0, 0, 1, 0]
  | 2 => ![1, 0, 0, 0]
  | 3 => ![1, 0, 1, 0, 0, 0]

/-- Lifted $6$-bit outcome vectors $\xi_i^{(j)}$ for the classical lifts of $u_0, u_1, u_2, u_3$. -/
@[expose] def table5LiftBitVec : (i : Fin 4) → Fin (table5ColCount i) → (Fin 6 → ZMod 2)
  | 0 => ![flipBitVec (r2BitVec 0 0), flipBitVec (r2BitVec 0 1),
           r2BitVec 0 2, flipBitVec (r2BitVec 0 3)]
  | 1 => ![flipBitVec (r2BitVec 1 0), flipBitVec (r2BitVec 1 1),
           r2BitVec 1 2, flipBitVec (r2BitVec 1 3)]
  | 2 => ![r2BitVec 2 4, flipBitVec (r2BitVec 2 5),
           flipBitVec (r2BitVec 2 6), flipBitVec (r2BitVec 2 7)]
  | 3 => ![r2BitVec 3 0, flipBitVec (r2BitVec 3 1), r2BitVec 3 2,
           flipBitVec (r2BitVec 3 3), flipBitVec (r2BitVec 3 4), flipBitVec (r2BitVec 3 5)]

/-- Evaluation of `table5LiftBitVec 0`. -/
@[simp] lemma table5LiftBitVec_zero :
    table5LiftBitVec 0 = ![flipBitVec (r2BitVec 0 0), flipBitVec (r2BitVec 0 1),
      r2BitVec 0 2, flipBitVec (r2BitVec 0 3)] := by rfl

/-- Evaluation of `table5LiftBitVec 1`. -/
@[simp] lemma table5LiftBitVec_one :
    table5LiftBitVec 1 = ![flipBitVec (r2BitVec 1 0), flipBitVec (r2BitVec 1 1),
      r2BitVec 1 2, flipBitVec (r2BitVec 1 3)] := by rfl

/-- Evaluation of `table5LiftBitVec 2`. -/
@[simp] lemma table5LiftBitVec_two :
    table5LiftBitVec 2 = ![r2BitVec 2 4, flipBitVec (r2BitVec 2 5),
      flipBitVec (r2BitVec 2 6), flipBitVec (r2BitVec 2 7)] := by rfl

/-- Evaluation of `table5LiftBitVec 3`. -/
@[simp] lemma table5LiftBitVec_three :
    table5LiftBitVec 3 = ![r2BitVec 3 0, flipBitVec (r2BitVec 3 1), r2BitVec 3 2,
      flipBitVec (r2BitVec 3 3), flipBitVec (r2BitVec 3 4), flipBitVec (r2BitVec 3 5)] := by rfl

/-- Lifted deterministic vertices $d^{\xi_i^{(j)}} \in \mathbb{R}^{15}$ of Table 5(a)–(d). -/
noncomputable def table5LiftCols (i : Fin 4) (k : Fin (table5ColCount i)) : ExpectationVec :=
  detVertexOfVec6 (table5LiftBitVec i k)

/-- Unapplied definitional expansion of `table5LiftCols`. -/
lemma table5LiftCols_def (i : Fin 4) (k : Fin (table5ColCount i)) :
    table5LiftCols i k = detVertexOfVec6 (table5LiftBitVec i k) := by rfl

/-- Agreement between `table5LiftCols i k` and the $\alpha$-lift formula on
`table5CanonBitVec i k`. -/
lemma table5LiftCols_eq_alpha_comb (i : Fin 4) (k : Fin (table5ColCount i)) :
    table5LiftCols i k =
      table5Alpha i k • detVertexOfVec6 (table5CanonBitVec i k) +
        (1 - table5Alpha i k) • detVertexOfVec6 (flipBitVec (table5CanonBitVec i k)) := by
  fin_cases i <;> fin_cases k <;>
    simp [table5LiftCols_def, table5LiftBitVec, table5Alpha, table5CanonBitVec, r2BitVec]

/-- Mapping from `i : Fin 4` (`u_0..u_3`) to the corresponding representative index in `Fin 8`
(`2, 4, 5, 6`, i.e., $T_3, T_5, T_6, T_7$). -/
@[expose] def liftTargetIdx : Fin 4 → Fin 8
  | 0 => 2
  | 1 => 4
  | 2 => 5
  | 3 => 6

/-- Uniform averages of the Table 5 lifted deterministic columns equal `lambda2RepT 2, 4, 5, 6`
($T_3, T_5, T_6, T_7$). -/
theorem uniformMix_table5LiftCols (i : Fin 4) :
    ((table5ColCount i : ℝ)⁻¹) • (∑ k, table5LiftCols i k) =
      lambda2RepT (liftTargetIdx i) := by
  have nonZero_cases : ∀ p : NonZeroPauli,
      (∃ a : Fin 3, p = aliceLocalPauli a) ∨
        (∃ b : Fin 3, p = bobLocalPauli b) ∨
        (∃ a b : Fin 3, p = jointNonLocalPauli a b) := by decide
  ext p
  rw [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  simp only [table5LiftCols_def]
  rcases nonZero_cases p with ⟨a, rfl⟩ | ⟨b, rfl⟩ | ⟨a, b, rfl⟩
  · fin_cases i
    · fin_cases a <;>
        simp [Fin.sum_univ_four, table5LiftBitVec, r2BitVec, liftTargetIdx] <;> norm_num
    · fin_cases a <;>
        simp [Fin.sum_univ_four, table5LiftBitVec, r2BitVec, liftTargetIdx] <;> norm_num
    · fin_cases a <;>
        simp [Fin.sum_univ_four, table5LiftBitVec, r2BitVec, liftTargetIdx] <;> norm_num
    · fin_cases a <;>
        simp [Fin.sum_univ_six, table5LiftBitVec, r2BitVec, liftTargetIdx] <;> norm_num
  · fin_cases i
    · fin_cases b <;>
        simp [Fin.sum_univ_four, table5LiftBitVec, r2BitVec, liftTargetIdx] <;> norm_num
    · fin_cases b <;>
        simp [Fin.sum_univ_four, table5LiftBitVec, r2BitVec, liftTargetIdx] <;> norm_num
    · fin_cases b <;>
        simp [Fin.sum_univ_four, table5LiftBitVec, r2BitVec, liftTargetIdx] <;> norm_num
    · fin_cases b <;>
        simp [Fin.sum_univ_six, table5LiftBitVec, r2BitVec, liftTargetIdx] <;> norm_num
  · fin_cases i
    · fin_cases a <;> fin_cases b <;>
        simp [Fin.sum_univ_four, table5LiftBitVec, r2BitVec, liftTargetIdx] <;> norm_num
    · fin_cases a <;> fin_cases b <;>
        simp [Fin.sum_univ_four, table5LiftBitVec, r2BitVec, liftTargetIdx] <;> norm_num
    · fin_cases a <;> fin_cases b <;>
        simp [Fin.sum_univ_four, table5LiftBitVec, r2BitVec, liftTargetIdx] <;> norm_num
    · fin_cases a <;> fin_cases b <;>
        simp [Fin.sum_univ_six, table5LiftBitVec, r2BitVec, liftTargetIdx] <;> norm_num

/-- Each classical lift representative `lambda2RepT (liftTargetIdx i)` ($T_3, T_5, T_6, T_7$)
belongs to `classicalPolytopeSet` and projects under $\pi$ to `uVec i`. -/
theorem lambda2RepT_liftTargetIdx_mem_classicalPolytopeSet_and_piProj (i : Fin 4) :
    lambda2RepT (liftTargetIdx i) ∈ classicalPolytopeSet ∧
      piProj (lambda2RepT (liftTargetIdx i)) = uVec i := by
  have hconv : Convex ℝ classicalPolytopeSet := by
    rw [classicalPolytopeSet_def]; exact convex_convexHull ℝ _
  have hCL : lambda2RepT (liftTargetIdx i) ∈ classicalPolytopeSet := by
    rw [← uniformMix_table5LiftCols i, Finset.smul_sum]
    refine hconv.sum_mem (fun _ _ => by fin_cases i <;> norm_num)
      (by fin_cases i <;> simp) fun k _ => ?_
    rw [table5LiftCols_def, classicalPolytopeSet_def]
    exact subset_convexHull ℝ (detVertexFinset : Set ExpectationVec)
      (Finset.mem_coe.mpr (detVertexOfVec6_mem_detVertexFinset _))
  refine ⟨hCL, ?_⟩
  ext a
  obtain ⟨⟨r, c⟩, rfl⟩ := nonLocalPauliEquiv.symm.surjective a
  have heq : nonLocalPauliEquiv.symm (r, c) = jointNonLocal r c := rfl
  rw [heq]
  fin_cases i <;> fin_cases r <;> fin_cases c <;> simp [liftTargetIdx]

/-- The printed binary tuple $\alpha = (0, 0, 1, 1)$ for $u_0$ and its induced classical lift. -/
def u0AlphaPrinted : Fin 4 → ℝ := ![0, 0, 1, 1]

/-- Unapplied definitional expansion of `u0AlphaPrinted`. -/
lemma u0AlphaPrinted_def : u0AlphaPrinted = ![0, 0, 1, 1] := by rfl

/-- Classical lift of $u_0$ obtained from `u0AlphaPrinted = (0, 0, 1, 1)` on `r2BitVec 0`. -/
noncomputable def u0PrintedLift : ExpectationVec :=
  (1 / 4 : ℝ) • ∑ k : Fin 4,
    (u0AlphaPrinted k • detVertexOfVec6 (r2BitVec 0 k) +
      (1 - u0AlphaPrinted k) • detVertexOfVec6 (flipBitVec (r2BitVec 0 k)))

/-- Unapplied definitional expansion of `u0PrintedLift`. -/
lemma u0PrintedLift_def :
    u0PrintedLift =
      (1 / 4 : ℝ) • ∑ k : Fin 4,
        (u0AlphaPrinted k • detVertexOfVec6 (r2BitVec 0 k) +
          (1 - u0AlphaPrinted k) • detVertexOfVec6 (flipBitVec (r2BitVec 0 k))) := by rfl

/-- `u0PrintedLift` lies in `classicalPolytopeSet`, projects under $\pi$ to `uVec 0`, and differs
from `lambda2RepT 2` ($T_3$) on $X \otimes I$ ($0$ versus $-1/2$). -/
theorem u0PrintedLift_piProj_and_ne :
    u0PrintedLift ∈ classicalPolytopeSet ∧
      piProj u0PrintedLift = uVec 0 ∧
      u0PrintedLift ≠ lambda2RepT 2 := by
  have hconv : Convex ℝ classicalPolytopeSet := by
    rw [classicalPolytopeSet_def]; exact convex_convexHull ℝ _
  have hCL : u0PrintedLift ∈ classicalPolytopeSet := by
    have heq : u0PrintedLift = ∑ k : Fin 4, (1 / 4 : ℝ) •
        (u0AlphaPrinted k • detVertexOfVec6 (r2BitVec 0 k) +
          (1 - u0AlphaPrinted k) • detVertexOfVec6 (flipBitVec (r2BitVec 0 k))) := by
      rw [u0PrintedLift, Finset.smul_sum]
    rw [heq]
    refine hconv.sum_mem (fun _ _ => by norm_num) (by norm_num) fun k _ => ?_
    rw [detVertexOfVec6_flipBitVec, detVertexOfVec6_def]
    refine ((mem_classicalPolytopeSet_and_piProj_eq_iff _ _ _).mpr
      ⟨u0AlphaPrinted k, ?_, rfl⟩).1
    fin_cases k <;> simp [u0AlphaPrinted]
  have hpi : piProj u0PrintedLift = uVec 0 := by
    rw [u0PrintedLift, map_smul, map_sum, ← (r2Weights_spec 0).2.2]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_add, map_smul, map_smul, detVertexOfVec6_flipBitVec, detVertexOfVec6_def,
      piProj_detVertexOfBits_flip, ← add_smul, show u0AlphaPrinted k + (1 - u0AlphaPrinted k) = 1
        by ring, one_smul]
    fin_cases k <;> rfl
  refine ⟨hCL, hpi, fun heq => ?_⟩
  have hXI := congrFun heq (aliceLocalPauli 0)
  rw [u0PrintedLift, Pi.smul_apply, Finset.sum_apply, smul_eq_mul] at hXI
  simp [Fin.sum_univ_four, u0AlphaPrinted, r2BitVec] at hXI
  norm_num at hXI

end Papers.arxiv_2312_10734
