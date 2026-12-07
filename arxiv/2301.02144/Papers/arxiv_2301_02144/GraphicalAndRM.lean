module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nishant Kumar, Sudhan Majhi, and
Ashish K. Upadhyay, "A Direct and New Construction of Near-Optimal Multiple ZCZ Sequence Sets",
arXiv:2301.02144 (v2), https://arxiv.org/abs/2301.02144v2. Original paper copyright (c) 2023 the
author(s), licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2301_02144.Correlation
public import Papers.arxiv_2301_02144.GeneralizedBoolean
public import Papers.arxiv_2301_02144.Partition
public import Papers.arxiv_2301_02144.Errata
public import Papers.arxiv_2301_02144.ProposedConstruction
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Reed–Muller Coset Structure, Two-Layer Graphical Model, and Example 1

This module formalizes Section III (Remarks 3 and 4) and Section IV (`Graphical Approach`:
Figure 1, Example 1, and Figure 2) of Nishant Kumar, Sudhan Majhi, and Ashish K. Upadhyay,
*"A Direct and New Construction of Near-Optimal Multiple ZCZ Sequence Sets"*
(`arXiv:2301.02144v2`).

## Main declarations

* `ebfZModSeq_proposedZCZGBF_sub_proposedZCZGBF_mem_generalizedReedMullerCode_one`:
  Remark 3 — for fixed $(f, h)$, the difference between any two constructed GBFs
  `proposedZCZGBF P f h t₁ t₂` and `proposedZCZGBF P f h t₁' t₂'` lies in
  $RM_q(1; m + (k + 2))$, so all constructed codewords belong to a single coset of the first-order
  generalized Reed–Muller code.
* `Papers.arxiv_2301_02144.ebfZModSeq_proposedZCZGBF_sub_mem_generalizedReedMullerCode_two`,
  `ebfZModSeq_proposedZCZGBF_mem_generalizedReedMullerCode_two`: Remark 4 — membership in the
  second-order generalized Reed–Muller code $RM_q(2; m + (k + 2))$.
* `Papers.arxiv_2301_02144.twoLayerGraphRel`, `twoLayerGraph`,
  `twoLayerGraph_adj_castAdd_castAdd`, `twoLayerGraph_adj_natAdd_natAdd`,
  `twoLayerGraph_adj_castAdd_natAdd`, `upperLayerVertices`, `nonIsolatedUpperLayerVertices`,
  `two_pow_card_upperLayer_eq_zcz`, `two_pow_card_nonIsolatedUpperLayer_sub_one_eq_zccz`: the
  two-layer graphical model of Section IV (Figure 1).
* `Papers.arxiv_2301_02144.gbfGraph_proposedZCZGBF_eq_twoLayerGraph`: exact graph equality
  proving that for every even $q \ge 2$, the intrinsic quadratic graph
  `gbfGraph (proposedZCZGBF P f h t₁ t₂)` of Equation (12) coincides with
  `twoLayerGraph P (gbfGraph f) (gbfGraph h)`.
* `Papers.arxiv_2301_02144.example1BaseGBF`, `proposedZCZGBF_example1_eq`, `example1ZCZSet0`,
  `example1ZCZSet1`, `isZCZSequenceSet_example1ZCZSet0`, `isZCZSequenceSet_example1ZCZSet1`,
  `isBinaryOptimalZCZParams_example1`, `isMultipleZCZSequenceSet_example1`,
  `isZCZSequenceSet_example1Union`, `isBinaryNearOptimalZCZParams_example1Union`: complete
  formalization of Example 1 ($m = 4, q = 2, s = 1, k = 2$, Figure 2, Equation (13)).

## Source correspondence

* Section III, Remarks 3 and 4 (`lines 393–399`):
  `ebfZModSeq_proposedZCZGBF_sub_proposedZCZGBF_mem_generalizedReedMullerCode_one`,
  `ebfZModSeq_proposedZCZGBF_sub_mem_generalizedReedMullerCode_two`,
  `ebfZModSeq_proposedZCZGBF_mem_generalizedReedMullerCode_two`.
* Section IV, Figure 1 `\label{f1}` (`lines 402–426`): `twoLayerGraphRel`, `twoLayerGraph`,
  `twoLayerGraph_adj_castAdd_castAdd`, `twoLayerGraph_adj_natAdd_natAdd`,
  `twoLayerGraph_adj_castAdd_natAdd`, `gbfGraph_proposedZCZGBF_eq_twoLayerGraph`,
  `upperLayerVertices`, `nonIsolatedUpperLayerVertices`, `two_pow_card_upperLayer_eq_zcz`,
  `two_pow_card_nonIsolatedUpperLayer_sub_one_eq_zccz`.
* Section IV, Example 1 `\label{ex1}`, Figure 2 `\label{f2}`, Equation (13)
  (`lines 428–453`): `example1BaseGBF`, `example1ZCZSet0`, `example1ZCZSet1`,
  `proposedZCZGBF_example1_eq`, `isZCZSequenceSet_example1ZCZSet0`,
  `isZCZSequenceSet_example1ZCZSet1`, `isBinaryOptimalZCZParams_example1`,
  `isMultipleZCZSequenceSet_example1`, `isZCZSequenceSet_example1Union`,
  `isBinaryNearOptimalZCZParams_example1Union`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_02144

open scoped BigOperators
open PaperLib
open InformationTheory.GolayComplementary (pAryDigits ebfZModSeq)

/-! ### Remarks 3 & 4: Generalized Reed–Muller Coset Membership -/

private lemma zmod_two_mul_val (a b : ZMod 2) :
    (a * b).val = a.val * b.val := by
  fin_cases a <;> fin_cases b <;> rfl

private lemma halfScale_eq_mul_val (q : ℕ) (b : ZMod 2) :
    halfScale q b = ((q / 2 : ℕ) : ZMod q) * (b.val : ZMod q) := by
  rw [halfScale_def, Nat.cast_mul]

private lemma halfScale_sum {ι : Type*} {q : ℕ} (hq : Even q) (s : Finset ι) (g : ι → ZMod 2) :
    halfScale q (∑ i ∈ s, g i) = ∑ i ∈ s, halfScale q (g i) := by
  refine Finset.cons_induction (by simp) ?_ s
  intro a s _ ih
  rw [Finset.sum_cons, Finset.sum_cons, halfScale_add hq, ih]

private lemma ebfZModSeq_add {m q : ℕ} (f g : GBF m q) :
    ebfZModSeq 2 q m (2 ^ m) (f + g) =
      ebfZModSeq 2 q m (2 ^ m) f + ebfZModSeq 2 q m (2 ^ m) g := by
  ext j; simp [InformationTheory.GolayComplementary.ebfZModSeq_apply]

private lemma ebfZModSeq_smul {m q : ℕ} (c : ZMod q) (f : GBF m q) :
    ebfZModSeq 2 q m (2 ^ m) (c • f) = c • ebfZModSeq 2 q m (2 ^ m) f := by
  ext j; simp [InformationTheory.GolayComplementary.ebfZModSeq_apply]

private lemma ebfZModSeq_sum {ι : Type*} {m q : ℕ} (s : Finset ι) (g : ι → GBF m q) :
    ebfZModSeq 2 q m (2 ^ m) (fun x ↦ ∑ i ∈ s, g i x) =
      ∑ i ∈ s, ebfZModSeq 2 q m (2 ^ m) (g i) := by
  ext j
  simp [InformationTheory.GolayComplementary.ebfZModSeq_apply]

private lemma ebfZModSeq_const_mul_val_mem_rm1 (q n : ℕ) (c : ZMod q) (i : Fin n) :
    ebfZModSeq 2 q n (2 ^ n) (fun x : Fin n → ZMod 2 ↦ c * ((x i).val : ZMod q)) ∈
      generalizedReedMullerCode q 1 n := by
  have hfun : (fun x : Fin n → ZMod 2 ↦ c * ((x i).val : ZMod q)) = c • monomialGBF n q {i} := by
    ext x
    rw [Pi.smul_apply, monomialGBF_singleton, smul_eq_mul]
  rw [hfun, ebfZModSeq_smul]
  exact Submodule.smul_mem _ c
    (ebfZModSeq_monomialGBF_singleton_mem_generalizedReedMullerCode_one q n i)

private lemma ebfZModSeq_halfScale_const_mul_mem_rm1 (q n : ℕ) (c : ZMod 2) (i : Fin n) :
    ebfZModSeq 2 q n (2 ^ n) (fun x : Fin n → ZMod 2 ↦ halfScale q (c * x i)) ∈
      generalizedReedMullerCode q 1 n := by
  have hfun :
      (fun x : Fin n → ZMod 2 ↦ halfScale q (c * x i)) =
        (fun x : Fin n → ZMod 2 ↦
          (((q / 2 : ℕ) : ZMod q) * (c.val : ZMod q)) * ((x i).val : ZMod q)) := by
    ext x
    rw [halfScale_eq_mul_val, zmod_two_mul_val, Nat.cast_mul]
    ring
  rw [hfun]
  exact ebfZModSeq_const_mul_val_mem_rm1 q n _ i

private lemma ebfZModSeq_halfScale_mul_const_mem_rm1 (q n : ℕ) (i : Fin n) (c : ZMod 2) :
    ebfZModSeq 2 q n (2 ^ n) (fun x : Fin n → ZMod 2 ↦ halfScale q (x i * c)) ∈
      generalizedReedMullerCode q 1 n := by
  have hfun : (fun x : Fin n → ZMod 2 ↦ halfScale q (x i * c)) =
      (fun x : Fin n → ZMod 2 ↦ halfScale q (c * x i)) := by
    ext x; rw [mul_comm]
  rw [hfun]
  exact ebfZModSeq_halfScale_const_mul_mem_rm1 q n c i

private lemma ebfZModSeq_const_mem_rm2 (q n : ℕ) (c : ZMod q) :
    ebfZModSeq 2 q n (2 ^ n) (fun _ : Fin n → ZMod 2 ↦ c) ∈
      generalizedReedMullerCode q 2 n := by
  have hfun : (fun _ : Fin n → ZMod 2 ↦ c) = c • monomialGBF n q ∅ := by
    ext x
    rw [Pi.smul_apply, monomialGBF_empty, smul_eq_mul, mul_one]
  rw [hfun, ebfZModSeq_smul]
  exact Submodule.smul_mem _ c
    (generalizedReedMullerCode_mono (by decide : 1 ≤ 2)
      (ebfZModSeq_monomialGBF_empty_mem_generalizedReedMullerCode_one q n))

private lemma ebfZModSeq_const_mul_val_mem_rm2 (q n : ℕ) (c : ZMod q) (i : Fin n) :
    ebfZModSeq 2 q n (2 ^ n) (fun x : Fin n → ZMod 2 ↦ c * ((x i).val : ZMod q)) ∈
      generalizedReedMullerCode q 2 n :=
  generalizedReedMullerCode_mono (by decide : 1 ≤ 2) (ebfZModSeq_const_mul_val_mem_rm1 q n c i)

private lemma ebfZModSeq_const_mul_mul_val_mem_rm2 (q n : ℕ) (c : ZMod q) (i j : Fin n) :
    ebfZModSeq 2 q n (2 ^ n)
        (fun x : Fin n → ZMod 2 ↦ c * (((x i).val : ZMod q) * ((x j).val : ZMod q))) ∈
      generalizedReedMullerCode q 2 n := by
  by_cases hij : i = j
  · subst hij
    have hsq : ∀ b : ZMod 2, ((b.val : ZMod q) * (b.val : ZMod q)) = (b.val : ZMod q) := by
      intro b
      fin_cases b
      · change ((0 : ℕ) : ZMod q) * ((0 : ℕ) : ZMod q) = ((0 : ℕ) : ZMod q); simp
      · change ((1 : ℕ) : ZMod q) * ((1 : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q); simp
    have hfun :
        (fun x : Fin n → ZMod 2 ↦ c * (((x i).val : ZMod q) * ((x i).val : ZMod q))) =
          (fun x : Fin n → ZMod 2 ↦ c * ((x i).val : ZMod q)) := by
      ext x; rw [hsq]
    rw [hfun]
    exact ebfZModSeq_const_mul_val_mem_rm2 q n c i
  · have hfun :
        (fun x : Fin n → ZMod 2 ↦ c * (((x i).val : ZMod q) * ((x j).val : ZMod q))) =
          c • monomialGBF n q {i, j} := by
      ext x
      rw [Pi.smul_apply, monomialGBF_pair n q hij, smul_eq_mul]
    rw [hfun, ebfZModSeq_smul]
    exact Submodule.smul_mem _ c
      (ebfZModSeq_monomialGBF_pair_mem_generalizedReedMullerCode_two q n i j)

private lemma ebfZModSeq_halfScale_mul_mem_rm2 (q n : ℕ) (i j : Fin n) :
    ebfZModSeq 2 q n (2 ^ n) (fun x : Fin n → ZMod 2 ↦ halfScale q (x i * x j)) ∈
      generalizedReedMullerCode q 2 n := by
  have hfun :
      (fun x : Fin n → ZMod 2 ↦ halfScale q (x i * x j)) =
        (fun x : Fin n → ZMod 2 ↦
          ((q / 2 : ℕ) : ZMod q) * (((x i).val : ZMod q) * ((x j).val : ZMod q))) := by
    ext x
    rw [halfScale_eq_mul_val, zmod_two_mul_val, Nat.cast_mul]
  rw [hfun]
  exact ebfZModSeq_const_mul_mul_val_mem_rm2 q n _ i j

private lemma ebfZModSeq_halfScale_const_mul_mul_mem_rm2 (q n : ℕ) (c : ZMod 2) (i j : Fin n) :
    ebfZModSeq 2 q n (2 ^ n) (fun x : Fin n → ZMod 2 ↦ halfScale q (c * x i * x j)) ∈
      generalizedReedMullerCode q 2 n := by
  have hfun :
      (fun x : Fin n → ZMod 2 ↦ halfScale q (c * x i * x j)) =
        (fun x : Fin n → ZMod 2 ↦
          (((q / 2 : ℕ) : ZMod q) * (c.val : ZMod q)) *
            (((x i).val : ZMod q) * ((x j).val : ZMod q))) := by
    ext x
    rw [halfScale_eq_mul_val, zmod_two_mul_val, zmod_two_mul_val, Nat.cast_mul, Nat.cast_mul]
    ring
  rw [hfun]
  exact ebfZModSeq_const_mul_mul_val_mem_rm2 q n _ i j

private lemma halfScale_sub_zmod2 {q : ℕ} (hq : Even q) (a b : ZMod 2) :
    halfScale q (a - b) = halfScale q a - halfScale q b := by
  have hsub : a - b = a + b := by fin_cases a <;> fin_cases b <;> rfl
  rw [hsub, sub_eq_add_neg, halfScale_add hq, halfScale_neg hq]

/-- Remark 3 (`main.tex:393–396`): for fixed $(P, f, h)$ and even $q$, the difference between the
evaluation vectors of any two constructed GBFs `proposedZCZGBF P f h t₁ t₂` and
`proposedZCZGBF P f h t₁' t₂'` lies in the first-order generalized Reed–Muller code
$RM_q(1; m + (k + 2))$. Hence all constructed codewords across all clusters $t_1$ and indices
$t_2$ belong to a single coset of $RM_q(1; m + (k + 2))$. -/
theorem ebfZModSeq_proposedZCZGBF_sub_proposedZCZGBF_mem_generalizedReedMullerCode_one
    {m k s q : ℕ} (P : PathVariablePartition m k s) (f : GBF m q) (h : GBF (k + 2) 2)
    (hq : Even q) (t₁ t₁' : Fin (2 ^ s)) (t₂ t₂' : Fin (2 ^ (k + 1))) :
    ebfZModSeq 2 q (m + (k + 2)) (2 ^ (m + (k + 2))) (proposedZCZGBF P f h t₁ t₂) -
        ebfZModSeq 2 q (m + (k + 2)) (2 ^ (m + (k + 2))) (proposedZCZGBF P f h t₁' t₂') ∈
      generalizedReedMullerCode q 1 (m + (k + 2)) := by
  have hdiff :
      ebfZModSeq 2 q (m + (k + 2)) (2 ^ (m + (k + 2))) (proposedZCZGBF P f h t₁ t₂) -
        ebfZModSeq 2 q (m + (k + 2)) (2 ^ (m + (k + 2))) (proposedZCZGBF P f h t₁' t₂') =
      ebfZModSeq 2 q (m + (k + 2)) (2 ^ (m + (k + 2)))
        (fun x ↦ proposedZCZGBF P f h t₁ t₂ x - proposedZCZGBF P f h t₁' t₂' x) := by
    ext j; simp [InformationTheory.GolayComplementary.ebfZModSeq_apply]
  rw [hdiff]
  have hfun :
      (fun x : Fin (m + (k + 2)) → ZMod 2 ↦
        proposedZCZGBF P f h t₁ t₂ x - proposedZCZGBF P f h t₁' t₂' x) =
      (fun x ↦
        ∑ α : Fin s,
          halfScale q
            (x (Fin.natAdd m ⟨k - s + α.val, by have := P.hs; omega⟩) *
              (pAryDigits 2 s t₁.val α - pAryDigits 2 s t₁'.val α))) +
      (fun x ↦
        ∑ β : Fin k,
          halfScale q
            ((pAryDigits 2 (k + 1) t₂.val ⟨β.val, by omega⟩ -
              pAryDigits 2 (k + 1) t₂'.val ⟨β.val, by omega⟩) *
              x (Fin.castAdd (k + 2) (P.jVar β)))) +
      (fun x ↦
        halfScale q
          ((pAryDigits 2 (k + 1) t₂.val ⟨k, by omega⟩ -
            pAryDigits 2 (k + 1) t₂'.val ⟨k, by omega⟩) *
            x (Fin.castAdd (k + 2) P.γ₂))) := by
    ext x
    simp only [proposedZCZGBF_apply, lowerVars_apply, upperVars_apply, Pi.add_apply]
    have hring : ∀ a b c : ZMod q, (a + b) - (a + c) = b - c := fun _ _ _ ↦ by ring
    rw [hring, ← halfScale_sub_zmod2 hq, ← halfScale_sum hq, ← halfScale_sum hq,
      ← halfScale_add hq, ← halfScale_add hq]
    congr 1
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]
    ring
  rw [hfun, ebfZModSeq_add, ebfZModSeq_add]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · rw [ebfZModSeq_sum]
    refine Submodule.sum_mem _ fun α _ ↦ ?_
    exact ebfZModSeq_halfScale_mul_const_mem_rm1 q (m + (k + 2))
      (Fin.natAdd m ⟨k - s + α.val, by have := P.hs; omega⟩) _
  · rw [ebfZModSeq_sum]
    refine Submodule.sum_mem _ fun β _ ↦ ?_
    exact ebfZModSeq_halfScale_const_mul_mem_rm1 q (m + (k + 2)) _
      (Fin.castAdd (k + 2) (P.jVar β))
  · exact ebfZModSeq_halfScale_const_mul_mem_rm1 q (m + (k + 2)) _ (Fin.castAdd (k + 2) P.γ₂)

private lemma ebfZModSeq_halfScale_lgpBooleanFunction_upperVars_mem
    {m k q : ℕ} (hq : Even q) (c : Fin (k + 1) → ZMod 2) (d : Fin k → Fin k → ZMod 2)
    (e : Fin (k + 2) → ZMod 2) (e' : ZMod 2) :
    ebfZModSeq 2 q (m + (k + 2)) (2 ^ (m + (k + 2)))
        (fun x : Fin (m + (k + 2)) → ZMod 2 ↦
          halfScale q (lgpBooleanFunction c d e e' (upperVars x))) ∈
      generalizedReedMullerCode q 2 (m + (k + 2)) := by
  have hfun :
      (fun x : Fin (m + (k + 2)) → ZMod 2 ↦
        halfScale q (lgpBooleanFunction c d e e' (upperVars x))) =
      (fun x ↦
        ∑ β : Fin (k + 1),
          halfScale q
            (c β * x (Fin.natAdd m ⟨β.val + 1, by omega⟩) *
              x (Fin.natAdd m ⟨0, by omega⟩))) +
      (fun x ↦
        ∑ μ : Fin k, ∑ ν : Fin k,
          halfScale q
            (if μ.val < ν.val then
              d μ ν * x (Fin.natAdd m ⟨μ.val + 1, by omega⟩) *
                x (Fin.natAdd m ⟨ν.val + 1, by omega⟩)
            else 0)) +
      (fun x ↦ ∑ α : Fin (k + 2), halfScale q (e α * x (Fin.natAdd m α))) +
      (fun _ ↦ halfScale q e') := by
    ext x
    simp only [lgpBooleanFunction_apply, upperVars_apply, Pi.add_apply, halfScale_add hq,
      halfScale_sum hq]
  rw [hfun, ebfZModSeq_add, ebfZModSeq_add, ebfZModSeq_add]
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
  · rw [ebfZModSeq_sum]
    refine Submodule.sum_mem _ fun β _ ↦ ?_
    exact ebfZModSeq_halfScale_const_mul_mul_mem_rm2 q (m + (k + 2))
      (c β) (Fin.natAdd m ⟨β.val + 1, by omega⟩) (Fin.natAdd m ⟨0, by omega⟩)
  · rw [ebfZModSeq_sum]
    refine Submodule.sum_mem _ fun μ _ ↦ ?_
    rw [ebfZModSeq_sum]
    refine Submodule.sum_mem _ fun ν _ ↦ ?_
    by_cases hlt : μ.val < ν.val
    · simp only [hlt, ↓reduceIte]
      exact ebfZModSeq_halfScale_const_mul_mul_mem_rm2 q (m + (k + 2))
        (d μ ν) (Fin.natAdd m ⟨μ.val + 1, by omega⟩) (Fin.natAdd m ⟨ν.val + 1, by omega⟩)
    · simp only [hlt, ↓reduceIte, halfScale_zero]
      exact Submodule.zero_mem _
  · rw [ebfZModSeq_sum]
    refine Submodule.sum_mem _ fun α _ ↦ ?_
    exact generalizedReedMullerCode_mono (by decide : 1 ≤ 2)
      (ebfZModSeq_halfScale_const_mul_mem_rm1 q (m + (k + 2)) (e α) (Fin.natAdd m α))
  · exact ebfZModSeq_const_mem_rm2 q (m + (k + 2)) (halfScale q e')

/-- For even $q$ and any Liu–Guan–Parampalli Boolean function $h$, the difference between the
proposed GBF `proposedZCZGBF P f h t₁ t₂` and $f(x_0, \dots, x_{m-1})$ belongs to the second-order
generalized Reed–Muller code $RM_q(2; m + (k + 2))$. -/
theorem ebfZModSeq_proposedZCZGBF_sub_mem_generalizedReedMullerCode_two
    {m k s q : ℕ} (P : PathVariablePartition m k s) (f : GBF m q) {h : GBF (k + 2) 2}
    (hh : IsLGPBooleanFunction h) (hq : Even q)
    (t₁ : Fin (2 ^ s)) (t₂ : Fin (2 ^ (k + 1))) :
    ebfZModSeq 2 q (m + (k + 2)) (2 ^ (m + (k + 2)))
        (fun x ↦ proposedZCZGBF P f h t₁ t₂ x - f (lowerVars x)) ∈
      generalizedReedMullerCode q 2 (m + (k + 2)) := by
  rw [isLGPBooleanFunction_iff] at hh
  rcases hh with ⟨c, d, e, e', _, rfl⟩
  have hfun :
      (fun x : Fin (m + (k + 2)) → ZMod 2 ↦
        proposedZCZGBF P f (lgpBooleanFunction c d e e') t₁ t₂ x - f (lowerVars x)) =
      (fun x ↦ halfScale q (lgpBooleanFunction c d e e' (upperVars x))) +
      (fun x ↦
        ∑ β : Fin k,
          halfScale q
            (x (Fin.natAdd m ⟨β.val, by omega⟩) * x (Fin.castAdd (k + 2) (P.jVar β)))) +
      (fun x ↦
        ∑ α : Fin s,
          halfScale q
            (x (Fin.natAdd m ⟨k - s + α.val, by have := P.hs; omega⟩) * pAryDigits 2 s t₁.val α)) +
      (fun x ↦
        ∑ β : Fin k,
          halfScale q
            (pAryDigits 2 (k + 1) t₂.val ⟨β.val, by omega⟩ *
              x (Fin.castAdd (k + 2) (P.jVar β)))) +
      (fun x ↦
        halfScale q (x (Fin.natAdd m ⟨k, by omega⟩) * x (Fin.castAdd (k + 2) P.γ₁))) +
      (fun x ↦
        halfScale q (pAryDigits 2 (k + 1) t₂.val ⟨k, by omega⟩ *
          x (Fin.castAdd (k + 2) P.γ₂))) := by
    ext x
    simp only [proposedZCZGBF_apply, add_sub_cancel_left, lowerVars_apply, upperVars_apply,
      Pi.add_apply, halfScale_add hq, halfScale_sum hq]
  rw [hfun, ebfZModSeq_add, ebfZModSeq_add, ebfZModSeq_add, ebfZModSeq_add, ebfZModSeq_add]
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_) ?_) ?_
  · exact ebfZModSeq_halfScale_lgpBooleanFunction_upperVars_mem hq c d e e'
  · rw [ebfZModSeq_sum]
    refine Submodule.sum_mem _ fun β _ ↦ ?_
    exact ebfZModSeq_halfScale_mul_mem_rm2 q (m + (k + 2))
      (Fin.natAdd m ⟨β.val, by omega⟩) (Fin.castAdd (k + 2) (P.jVar β))
  · rw [ebfZModSeq_sum]
    refine Submodule.sum_mem _ fun α _ ↦ ?_
    exact generalizedReedMullerCode_mono (by decide : 1 ≤ 2)
      (ebfZModSeq_halfScale_mul_const_mem_rm1 q (m + (k + 2))
        (Fin.natAdd m ⟨k - s + α.val, by have := P.hs; omega⟩) (pAryDigits 2 s t₁.val α))
  · rw [ebfZModSeq_sum]
    refine Submodule.sum_mem _ fun β _ ↦ ?_
    exact generalizedReedMullerCode_mono (by decide : 1 ≤ 2)
      (ebfZModSeq_halfScale_const_mul_mem_rm1 q (m + (k + 2))
        (pAryDigits 2 (k + 1) t₂.val ⟨β.val, by omega⟩) (Fin.castAdd (k + 2) (P.jVar β)))
  · exact ebfZModSeq_halfScale_mul_mem_rm2 q (m + (k + 2))
      (Fin.natAdd m ⟨k, by omega⟩) (Fin.castAdd (k + 2) P.γ₁)
  · exact generalizedReedMullerCode_mono (by decide : 1 ≤ 2)
      (ebfZModSeq_halfScale_const_mul_mem_rm1 q (m + (k + 2))
        (pAryDigits 2 (k + 1) t₂.val ⟨k, by omega⟩) (Fin.castAdd (k + 2) P.γ₂))

private def pullbackLowerVarsLinearMap (m n q : ℕ) :
    (Fin (2 ^ m) → ZMod q) →ₗ[ZMod q] (Fin (2 ^ (m + n)) → ZMod q) where
  toFun v j := v ⟨j.val % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma pullbackLowerVarsLinearMap_ebfZModSeq {m n q : ℕ} (g : GBF m q) :
    pullbackLowerVarsLinearMap m n q (ebfZModSeq 2 q m (2 ^ m) g) =
      ebfZModSeq 2 q (m + n) (2 ^ (m + n)) (fun x : Fin (m + n) → ZMod 2 ↦ g (lowerVars x)) := by
  ext j
  simp [pullbackLowerVarsLinearMap, InformationTheory.GolayComplementary.ebfZModSeq_apply,
    lowerVars_pAryDigits]

private lemma ebfZModSeq_comp_lowerVars_mem_generalizedReedMullerCode
    {m n q r : ℕ} {f : GBF m q}
    (hf : ebfZModSeq 2 q m (2 ^ m) f ∈ generalizedReedMullerCode q r m) :
    ebfZModSeq 2 q (m + n) (2 ^ (m + n)) (fun x : Fin (m + n) → ZMod 2 ↦ f (lowerVars x)) ∈
      generalizedReedMullerCode q r (m + n) := by
  rw [← pullbackLowerVarsLinearMap_ebfZModSeq]
  rw [generalizedReedMullerCode_def] at hf
  refine Submodule.span_induction
    (p := fun v _ ↦
      pullbackLowerVarsLinearMap m n q v ∈ generalizedReedMullerCode q r (m + n))
    ?_ (by simp)
    (fun x y _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
    (fun a x _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ a hx) hf
  rintro v ⟨S, hS, rfl⟩
  rw [pullbackLowerVarsLinearMap_ebfZModSeq]
  have hmon :
      (fun x : Fin (m + n) → ZMod 2 ↦ monomialGBF m q S (lowerVars x)) =
        monomialGBF (m + n) q (S.map (Fin.castAddEmb n)) := by
    ext x
    simp [monomialGBF_apply, lowerVars_apply]
  rw [hmon]
  refine ebfZModSeq_monomialGBF_mem_generalizedReedMullerCode ?_
  simpa using hS

/-- Remark 4 (`main.tex:397–399`): if $f \in RM_q(2; m)$, then for even $q$ and any
Liu–Guan–Parampalli Boolean function $h$, the proposed GBF `proposedZCZGBF P f h t₁ t₂` belongs to
the second-order generalized Reed–Muller code $RM_q(2; m + (k + 2))$. -/
theorem ebfZModSeq_proposedZCZGBF_mem_generalizedReedMullerCode_two
    {m k s q : ℕ} (P : PathVariablePartition m k s) {f : GBF m q}
    (hf : ebfZModSeq 2 q m (2 ^ m) f ∈ generalizedReedMullerCode q 2 m) {h : GBF (k + 2) 2}
    (hh : IsLGPBooleanFunction h) (hq : Even q)
    (t₁ : Fin (2 ^ s)) (t₂ : Fin (2 ^ (k + 1))) :
    ebfZModSeq 2 q (m + (k + 2)) (2 ^ (m + (k + 2))) (proposedZCZGBF P f h t₁ t₂) ∈
      generalizedReedMullerCode q 2 (m + (k + 2)) := by
  have h1 := ebfZModSeq_comp_lowerVars_mem_generalizedReedMullerCode (n := k + 2) hf
  have h2 := ebfZModSeq_proposedZCZGBF_sub_mem_generalizedReedMullerCode_two P f hh hq t₁ t₂
  have hsum := Submodule.add_mem _ h1 h2
  rw [← ebfZModSeq_add] at hsum
  have hfun :
      ((fun x : Fin (m + (k + 2)) → ZMod 2 ↦ f (lowerVars x)) +
        (fun x ↦ proposedZCZGBF P f h t₁ t₂ x - f (lowerVars x))) =
      proposedZCZGBF P f h t₁ t₂ := by
    ext x
    simp [Pi.add_apply]
  rwa [hfun] at hsum

/-! ### Section IV: Two-Layer Graphical Representation and Intrinsic Graph Equality -/

/-- The directed generator relation for the two-layer graph of the proposed construction, combining
edges within the upper layer $G_f$, edges within the lower layer $G_h$, and the $k + 1$ inter-layer
edges $\{x_{j_\beta} x_{m+\beta} : 0 \le \beta < k\} \cup \{x_{\gamma_1} x_{m+k}\}$. -/
def twoLayerGraphRel {m k s : ℕ} (P : PathVariablePartition m k s)
    (Gf : SimpleGraph (Fin m)) (Gh : SimpleGraph (Fin (k + 2)))
    (u v : Fin (m + (k + 2))) : Prop :=
  (∃ u₁ u₂ : Fin m,
    u = Fin.castAdd (k + 2) u₁ ∧ v = Fin.castAdd (k + 2) u₂ ∧ Gf.Adj u₁ u₂) ∨
  (∃ v₁ v₂ : Fin (k + 2),
    u = Fin.natAdd m v₁ ∧ v = Fin.natAdd m v₂ ∧ Gh.Adj v₁ v₂) ∨
  (∃ β : Fin k,
    u = Fin.castAdd (k + 2) (P.jVar β) ∧ v = Fin.natAdd m ⟨β.val, by omega⟩) ∨
  (u = Fin.castAdd (k + 2) P.γ₁ ∧ v = Fin.natAdd m ⟨k, by omega⟩)

theorem twoLayerGraphRel_def {m k s : ℕ} (P : PathVariablePartition m k s)
    (Gf : SimpleGraph (Fin m)) (Gh : SimpleGraph (Fin (k + 2)))
    (u v : Fin (m + (k + 2))) :
    twoLayerGraphRel P Gf Gh u v =
      ((∃ u₁ u₂ : Fin m,
        u = Fin.castAdd (k + 2) u₁ ∧ v = Fin.castAdd (k + 2) u₂ ∧ Gf.Adj u₁ u₂) ∨
      (∃ v₁ v₂ : Fin (k + 2),
        u = Fin.natAdd m v₁ ∧ v = Fin.natAdd m v₂ ∧ Gh.Adj v₁ v₂) ∨
      (∃ β : Fin k,
        u = Fin.castAdd (k + 2) (P.jVar β) ∧ v = Fin.natAdd m ⟨β.val, by omega⟩) ∨
      (u = Fin.castAdd (k + 2) P.γ₁ ∧ v = Fin.natAdd m ⟨k, by omega⟩)) := by
  rfl

/-- The two-layer undirected graph on $m + (k + 2)$ vertices representing the quadratic structure of
the proposed construction (Figure 1). -/
def twoLayerGraph {m k s : ℕ} (P : PathVariablePartition m k s)
    (Gf : SimpleGraph (Fin m)) (Gh : SimpleGraph (Fin (k + 2))) :
    SimpleGraph (Fin (m + (k + 2))) :=
  SimpleGraph.fromRel (twoLayerGraphRel P Gf Gh)

theorem twoLayerGraph_def {m k s : ℕ} (P : PathVariablePartition m k s)
    (Gf : SimpleGraph (Fin m)) (Gh : SimpleGraph (Fin (k + 2))) :
    twoLayerGraph P Gf Gh = SimpleGraph.fromRel (twoLayerGraphRel P Gf Gh) := by
  rfl

private lemma castAdd_ne_natAdd {m n : ℕ} (u : Fin m) (v : Fin n) :
    Fin.castAdd n u ≠ Fin.natAdd m v := by
  intro h
  have hval : u.val = m + v.val := congrArg Fin.val h
  have hu := u.isLt
  omega

/-- Two upper-layer vertices `Fin.castAdd (k + 2) u₁` and `Fin.castAdd (k + 2) u₂` are adjacent in
`twoLayerGraph P Gf Gh` if and only if $u_1$ and $u_2$ are adjacent in $G_f$. -/
@[simp, grind =]
theorem twoLayerGraph_adj_castAdd_castAdd {m k s : ℕ} (P : PathVariablePartition m k s)
    (Gf : SimpleGraph (Fin m)) (Gh : SimpleGraph (Fin (k + 2))) (u₁ u₂ : Fin m) :
    (twoLayerGraph P Gf Gh).Adj (Fin.castAdd (k + 2) u₁) (Fin.castAdd (k + 2) u₂) ↔
      Gf.Adj u₁ u₂ := by
  rw [twoLayerGraph_def, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, hrel | hrel⟩
    · rcases hrel with ⟨a, b, ha, hb, hab⟩ | ⟨a, b, ha, _, _⟩ | ⟨β, _, hb⟩ | ⟨_, hb⟩
      · rwa [Fin.castAdd_injective m (k + 2) ha, Fin.castAdd_injective m (k + 2) hb]
      · exact absurd ha (castAdd_ne_natAdd u₁ a)
      · exact absurd hb (castAdd_ne_natAdd u₂ ⟨β.val, by omega⟩)
      · exact absurd hb (castAdd_ne_natAdd u₂ ⟨k, by omega⟩)
    · rcases hrel with ⟨a, b, ha, hb, hab⟩ | ⟨a, b, ha, _, _⟩ | ⟨β, _, hb⟩ | ⟨_, hb⟩
      · rw [Fin.castAdd_injective m (k + 2) ha, Fin.castAdd_injective m (k + 2) hb]
        exact hab.symm
      · exact absurd ha (castAdd_ne_natAdd u₂ a)
      · exact absurd hb (castAdd_ne_natAdd u₁ ⟨β.val, by omega⟩)
      · exact absurd hb (castAdd_ne_natAdd u₁ ⟨k, by omega⟩)
  · intro hadj
    refine ⟨fun h ↦ hadj.ne (Fin.castAdd_injective m (k + 2) h),
      Or.inl (Or.inl ⟨u₁, u₂, rfl, rfl, hadj⟩)⟩

/-- Two lower-layer vertices `Fin.natAdd m v₁` and `Fin.natAdd m v₂` are adjacent in
`twoLayerGraph P Gf Gh` if and only if $v_1$ and $v_2$ are adjacent in $G_h$. -/
@[simp, grind =]
theorem twoLayerGraph_adj_natAdd_natAdd {m k s : ℕ} (P : PathVariablePartition m k s)
    (Gf : SimpleGraph (Fin m)) (Gh : SimpleGraph (Fin (k + 2))) (v₁ v₂ : Fin (k + 2)) :
    (twoLayerGraph P Gf Gh).Adj (Fin.natAdd m v₁) (Fin.natAdd m v₂) ↔
      Gh.Adj v₁ v₂ := by
  rw [twoLayerGraph_def, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, hrel | hrel⟩
    · rcases hrel with ⟨a, b, ha, _, _⟩ | ⟨a, b, ha, hb, hab⟩ | ⟨β, ha, _⟩ | ⟨ha, _⟩
      · exact absurd ha.symm (castAdd_ne_natAdd a v₁)
      · rwa [Fin.natAdd_injective (k + 2) m ha, Fin.natAdd_injective (k + 2) m hb]
      · exact absurd ha.symm (castAdd_ne_natAdd (P.jVar β) v₁)
      · exact absurd ha.symm (castAdd_ne_natAdd P.γ₁ v₁)
    · rcases hrel with ⟨a, b, ha, _, _⟩ | ⟨a, b, ha, hb, hab⟩ | ⟨β, ha, _⟩ | ⟨ha, _⟩
      · exact absurd ha.symm (castAdd_ne_natAdd a v₂)
      · rw [Fin.natAdd_injective (k + 2) m ha, Fin.natAdd_injective (k + 2) m hb]
        exact hab.symm
      · exact absurd ha.symm (castAdd_ne_natAdd (P.jVar β) v₂)
      · exact absurd ha.symm (castAdd_ne_natAdd P.γ₁ v₂)
  · intro hadj
    refine ⟨fun h ↦ hadj.ne (Fin.natAdd_injective (k + 2) m h),
      Or.inl (Or.inr (Or.inl ⟨v₁, v₂, rfl, rfl, hadj⟩))⟩

/-- An upper-layer vertex `Fin.castAdd (k + 2) u` and a lower-layer vertex `Fin.natAdd m v` are
adjacent in `twoLayerGraph P Gf Gh` if and only if either $(u, v) = (j_\beta, \beta)$ for some
$0 \le \beta < k$ or $(u, v) = (\gamma_1, k)$. -/
@[simp, grind =]
theorem twoLayerGraph_adj_castAdd_natAdd {m k s : ℕ} (P : PathVariablePartition m k s)
    (Gf : SimpleGraph (Fin m)) (Gh : SimpleGraph (Fin (k + 2)))
    (u : Fin m) (v : Fin (k + 2)) :
    (twoLayerGraph P Gf Gh).Adj (Fin.castAdd (k + 2) u) (Fin.natAdd m v) ↔
      (∃ β : Fin k, u = P.jVar β ∧ v = ⟨β.val, by omega⟩) ∨
        (u = P.γ₁ ∧ v = ⟨k, by omega⟩) := by
  rw [twoLayerGraph_def, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, hrel | hrel⟩
    · rcases hrel with ⟨a, b, _, hb, _⟩ | ⟨a, b, ha, _, _⟩ | ⟨β, ha, hb⟩ | ⟨ha, hb⟩
      · exact absurd hb.symm (castAdd_ne_natAdd b v)
      · exact absurd ha (castAdd_ne_natAdd u a)
      · exact Or.inl ⟨β, Fin.castAdd_injective m (k + 2) ha, Fin.natAdd_injective (k + 2) m hb⟩
      · exact Or.inr ⟨Fin.castAdd_injective m (k + 2) ha, Fin.natAdd_injective (k + 2) m hb⟩
    · rcases hrel with ⟨a, b, ha, _, _⟩ | ⟨a, b, _, hb, _⟩ | ⟨β, ha, _⟩ | ⟨ha, _⟩
      · exact absurd ha.symm (castAdd_ne_natAdd a v)
      · exact absurd hb (castAdd_ne_natAdd u b)
      · exact absurd ha.symm (castAdd_ne_natAdd (P.jVar β) v)
      · exact absurd ha.symm (castAdd_ne_natAdd P.γ₁ v)
  · intro h
    refine ⟨castAdd_ne_natAdd u v, Or.inl (Or.inr (Or.inr ?_))⟩
    rcases h with ⟨β, rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨β, rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩

/-! ### Intrinsic Graph Equality: `gbfGraph (proposedZCZGBF ...) = twoLayerGraph ...` -/

private lemma gbfQuadCoeff_add' {n q : ℕ} (f g : GBF n q) (u v : Fin n) :
    gbfQuadCoeff (fun x ↦ f x + g x) u v = gbfQuadCoeff f u v + gbfQuadCoeff g u v :=
  gbfQuadCoeff_add f g u v

private lemma gbfQuadCoeff_sum {ι : Type*} {n q : ℕ} (S : Finset ι) (g : ι → GBF n q)
    (u v : Fin n) :
    gbfQuadCoeff (fun x ↦ ∑ i ∈ S, g i x) u v = ∑ i ∈ S, gbfQuadCoeff (g i) u v := by
  classical
  refine Finset.induction_on S ?_ ?_
  · simp [gbfQuadCoeff_def]
  · intro a S ha ih
    simp only [Finset.sum_insert ha]
    rw [gbfQuadCoeff_add', ih]

private lemma lowerVars_basisVec_castAdd {m n : ℕ} (u : Fin m) :
    lowerVars (n := n) (basisVec (Fin.castAdd n u)) = basisVec u := by
  ext α
  simp [lowerVars_apply, basisVec_apply]

private lemma lowerVars_basisVec_natAdd {m n : ℕ} (v : Fin n) :
    lowerVars (n := n) (basisVec (Fin.natAdd m v)) = 0 := by
  ext α
  simp [lowerVars_apply, basisVec_apply, castAdd_ne_natAdd]

private lemma upperVars_basisVec_castAdd {m n : ℕ} (u : Fin m) :
    upperVars (m := m) (basisVec (Fin.castAdd n u)) = 0 := by
  ext β
  simp [upperVars_apply, basisVec_apply, (castAdd_ne_natAdd u β).symm]

private lemma upperVars_basisVec_natAdd {m n : ℕ} (v : Fin n) :
    upperVars (m := m) (basisVec (Fin.natAdd m v)) = basisVec v := by
  ext β
  simp [upperVars_apply, basisVec_apply]

private lemma lowerVars_add {m n : ℕ} (x y : Fin (m + n) → ZMod 2) :
    lowerVars (x + y) = lowerVars x + lowerVars y := by
  ext α; simp [lowerVars_apply]

private lemma upperVars_add {m n : ℕ} (x y : Fin (m + n) → ZMod 2) :
    upperVars (x + y) = upperVars x + upperVars y := by
  ext β; simp [upperVars_apply]

private lemma lowerVars_zero {m n : ℕ} :
    lowerVars (0 : Fin (m + n) → ZMod 2) = 0 := by
  ext α; simp [lowerVars_apply]

private lemma upperVars_zero {m n : ℕ} :
    upperVars (0 : Fin (m + n) → ZMod 2) = 0 := by
  ext β; simp [upperVars_apply]

private lemma gbfQuadCoeff_halfScale {n q : ℕ} (hq : Even q) (g : GBF n 2) (u v : Fin n) :
    gbfQuadCoeff (fun x ↦ halfScale q (g x)) u v = halfScale q (gbfQuadCoeff g u v) := by
  simp only [gbfQuadCoeff_def, halfScale_add hq, halfScale_sub_zmod2 hq]

private lemma gbfQuadCoeff_halfScale_mul_const {n q : ℕ} (c : ZMod 2) (a : Fin n)
    {u v : Fin n} (huv : u ≠ v) :
    gbfQuadCoeff (fun x : Fin n → ZMod 2 ↦ halfScale q (x a * c)) u v = 0 := by
  have hfun : (fun x : Fin n → ZMod 2 ↦ halfScale q (x a * c)) =
      fun x ↦ (((q / 2 : ℕ) : ZMod q) * (c.val : ZMod q)) * ((x a).val : ZMod q) := by
    ext x
    rw [halfScale_eq_mul_val, zmod_two_mul_val, Nat.cast_mul]
    ring
  rw [hfun]
  exact gbfQuadCoeff_linear _ a huv

private lemma gbfQuadCoeff_halfScale_const_mul {n q : ℕ} (c : ZMod 2) (a : Fin n)
    {u v : Fin n} (huv : u ≠ v) :
    gbfQuadCoeff (fun x : Fin n → ZMod 2 ↦ halfScale q (c * x a)) u v = 0 := by
  have hfun : (fun x : Fin n → ZMod 2 ↦ halfScale q (c * x a)) =
      fun x ↦ halfScale q (x a * c) := by
    ext x; rw [mul_comm]
  rw [hfun]
  exact gbfQuadCoeff_halfScale_mul_const c a huv

private lemma gbfQuadCoeff_halfScale_mul {n q : ℕ} {a b : Fin n} (hab : a ≠ b)
    {u v : Fin n} (huv : u ≠ v) :
    gbfQuadCoeff (fun x : Fin n → ZMod 2 ↦ halfScale q (x a * x b)) u v =
      if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then halfScale q 1 else 0 := by
  have hfun : (fun x : Fin n → ZMod 2 ↦ halfScale q (x a * x b)) =
      fun x ↦ ((q / 2 : ℕ) : ZMod q) * ((x a).val : ZMod q) * ((x b).val : ZMod q) := by
    ext x
    rw [halfScale_eq_mul_val, zmod_two_mul_val, Nat.cast_mul, mul_assoc]
  rw [hfun, gbfQuadCoeff_quad ((q / 2 : ℕ) : ZMod q) hab huv, halfScale_one]

private lemma gbfQuadCoeff_proposedZCZGBF {m k s q : ℕ} (P : PathVariablePartition m k s)
    (f : GBF m q) (h : GBF (k + 2) 2) (hq : Even q)
    (t₁ : Fin (2 ^ s)) (t₂ : Fin (2 ^ (k + 1))) {u v : Fin (m + (k + 2))} (huv : u ≠ v) :
    gbfQuadCoeff (proposedZCZGBF P f h t₁ t₂) u v =
      gbfQuadCoeff (fun x : Fin (m + (k + 2)) → ZMod 2 ↦ f (lowerVars x)) u v +
      halfScale q (gbfQuadCoeff (fun x : Fin (m + (k + 2)) → ZMod 2 ↦ h (upperVars x)) u v) +
      (∑ β : Fin k,
        if (u = Fin.natAdd m ⟨β.val, by omega⟩ ∧ v = Fin.castAdd (k + 2) (P.jVar β)) ∨
          (u = Fin.castAdd (k + 2) (P.jVar β) ∧ v = Fin.natAdd m ⟨β.val, by omega⟩) then
          halfScale q 1 else 0) +
      (if (u = Fin.natAdd m ⟨k, by omega⟩ ∧ v = Fin.castAdd (k + 2) P.γ₁) ∨
        (u = Fin.castAdd (k + 2) P.γ₁ ∧ v = Fin.natAdd m ⟨k, by omega⟩) then
        halfScale q 1 else 0) := by
  have hdecomp :
      proposedZCZGBF P f h t₁ t₂ =
        fun x ↦
          f (lowerVars x) +
          (halfScale q (h (upperVars x)) +
            (∑ β : Fin k,
              halfScale q
                (x (Fin.natAdd m ⟨β.val, by omega⟩) * x (Fin.castAdd (k + 2) (P.jVar β)))) +
            (∑ α : Fin s,
              halfScale q
                (x (Fin.natAdd m ⟨k - s + α.val, by have := P.hs; omega⟩) *
                  pAryDigits 2 s t₁.val α)) +
            (∑ β : Fin k,
              halfScale q
                (pAryDigits 2 (k + 1) t₂.val ⟨β.val, by omega⟩ *
                  x (Fin.castAdd (k + 2) (P.jVar β)))) +
            halfScale q (x (Fin.natAdd m ⟨k, by omega⟩) * x (Fin.castAdd (k + 2) P.γ₁)) +
            halfScale q
              (pAryDigits 2 (k + 1) t₂.val ⟨k, by omega⟩ * x (Fin.castAdd (k + 2) P.γ₂))) := by
    ext x
    simp only [proposedZCZGBF_apply, lowerVars_apply, upperVars_apply, halfScale_add hq,
      halfScale_sum hq]
  rw [hdecomp, gbfQuadCoeff_add', gbfQuadCoeff_add', gbfQuadCoeff_add', gbfQuadCoeff_add',
    gbfQuadCoeff_add', gbfQuadCoeff_add', gbfQuadCoeff_halfScale hq]
  have hlin1 :
      gbfQuadCoeff
        (fun x : Fin (m + (k + 2)) → ZMod 2 ↦
          ∑ α : Fin s,
            halfScale q
              (x (Fin.natAdd m ⟨k - s + α.val, by have := P.hs; omega⟩) *
                pAryDigits 2 s t₁.val α)) u v = 0 := by
    rw [gbfQuadCoeff_sum]
    exact Finset.sum_eq_zero fun α _ ↦ gbfQuadCoeff_halfScale_mul_const _ _ huv
  have hlin2 :
      gbfQuadCoeff
        (fun x : Fin (m + (k + 2)) → ZMod 2 ↦
          ∑ β : Fin k,
            halfScale q
              (pAryDigits 2 (k + 1) t₂.val ⟨β.val, by omega⟩ *
                x (Fin.castAdd (k + 2) (P.jVar β)))) u v = 0 := by
    rw [gbfQuadCoeff_sum]
    exact Finset.sum_eq_zero fun β _ ↦ gbfQuadCoeff_halfScale_const_mul _ _ huv
  have hlin3 :
      gbfQuadCoeff
        (fun x : Fin (m + (k + 2)) → ZMod 2 ↦
          halfScale q
            (pAryDigits 2 (k + 1) t₂.val ⟨k, by omega⟩ * x (Fin.castAdd (k + 2) P.γ₂))) u v = 0 :=
    gbfQuadCoeff_halfScale_const_mul _ _ huv
  have hq1 :
      gbfQuadCoeff
        (fun x : Fin (m + (k + 2)) → ZMod 2 ↦
          ∑ β : Fin k,
            halfScale q
              (x (Fin.natAdd m ⟨β.val, by omega⟩) * x (Fin.castAdd (k + 2) (P.jVar β)))) u v =
      ∑ β : Fin k,
        if (u = Fin.natAdd m ⟨β.val, by omega⟩ ∧ v = Fin.castAdd (k + 2) (P.jVar β)) ∨
          (u = Fin.castAdd (k + 2) (P.jVar β) ∧ v = Fin.natAdd m ⟨β.val, by omega⟩) then
          halfScale q 1 else 0 := by
    rw [gbfQuadCoeff_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    exact gbfQuadCoeff_halfScale_mul (castAdd_ne_natAdd _ _).symm huv
  have hq2 :
      gbfQuadCoeff
        (fun x : Fin (m + (k + 2)) → ZMod 2 ↦
          halfScale q (x (Fin.natAdd m ⟨k, by omega⟩) * x (Fin.castAdd (k + 2) P.γ₁))) u v =
      if (u = Fin.natAdd m ⟨k, by omega⟩ ∧ v = Fin.castAdd (k + 2) P.γ₁) ∨
        (u = Fin.castAdd (k + 2) P.γ₁ ∧ v = Fin.natAdd m ⟨k, by omega⟩) then
        halfScale q 1 else 0 :=
    gbfQuadCoeff_halfScale_mul (castAdd_ne_natAdd _ _).symm huv
  rw [hlin1, hlin2, hlin3, hq1, hq2]
  ring

private lemma gbfGraph_proposedZCZGBF_adj_castAdd_castAdd {m k s q : ℕ}
    (P : PathVariablePartition m k s) (f : GBF m q) (h : GBF (k + 2) 2) (hq : Even q)
    (t₁ : Fin (2 ^ s)) (t₂ : Fin (2 ^ (k + 1))) (u₁ u₂ : Fin m) :
    (gbfGraph (proposedZCZGBF P f h t₁ t₂)).Adj
        (Fin.castAdd (k + 2) u₁) (Fin.castAdd (k + 2) u₂) ↔
      (gbfGraph f).Adj u₁ u₂ := by
  simp only [gbfGraph_adj]
  have hne_iff : Fin.castAdd (k + 2) u₁ ≠ Fin.castAdd (k + 2) u₂ ↔ u₁ ≠ u₂ :=
    (Fin.castAdd_injective m (k + 2)).ne_iff
  rw [hne_iff]
  refine and_congr_right fun hu ↦ ?_
  have huv : Fin.castAdd (k + 2) u₁ ≠ Fin.castAdd (k + 2) u₂ := hne_iff.mpr hu
  rw [gbfQuadCoeff_proposedZCZGBF P f h hq t₁ t₂ huv]
  have hf_eq :
      gbfQuadCoeff (fun x : Fin (m + (k + 2)) → ZMod 2 ↦ f (lowerVars x))
        (Fin.castAdd (k + 2) u₁) (Fin.castAdd (k + 2) u₂) = gbfQuadCoeff f u₁ u₂ := by
    simp only [gbfQuadCoeff_def, lowerVars_add, lowerVars_basisVec_castAdd, lowerVars_zero]
  have hh_eq :
      gbfQuadCoeff (fun x : Fin (m + (k + 2)) → ZMod 2 ↦ h (upperVars x))
        (Fin.castAdd (k + 2) u₁) (Fin.castAdd (k + 2) u₂) = 0 := by
    simp only [gbfQuadCoeff_def, upperVars_add, upperVars_basisVec_castAdd, upperVars_zero,
      add_zero]
    ring
  have hcross1 :
      (∑ β : Fin k,
        if (Fin.castAdd (k + 2) u₁ = Fin.natAdd m ⟨β.val, by omega⟩ ∧
            Fin.castAdd (k + 2) u₂ = Fin.castAdd (k + 2) (P.jVar β)) ∨
          (Fin.castAdd (k + 2) u₁ = Fin.castAdd (k + 2) (P.jVar β) ∧
            Fin.castAdd (k + 2) u₂ = Fin.natAdd m ⟨β.val, by omega⟩) then
          halfScale q 1 else 0) = 0 := by
    refine Finset.sum_eq_zero fun β _ ↦ ite_eq_right ?_
    rintro (⟨h1, _⟩ | ⟨_, h2⟩)
    · exact castAdd_ne_natAdd u₁ _ h1
    · exact castAdd_ne_natAdd u₂ _ h2
  have hcross2 :
      (if (Fin.castAdd (k + 2) u₁ = Fin.natAdd m ⟨k, by omega⟩ ∧
          Fin.castAdd (k + 2) u₂ = Fin.castAdd (k + 2) P.γ₁) ∨
        (Fin.castAdd (k + 2) u₁ = Fin.castAdd (k + 2) P.γ₁ ∧
          Fin.castAdd (k + 2) u₂ = Fin.natAdd m ⟨k, by omega⟩) then
        halfScale q 1 else 0) = 0 := by
    refine ite_eq_right ?_
    rintro (⟨h1, _⟩ | ⟨_, h2⟩)
    · exact castAdd_ne_natAdd u₁ _ h1
    · exact castAdd_ne_natAdd u₂ _ h2
  rw [hf_eq, hh_eq, halfScale_zero, hcross1, hcross2, add_zero, add_zero, add_zero]

private lemma gbfGraph_proposedZCZGBF_adj_natAdd_natAdd {m k s q : ℕ}
    (P : PathVariablePartition m k s) (f : GBF m q) (h : GBF (k + 2) 2)
    (hq : Even q) (hq2 : 2 ≤ q) (t₁ : Fin (2 ^ s)) (t₂ : Fin (2 ^ (k + 1)))
    (v₁ v₂ : Fin (k + 2)) :
    (gbfGraph (proposedZCZGBF P f h t₁ t₂)).Adj (Fin.natAdd m v₁) (Fin.natAdd m v₂) ↔
      (gbfGraph h).Adj v₁ v₂ := by
  simp only [gbfGraph_adj]
  have hne_iff : Fin.natAdd m v₁ ≠ Fin.natAdd m v₂ ↔ v₁ ≠ v₂ :=
    (Fin.natAdd_injective (k + 2) m).ne_iff
  rw [hne_iff]
  refine and_congr_right fun hv ↦ ?_
  have huv : Fin.natAdd m v₁ ≠ Fin.natAdd m v₂ := hne_iff.mpr hv
  rw [gbfQuadCoeff_proposedZCZGBF P f h hq t₁ t₂ huv]
  have hf_eq :
      gbfQuadCoeff (fun x : Fin (m + (k + 2)) → ZMod 2 ↦ f (lowerVars x))
        (Fin.natAdd m v₁) (Fin.natAdd m v₂) = 0 := by
    simp only [gbfQuadCoeff_def, lowerVars_add, lowerVars_basisVec_natAdd, lowerVars_zero, add_zero]
    ring
  have hh_eq :
      gbfQuadCoeff (fun x : Fin (m + (k + 2)) → ZMod 2 ↦ h (upperVars x))
        (Fin.natAdd m v₁) (Fin.natAdd m v₂) = gbfQuadCoeff h v₁ v₂ := by
    simp only [gbfQuadCoeff_def, upperVars_add, upperVars_basisVec_natAdd, upperVars_zero]
  have hcross1 :
      (∑ β : Fin k,
        if (Fin.natAdd m v₁ = Fin.natAdd m ⟨β.val, by omega⟩ ∧
            Fin.natAdd m v₂ = Fin.castAdd (k + 2) (P.jVar β)) ∨
          (Fin.natAdd m v₁ = Fin.castAdd (k + 2) (P.jVar β) ∧
            Fin.natAdd m v₂ = Fin.natAdd m ⟨β.val, by omega⟩) then
          halfScale q 1 else 0) = 0 := by
    refine Finset.sum_eq_zero fun β _ ↦ ite_eq_right ?_
    rintro (⟨_, h2⟩ | ⟨h1, _⟩)
    · exact (castAdd_ne_natAdd _ v₂) h2.symm
    · exact (castAdd_ne_natAdd _ v₁) h1.symm
  have hcross2 :
      (if (Fin.natAdd m v₁ = Fin.natAdd m ⟨k, by omega⟩ ∧
          Fin.natAdd m v₂ = Fin.castAdd (k + 2) P.γ₁) ∨
        (Fin.natAdd m v₁ = Fin.castAdd (k + 2) P.γ₁ ∧
          Fin.natAdd m v₂ = Fin.natAdd m ⟨k, by omega⟩) then
        halfScale q 1 else 0) = 0 := by
    refine ite_eq_right ?_
    rintro (⟨_, h2⟩ | ⟨h1, _⟩)
    · exact (castAdd_ne_natAdd _ v₂) h2.symm
    · exact (castAdd_ne_natAdd _ v₁) h1.symm
  rw [hf_eq, hh_eq, hcross1, hcross2, zero_add, add_zero, add_zero,
    not_iff_not, halfScale_eq_zero_iff hq hq2]

private lemma gbfGraph_proposedZCZGBF_adj_castAdd_natAdd {m k s q : ℕ}
    (P : PathVariablePartition m k s) (f : GBF m q) (h : GBF (k + 2) 2)
    (hq : Even q) (hq2 : 2 ≤ q) (t₁ : Fin (2 ^ s)) (t₂ : Fin (2 ^ (k + 1)))
    (u : Fin m) (v : Fin (k + 2)) :
    (gbfGraph (proposedZCZGBF P f h t₁ t₂)).Adj (Fin.castAdd (k + 2) u) (Fin.natAdd m v) ↔
      (∃ β : Fin k, u = P.jVar β ∧ v = ⟨β.val, by omega⟩) ∨
        (u = P.γ₁ ∧ v = ⟨k, by omega⟩) := by
  have huv : Fin.castAdd (k + 2) u ≠ Fin.natAdd m v := castAdd_ne_natAdd u v
  rw [gbfGraph_adj, and_iff_right huv, gbfQuadCoeff_proposedZCZGBF P f h hq t₁ t₂ huv]
  have hf_eq :
      gbfQuadCoeff (fun x : Fin (m + (k + 2)) → ZMod 2 ↦ f (lowerVars x))
        (Fin.castAdd (k + 2) u) (Fin.natAdd m v) = 0 := by
    simp only [gbfQuadCoeff_def, lowerVars_add, lowerVars_basisVec_castAdd,
      lowerVars_basisVec_natAdd, lowerVars_zero, add_zero]
    ring
  have hh_eq :
      gbfQuadCoeff (fun x : Fin (m + (k + 2)) → ZMod 2 ↦ h (upperVars x))
        (Fin.castAdd (k + 2) u) (Fin.natAdd m v) = 0 := by
    simp only [gbfQuadCoeff_def, upperVars_add, upperVars_basisVec_castAdd,
      upperVars_basisVec_natAdd, upperVars_zero, zero_add]
    ring
  rw [hf_eq, hh_eq, halfScale_zero, add_zero, zero_add]
  have h1ne : halfScale q 1 ≠ 0 := fun hz ↦ one_ne_zero ((halfScale_eq_zero_iff hq hq2 1).mp hz)
  have hsimp_β : ∀ β : Fin k,
      ((Fin.castAdd (k + 2) u = Fin.natAdd m ⟨β.val, by omega⟩ ∧
          Fin.natAdd m v = Fin.castAdd (k + 2) (P.jVar β)) ∨
        (Fin.castAdd (k + 2) u = Fin.castAdd (k + 2) (P.jVar β) ∧
          Fin.natAdd m v = Fin.natAdd m ⟨β.val, by omega⟩)) ↔
      (u = P.jVar β ∧ v = ⟨β.val, by omega⟩) := fun β ↦ by
    constructor
    · rintro (⟨h1, _⟩ | ⟨h1, h2⟩)
      · exact absurd h1 (castAdd_ne_natAdd u _)
      · exact ⟨Fin.castAdd_injective m (k + 2) h1, Fin.natAdd_injective (k + 2) m h2⟩
    · rintro ⟨rfl, rfl⟩
      exact Or.inr ⟨rfl, rfl⟩
  have hsimp_γ :
      ((Fin.castAdd (k + 2) u = Fin.natAdd m ⟨k, by omega⟩ ∧
          Fin.natAdd m v = Fin.castAdd (k + 2) P.γ₁) ∨
        (Fin.castAdd (k + 2) u = Fin.castAdd (k + 2) P.γ₁ ∧
          Fin.natAdd m v = Fin.natAdd m ⟨k, by omega⟩)) ↔
      (u = P.γ₁ ∧ v = ⟨k, by omega⟩) := by
    constructor
    · rintro (⟨h1, _⟩ | ⟨h1, h2⟩)
      · exact absurd h1 (castAdd_ne_natAdd u _)
      · exact ⟨Fin.castAdd_injective m (k + 2) h1, Fin.natAdd_injective (k + 2) m h2⟩
    · rintro ⟨rfl, rfl⟩
      exact Or.inr ⟨rfl, rfl⟩
  simp only [hsimp_β, hsimp_γ]
  by_cases hβ : ∃ β : Fin k, u = P.jVar β ∧ v = ⟨β.val, by omega⟩
  · rcases hβ with ⟨β₀, rfl, rfl⟩
    have hsum :
        (∑ β : Fin k,
          if P.jVar β₀ = P.jVar β ∧ (⟨β₀.val, by omega⟩ : Fin (k + 2)) = ⟨β.val, by omega⟩ then
            halfScale q 1 else 0) = halfScale q 1 := by
      rw [Finset.sum_eq_single β₀]
      · simp
      · intro β _ hne
        exact ite_eq_right fun hcond ↦ hne (P.jVar.injective hcond.1).symm
      · intro hmem; exact absurd (Finset.mem_univ β₀) hmem
    have hnotγ : ¬(P.jVar β₀ = P.γ₁ ∧ (⟨β₀.val, by omega⟩ : Fin (k + 2)) = ⟨k, by omega⟩) :=
      fun hcond ↦ (P.γ₁_ne_jVar β₀) hcond.1.symm
    rw [hsum, ite_eq_right hnotγ, add_zero]
    exact ⟨fun _ ↦ Or.inl ⟨β₀, rfl, rfl⟩, fun _ ↦ h1ne⟩
  · have hsum0 :
        (∑ β : Fin k, if u = P.jVar β ∧ v = ⟨β.val, by omega⟩ then halfScale q 1 else 0) = 0 :=
      Finset.sum_eq_zero fun β _ ↦ ite_eq_right fun hcond ↦ hβ ⟨β, hcond⟩
    rw [hsum0, zero_add]
    by_cases hγ : u = P.γ₁ ∧ v = ⟨k, by omega⟩
    · rw [ite_eq_left hγ]
      exact ⟨fun _ ↦ Or.inr hγ, fun _ ↦ h1ne⟩
    · rw [ite_eq_right hγ]
      exact ⟨fun h0 ↦ absurd rfl h0, fun hor ↦ absurd hor (not_or.mpr ⟨hβ, hγ⟩)⟩

/-- Section IV / Figure 1 bridge theorem: for every even $q \ge 2$, the intrinsic quadratic graph
`gbfGraph (proposedZCZGBF P f h t₁ t₂)` of Equation (12) is literally equal to the two-layer graph
`twoLayerGraph P (gbfGraph f) (gbfGraph h)`. -/
theorem gbfGraph_proposedZCZGBF_eq_twoLayerGraph {m k s q : ℕ}
    (P : PathVariablePartition m k s) (f : GBF m q) (h : GBF (k + 2) 2)
    (hq : Even q) (hq2 : 2 ≤ q) (t₁ : Fin (2 ^ s)) (t₂ : Fin (2 ^ (k + 1))) :
    gbfGraph (proposedZCZGBF P f h t₁ t₂) = twoLayerGraph P (gbfGraph f) (gbfGraph h) := by
  ext u v
  refine Fin.addCases (fun u₁ ↦ Fin.addCases (fun u₂ ↦ ?_) (fun v₂ ↦ ?_) v)
    (fun v₁ ↦ Fin.addCases (fun u₂ ↦ ?_) (fun v₂ ↦ ?_) v) u
  · rw [gbfGraph_proposedZCZGBF_adj_castAdd_castAdd P f h hq t₁ t₂ u₁ u₂,
      twoLayerGraph_adj_castAdd_castAdd]
  · rw [gbfGraph_proposedZCZGBF_adj_castAdd_natAdd P f h hq hq2 t₁ t₂ u₁ v₂,
      twoLayerGraph_adj_castAdd_natAdd]
  · rw [SimpleGraph.adj_comm, SimpleGraph.adj_comm (G := twoLayerGraph P (gbfGraph f) (gbfGraph h)),
      gbfGraph_proposedZCZGBF_adj_castAdd_natAdd P f h hq hq2 t₁ t₂ u₂ v₁,
      twoLayerGraph_adj_castAdd_natAdd]
  · rw [gbfGraph_proposedZCZGBF_adj_natAdd_natAdd P f h hq hq2 t₁ t₂ v₁ v₂,
      twoLayerGraph_adj_natAdd_natAdd]

/-! ### Layer Vertex Counts (Section IV, Figure 1) -/

/-- The finset of all $m$ upper-layer vertices $\{0, \dots, m - 1\}$ in
$\mathrm{Fin}(m + (k + 2))$. -/
def upperLayerVertices (m k : ℕ) : Finset (Fin (m + (k + 2))) :=
  Finset.univ.map (Fin.castAddEmb (k + 2))

theorem upperLayerVertices_def (m k : ℕ) :
    upperLayerVertices m k = Finset.univ.map (Fin.castAddEmb (k + 2)) := by
  rfl

/-- The upper layer contains $m$ vertices. -/
@[simp, grind =]
theorem card_upperLayerVertices (m k : ℕ) :
    (upperLayerVertices m k).card = m := by
  simp [upperLayerVertices]

/-- Two raised to the number of vertices in the upper layer equals the intra-set ZCZ width $2^m$ of
each ZCZ sequence set $\boldsymbol{\mathscr{Z}}^{t_1}$. -/
theorem two_pow_card_upperLayer_eq_zcz (m k : ℕ) :
    2 ^ (upperLayerVertices m k).card = 2 ^ m := by
  rw [card_upperLayerVertices]

/-- The finset of upper-layer vertices excluding the $s$ isolated vertices in $J_s$:
$\{0, \dots, m - s - 1\} \subseteq \mathrm{Fin}(m + (k + 2))$. -/
def nonIsolatedUpperLayerVertices {m k s : ℕ} (P : PathVariablePartition m k s) :
    Finset (Fin (m + (k + 2))) :=
  (Finset.univ \ Finset.univ.map P.restrictJs).map (Fin.castAddEmb (k + 2))

theorem nonIsolatedUpperLayerVertices_def {m k s : ℕ} (P : PathVariablePartition m k s) :
    nonIsolatedUpperLayerVertices P =
      (Finset.univ \ Finset.univ.map P.restrictJs).map (Fin.castAddEmb (k + 2)) := by
  rfl

/-- The number of upper-layer vertices outside the $s$ isolated vertices in $J_s$ equals $m - s$. -/
@[simp, grind =]
theorem card_nonIsolatedUpperLayerVertices {m k s : ℕ} (P : PathVariablePartition m k s) :
    (nonIsolatedUpperLayerVertices P).card = m - s := by
  rw [nonIsolatedUpperLayerVertices_def, Finset.card_map,
    Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, Fintype.card_fin, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- One less than two raised to the number of non-isolated upper-layer vertices equals the
inter-set ZCCZ width $2^{m-s} - 1$. -/
theorem two_pow_card_nonIsolatedUpperLayer_sub_one_eq_zccz
    {m k s : ℕ} (P : PathVariablePartition m k s) :
    2 ^ (nonIsolatedUpperLayerVertices P).card - 1 = 2 ^ (m - s) - 1 := by
  rw [card_nonIsolatedUpperLayerVertices]

/-! ### Section IV: Complete Formalization of Example 1 ($m = 4, q = 2, s = 1, k = 2$) -/

/-- The base quadratic form Boolean function
$f(x_0, x_1, x_2, x_3) + h(x_4, x_5, x_6, x_7) + x_0 x_4 + x_2 x_6 + x_3 x_5$ on $8$ binary
variables for Example 1 (`main.tex:428–453`). -/
def example1BaseGBF : GBF 8 2 :=
  fun x ↦
    example1F (lowerVars (m := 4) (n := 4) x) + example1H (upperVars (m := 4) (n := 4) x) +
      x 0 * x 4 + x 2 * x 6 + x 3 * x 5

theorem example1BaseGBF_def :
    example1BaseGBF =
      fun x ↦
        example1F (lowerVars (m := 4) (n := 4) x) + example1H (upperVars (m := 4) (n := 4) x) +
          x 0 * x 4 + x 2 * x 6 + x 3 * x 5 := by
  rfl

@[simp, grind =]
theorem example1BaseGBF_apply (x : Fin 8 → ZMod 2) :
    example1BaseGBF x =
      example1F (lowerVars (m := 4) (n := 4) x) + example1H (upperVars (m := 4) (n := 4) x) +
        x 0 * x 4 + x 2 * x 6 + x 3 * x 5 := by
  rfl

/-- For the Example 1 parameters (`example1Partition`, `example1F`, `example1H`),
`proposedZCZGBF` equals `example1BaseGBF` plus the linear terms
$b_0 x_0 + b_1 x_3 + b_2 x_1 + (t_1)_0 x_5$ (Equation (13)). -/
theorem proposedZCZGBF_example1_eq (t₁ : Fin 2) (t₂ : Fin 8) (x : Fin 8 → ZMod 2) :
    proposedZCZGBF example1Partition example1F example1H t₁ t₂ x =
      example1BaseGBF x +
        pAryDigits 2 3 t₂.val 0 * x 0 + pAryDigits 2 3 t₂.val 1 * x 3 +
        pAryDigits 2 3 t₂.val 2 * x 1 + pAryDigits 2 1 t₁.val 0 * x 5 := by
  rw [proposedZCZGBF_two_apply, example1BaseGBF_apply]
  rw [Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_two]
  simp only [example1Partition_jVar_zero, example1Partition_jVar_one,
    example1Partition_γ₁, example1Partition_γ₂, lowerVars_apply, upperVars_apply]
  change example1F (lowerVars (m := 4) (n := 4) x) +
      example1H (upperVars (m := 4) (n := 4) x) +
      (x 4 * x 0 + x 5 * x 3) + (x 5 * pAryDigits 2 1 t₁.val 0) +
      (pAryDigits 2 3 t₂.val 0 * x 0 + pAryDigits 2 3 t₂.val 1 * x 3) +
      x 6 * x 2 + pAryDigits 2 3 t₂.val 2 * x 1 =
    example1F (lowerVars (m := 4) (n := 4) x) +
      example1H (upperVars (m := 4) (n := 4) x) +
      x 0 * x 4 + x 2 * x 6 + x 3 * x 5 +
      pAryDigits 2 3 t₂.val 0 * x 0 + pAryDigits 2 3 t₂.val 1 * x 3 +
      pAryDigits 2 3 t₂.val 2 * x 1 + pAryDigits 2 1 t₁.val 0 * x 5
  ring

/-- The first $(8, 16, 256)$-ZCZ sequence set $\boldsymbol{\mathscr{Z}}^0$ ($t_1 = 0$) from
Example 1. -/
noncomputable def example1ZCZSet0 : Fin 8 → Fin 256 → ℂ :=
  proposedZCZSet example1Partition example1F example1H 0

theorem example1ZCZSet0_def :
    example1ZCZSet0 = proposedZCZSet example1Partition example1F example1H 0 := by
  rfl

@[simp, grind =]
theorem example1ZCZSet0_apply (t₂ : Fin 8) :
    example1ZCZSet0 t₂ = proposedZCZSeq example1Partition example1F example1H 0 t₂ := by
  rw [example1ZCZSet0_def, proposedZCZSet_apply]

/-- The second $(8, 16, 256)$-ZCZ sequence set $\boldsymbol{\mathscr{Z}}^1$ ($t_1 = 1$) from
Example 1. -/
noncomputable def example1ZCZSet1 : Fin 8 → Fin 256 → ℂ :=
  proposedZCZSet example1Partition example1F example1H 1

theorem example1ZCZSet1_def :
    example1ZCZSet1 = proposedZCZSet example1Partition example1F example1H 1 := by
  rfl

@[simp, grind =]
theorem example1ZCZSet1_apply (t₂ : Fin 8) :
    example1ZCZSet1 t₂ = proposedZCZSeq example1Partition example1F example1H 1 t₂ := by
  rw [example1ZCZSet1_def, proposedZCZSet_apply]

/-- The first sequence set $\boldsymbol{\mathscr{Z}}^0$ (`example1ZCZSet0`) is an
$(8, 16, 256)$-ZCZ sequence set. -/
theorem isZCZSequenceSet_example1ZCZSet0 :
    IsZCZSequenceSet 16 example1ZCZSet0 :=
  isZCZSequenceSet_proposedZCZSet example1Partition isRestrictedPathGBF_example1F
    isLGPBooleanFunction_example1H even_two (le_refl 2) 0

/-- The second sequence set $\boldsymbol{\mathscr{Z}}^1$ (`example1ZCZSet1`) is an
$(8, 16, 256)$-ZCZ sequence set. -/
theorem isZCZSequenceSet_example1ZCZSet1 :
    IsZCZSequenceSet 16 example1ZCZSet1 :=
  isZCZSequenceSet_proposedZCZSet example1Partition isRestrictedPathGBF_example1F
    isLGPBooleanFunction_example1H even_two (le_refl 2) 1

/-- The parameter triple $(8, 16, 256)$ of each sequence set $\boldsymbol{\mathscr{Z}}^0$ and
$\boldsymbol{\mathscr{Z}}^1$ is binary-optimal (`IsBinaryOptimalZCZParams 8 16 256`). -/
theorem isBinaryOptimalZCZParams_example1 :
    IsBinaryOptimalZCZParams 8 16 256 :=
  isBinaryOptimalZCZParams_proposedZCZSet 4 2

/-- The pair of sequence sets $\{\boldsymbol{\mathscr{Z}}^0, \boldsymbol{\mathscr{Z}}^1\}$ forms a
multiple ZCZ sequence set of two $(8, 16, 256)$-ZCZ sequence sets with inter-set ZCCZ equal to
$7$. -/
theorem isMultipleZCZSequenceSet_example1 :
    IsMultipleZCZSequenceSet 16 7
      (proposedMultipleZCZ example1Partition example1F example1H) :=
  isMultipleZCZSequenceSet_proposedMultipleZCZ example1Partition isRestrictedPathGBF_example1F
    isLGPBooleanFunction_example1H even_two (le_refl 2)

/-- The union $\boldsymbol{\mathscr{Z}} = \boldsymbol{\mathscr{Z}}^0 \cup
\boldsymbol{\mathscr{Z}}^1$ is a $(16, 7, 256)$-ZCZ sequence set. -/
theorem isZCZSequenceSet_example1Union :
    IsZCZSequenceSet 7
      (proposedUnionZCZSet example1Partition example1F example1H) :=
  isZCZSequenceSet_proposedUnionZCZSet example1Partition isRestrictedPathGBF_example1F
    isLGPBooleanFunction_example1H even_two (le_refl 2)

/-- The parameter triple $(16, 7, 256)$ of the union sequence set
$\boldsymbol{\mathscr{Z}}^0 \cup \boldsymbol{\mathscr{Z}}^1$ is binary near-optimal
(`IsBinaryNearOptimalZCZParams 16 7 256`). -/
theorem isBinaryNearOptimalZCZParams_example1Union :
    IsBinaryNearOptimalZCZParams 16 7 256 :=
  isBinaryNearOptimalZCZParams_proposedUnion example1Partition

end Papers.arxiv_2301_02144
