module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erik Christensen, "Bilinear forms, Schur
   multipliers, complete boundedness and duality", arXiv:2301.05005,
   https://arxiv.org/abs/2301.05005, DOI: https://doi.org/10.7146/math.scand.a-140205. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_05005.Operators

import TauCeti.Analysis.Matrix.Grothendieck

/-!
# Complex Grothendieck and Little Grothendieck Constants

This module formalizes the complex Grothendieck constant $K_G^{\mathbb{C}}$ and little
Grothendieck constant $k_G^{\mathbb{C}}$ used throughout Erik Christensen,
*Bilinear forms, Schur multipliers, complete boundedness and duality* (`arXiv:2301.05005`,
`main.tex`), proved constructively under standard Lean axioms
on top of `TauCeti.Analysis.Matrix.Grothendieck`:

1. **Zero-padding invariance**: upper-left zero padding `OperatorSpace.padMatrix` preserves
   `‖formB X‖`, `(formB X).cbNorm`, `‖(formB X).matrixAmplify k‖`, `‖opF X‖`, `(opF X).cbNorm`,
   and `‖(opF X).opAmplify k k‖`, and definiteness (`‖formB X‖ = 0 ↔ X = 0`,
   `‖opF X‖ = 0 ↔ X = 0`).
2. **Complex Grothendieck constant `complexGrothendieckConst`** ($K_G^{\mathbb{C}}$): defined as
   the sharp infimum over all admissible universal constants in Grothendieck's inequality for
   `formB X`, attaining its infimum with $1 \le K_G^{\mathbb{C}} \le 16$, extending to arbitrary
   complex inner product spaces, and controlled by the square matrix amplifications
   `‖(formB X).matrixAmplify k‖`.
3. **Little Grothendieck constant `littleGrothendieckConst`** ($k_G^{\mathbb{C}}$): defined as the
   sharp infimum over constants bounding `(opF X).cbNorm ≤ c * ‖opF X‖`, proved finite via
   `formB (Xᴴ * X)` with $1 \le k_G^{\mathbb{C}} \le \sqrt{K_G^{\mathbb{C}}} \le 4$, yielding
   `(opF X).cbNorm ≤ k_G^{\mathbb{C}} ‖opF X‖`, `(opG X).cbNorm ≤ k_G^{\mathbb{C}} ‖opG X‖`, the
   vector-valued little Grothendieck inequality, and equivalence with the supremum over square
   matrix amplifications.

## Main declarations

- `Papers.arxiv_2301_05005.norm_formB_padMatrix`
- `Papers.arxiv_2301_05005.norm_matrixAmplify_formB_padMatrix`
- `Papers.arxiv_2301_05005.cbNorm_formB_padMatrix`
- `Papers.arxiv_2301_05005.norm_opF_padMatrix`
- `Papers.arxiv_2301_05005.norm_opAmplify_opF_padMatrix`
- `Papers.arxiv_2301_05005.cbNorm_opF_padMatrix`
- `Papers.arxiv_2301_05005.norm_formB_eq_zero_iff`
- `Papers.arxiv_2301_05005.norm_opF_eq_zero_iff`
- `Papers.arxiv_2301_05005.grothendieckConstSet`
- `Papers.arxiv_2301_05005.complexGrothendieckConst`
- `Papers.arxiv_2301_05005.complexGrothendieckConst_mem`
- `Papers.arxiv_2301_05005.one_le_complexGrothendieckConst`
- `Papers.arxiv_2301_05005.complexGrothendieckConst_le_sixteen`
- `Papers.arxiv_2301_05005.norm_sum_sum_mul_inner_le_complexGrothendieckConst`
- `Papers.arxiv_2301_05005.norm_sum_sum_mul_inner_le_complexGrothendieckConst_mul`
- `Papers.arxiv_2301_05005.norm_sum_sum_mul_inner_le_matrixAmplify_formB`
- `Papers.arxiv_2301_05005.le_complexGrothendieckConst_iff`
- `Papers.arxiv_2301_05005.complexGrothendieckConst_le_of_forall_square_matrixAmplify_formB`
- `Papers.arxiv_2301_05005.norm_formB_conjTranspose_mul_self_le`
- `Papers.arxiv_2301_05005.cbNorm_opF_le_sqrt_complexGrothendieckConst`
- `Papers.arxiv_2301_05005.littleGrothendieckSet`
- `Papers.arxiv_2301_05005.littleGrothendieckConst`
- `Papers.arxiv_2301_05005.littleGrothendieckConst_mem`
- `Papers.arxiv_2301_05005.one_le_littleGrothendieckConst`
- `Papers.arxiv_2301_05005.littleGrothendieckConst_le_sqrt_complexGrothendieckConst`
- `Papers.arxiv_2301_05005.littleGrothendieckConst_le_four`
- `Papers.arxiv_2301_05005.cbNorm_opF_le`
- `Papers.arxiv_2301_05005.cbNorm_opG_le`
- `Papers.arxiv_2301_05005.sum_norm_sq_smul_le_cbNorm_opF`
- `Papers.arxiv_2301_05005.littleGrothendieckConst_le_of_forall_square_opAmplify_opF`
- `Papers.arxiv_2301_05005.hadamardTwo_grothendieck_witness`

## Source correspondence

- `main.tex`:
  - Section 1 & Eq.  (Grothendieck constant $K_G^{\mathbb{C}}$):
    `grothendieckConstSet`, `complexGrothendieckConst`, `complexGrothendieckConst_mem`,
    `one_le_complexGrothendieckConst`, `complexGrothendieckConst_le_sixteen`,
    `norm_sum_sum_mul_inner_le_complexGrothendieckConst`.
  - Section 2, Theorems  &  (little Grothendieck bounds
    $\|F_X\|_{cb} \le k_G^{\mathbb{C}} \|F_X\|$ and $\|G_X\|_{cb} \le k_G^{\mathbb{C}} \|G_X\|$):
    `littleGrothendieckConst`, `cbNorm_opF_le`, `cbNorm_opG_le`,
    `sum_norm_sq_smul_le_cbNorm_opF`.
  - Section 3, Theorem  (square matrix-amplification characterizations):
    `complexGrothendieckConst_le_of_forall_square_matrixAmplify_formB`,
    `littleGrothendieckConst_le_of_forall_square_opAmplify_opF`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2301_05005

open ContinuousMultilinearMap (BilinDom)

noncomputable section

/-! ### Definiteness and Zero-Padding Invariance for `formB` and `opF` -/

section ZeroPadding

private def padVec {m m' : ℕ} (a : Fin m → ℂ) (i' : Fin m') : ℂ :=
  if hi : i'.1 < m then a ⟨i'.1, hi⟩ else 0

private lemma padVec_castLE {m m' : ℕ} (hm : m ≤ m') (a : Fin m → ℂ) (i : Fin m) :
    padVec a (Fin.castLE hm i) = a i := by
  simp [padVec, i.isLt]

private lemma norm_padVec_le {m m' : ℕ} (a : Fin m → ℂ) :
    ‖(padVec a : Fin m' → ℂ)‖ ≤ ‖a‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg a)).mpr fun i' ↦ ?_
  by_cases hi : i'.1 < m
  · simp [padVec, hi, norm_le_pi_norm]
  · simp [padVec, hi]

private lemma norm_comp_castLE_le {m m' : ℕ} (hm : m ≤ m') (a' : Fin m' → ℂ) :
    ‖(a' ∘ Fin.castLE hm : Fin m → ℂ)‖ ≤ ‖a'‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg a')).mpr fun i ↦ norm_le_pi_norm a' (Fin.castLE hm i)

private lemma padVec_sum_castLE {β : Type*} [AddCommMonoid β] {m m' : ℕ} (hm : m ≤ m')
    (f : Fin m' → β) (hf : ∀ i' : Fin m', ¬ i'.1 < m → f i' = 0) :
    ∑ i' : Fin m', f i' = ∑ i : Fin m, f (Fin.castLE hm i) := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map (Fin.castLEEmb hm))) ?_,
    Finset.sum_map]
  · rfl
  · intro i' _ hi'
    exact hf i' fun hlt ↦
      hi' (Finset.mem_map.mpr ⟨⟨i'.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)

private lemma formB_padMatrix_pair {m m' n n' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    (X : Matrix (Fin m) (Fin n) ℂ) (a' : Fin m' → ℂ) (b' : Fin n' → ℂ) :
    formB (OperatorSpace.padMatrix hm hn X) (BilinDom.pair a' b') =
      formB X (BilinDom.pair (a' ∘ Fin.castLE hm) (b' ∘ Fin.castLE hn)) := by
  rw [formB_pair, formB_pair]
  rw [padVec_sum_castLE hm _ fun i' hi ↦
    Finset.sum_eq_zero fun j' _ ↦ by rw [OperatorSpace.padMatrix_apply]; simp [hi]]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [padVec_sum_castLE hn _ fun j' hj ↦ by
    rw [OperatorSpace.padMatrix_apply]; simp [i.isLt, hj]]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [OperatorSpace.padMatrix_castLE_castLE, Function.comp_apply]

private lemma formB_padMatrix_padVec {m m' n n' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    (X : Matrix (Fin m) (Fin n) ℂ) (a : Fin m → ℂ) (b : Fin n → ℂ) :
    formB (OperatorSpace.padMatrix hm hn X)
        (BilinDom.pair (padVec a : Fin m' → ℂ) (padVec b : Fin n' → ℂ)) =
      formB X (BilinDom.pair a b) := by
  rw [formB_padMatrix_pair]
  congr 1
  ext r
  fin_cases r <;> funext k <;> simp [padVec_castLE]

/-- Upper-left zero-padding preserves `‖formB X‖`. -/
@[simp] lemma norm_formB_padMatrix {m m' n n' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    (X : Matrix (Fin m) (Fin n) ℂ) :
    ‖formB (OperatorSpace.padMatrix hm hn X)‖ = ‖formB X‖ := by
  let X' := OperatorSpace.padMatrix hm hn X
  refine le_antisymm ?_ ?_
  · refine (formB X').opNorm_le_bound (norm_nonneg (formB X)) fun v' ↦ ?_
    obtain ⟨a', b', rfl⟩ : ∃ (a' : Fin m' → ℂ) (b' : Fin n' → ℂ), v' = BilinDom.pair a' b' :=
      ⟨v' 0, v' 1, (BilinDom.pair_eta v').symm⟩
    rw [formB_padMatrix_pair, Fin.prod_univ_two, BilinDom.pair_zero, BilinDom.pair_one]
    have hle := (formB X).le_opNorm
      (BilinDom.pair (a' ∘ Fin.castLE hm) (b' ∘ Fin.castLE hn))
    rw [Fin.prod_univ_two, BilinDom.pair_zero, BilinDom.pair_one] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (norm_comp_castLE_le hm _) (norm_comp_castLE_le hn _)
        (norm_nonneg _) (norm_nonneg _))
      (norm_nonneg _))
  · refine (formB X).opNorm_le_bound (norm_nonneg (formB X')) fun v ↦ ?_
    obtain ⟨a, b, rfl⟩ : ∃ (a : Fin m → ℂ) (b : Fin n → ℂ), v = BilinDom.pair a b :=
      ⟨v 0, v 1, (BilinDom.pair_eta v).symm⟩
    rw [← formB_padMatrix_padVec hm hn X a b,
      Fin.prod_univ_two, BilinDom.pair_zero, BilinDom.pair_one]
    have hle := (formB X').le_opNorm
      (BilinDom.pair (padVec a : Fin m' → ℂ) (padVec b : Fin n' → ℂ))
    rw [Fin.prod_univ_two, BilinDom.pair_zero, BilinDom.pair_one] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (norm_padVec_le a) (norm_padVec_le b)
        (norm_nonneg _) (norm_nonneg _))
      (norm_nonneg _))

private lemma opMatrix_norm_map_comp_castLE_le {m m' k : ℕ} (hm : m ≤ m')
    (A' : OpMatrix ℂ k k (Fin m' → ℂ)) :
    ‖OpMatrix.ofMatrix (𝕜 := ℂ) (A'.toMatrix.map fun f ↦ f ∘ Fin.castLE hm)‖ ≤ ‖A'‖ := by
  rw [OpMatrix.norm_def, OpMatrix.norm_def, OpMatrix.toMatrix_ofMatrix,
    Pi.matrixNorm_apply, Pi.matrixNorm_apply, NNReal.coe_le_coe]
  refine Finset.sup_le fun i _ ↦ ?_
  have heq :
      ((A'.toMatrix.map fun f ↦ f ∘ Fin.castLE hm).map fun f ↦ f i) =
        (A'.toMatrix.map fun f ↦ f (Fin.castLE hm i)) := by
    ext p q
    rfl
  rw [heq]
  exact Finset.le_sup (f := fun i' : Fin m' ↦
    OperatorSpace.nnMatrixNorm ℂ k k (A'.toMatrix.map fun f ↦ f i')) (Finset.mem_univ _)

private lemma opMatrix_norm_map_padVec_le {m m' k : ℕ} (_hm : m ≤ m')
    (A : OpMatrix ℂ k k (Fin m → ℂ)) :
    ‖OpMatrix.ofMatrix (𝕜 := ℂ) (A.toMatrix.map fun f ↦ (padVec f : Fin m' → ℂ))‖ ≤ ‖A‖ := by
  rw [OpMatrix.norm_def, OpMatrix.norm_def, OpMatrix.toMatrix_ofMatrix,
    Pi.matrixNorm_apply, Pi.matrixNorm_apply, NNReal.coe_le_coe]
  refine Finset.sup_le fun i' _ ↦ ?_
  by_cases hi : i'.1 < m
  · have heq :
        ((A.toMatrix.map fun f ↦ (padVec f : Fin m' → ℂ)).map fun f ↦ f i') =
          (A.toMatrix.map fun f ↦ f ⟨i'.1, hi⟩) := by
      ext p q
      simp [padVec, hi]
    rw [heq]
    exact Finset.le_sup (f := fun i : Fin m ↦
      OperatorSpace.nnMatrixNorm ℂ k k (A.toMatrix.map fun f ↦ f i)) (Finset.mem_univ _)
  · have heq :
        ((A.toMatrix.map fun f ↦ (padVec f : Fin m' → ℂ)).map fun f ↦ f i') = 0 := by
      ext p q
      simp [padVec, hi]
    rw [← NNReal.coe_le_coe, OperatorSpace.coe_nnMatrixNorm, heq,
      OperatorSpace.matrixNorm_zero]
    exact NNReal.coe_nonneg _

/-- Upper-left zero-padding preserves `‖(formB X).matrixAmplify k‖` for every `k : ℕ`. -/
@[simp] lemma norm_matrixAmplify_formB_padMatrix {m m' n n' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    (X : Matrix (Fin m) (Fin n) ℂ) (k : ℕ) :
    ‖(formB (OperatorSpace.padMatrix hm hn X)).matrixAmplify k‖ =
      ‖(formB X).matrixAmplify k‖ := by
  let X' := OperatorSpace.padMatrix hm hn X
  refine le_antisymm ?_ ?_
  · refine ((formB X').matrixAmplify k).opNorm_le_bound (norm_nonneg _) fun V' ↦ ?_
    let A' : OpMatrix ℂ k k (Fin m' → ℂ) := V' 0
    let B' : OpMatrix ℂ k k (Fin n' → ℂ) := V' 1
    let A : OpMatrix ℂ k k (Fin m → ℂ) :=
      OpMatrix.ofMatrix (A'.toMatrix.map fun f ↦ f ∘ Fin.castLE hm)
    let B : OpMatrix ℂ k k (Fin n → ℂ) :=
      OpMatrix.ofMatrix (B'.toMatrix.map fun f ↦ f ∘ Fin.castLE hn)
    have hV' : V' = BilinDom.pairOpMatrix ℂ k A' B' := by
      funext r
      fin_cases r <;> rfl
    have hmat :
        (formB X').matrixAmplify k (BilinDom.pairOpMatrix ℂ k A' B') =
          (formB X).matrixAmplify k (BilinDom.pairOpMatrix ℂ k A B) := by
      apply OpMatrix.ext
      ext p q
      rw [ContinuousMultilinearMap.matrixAmplify_two_apply,
        ContinuousMultilinearMap.matrixAmplify_two_apply]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      exact formB_padMatrix_pair hm hn X _ _
    rw [hV', hmat, Fin.prod_univ_two, BilinDom.pairOpMatrix_zero, BilinDom.pairOpMatrix_one]
    have hle := ((formB X).matrixAmplify k).le_opNorm (BilinDom.pairOpMatrix ℂ k A B)
    rw [Fin.prod_univ_two, BilinDom.pairOpMatrix_zero, BilinDom.pairOpMatrix_one] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (opMatrix_norm_map_comp_castLE_le hm A')
        (opMatrix_norm_map_comp_castLE_le hn B') (norm_nonneg _) (norm_nonneg _))
      (norm_nonneg _))
  · refine ((formB X).matrixAmplify k).opNorm_le_bound (norm_nonneg _) fun V ↦ ?_
    let A : OpMatrix ℂ k k (Fin m → ℂ) := V 0
    let B : OpMatrix ℂ k k (Fin n → ℂ) := V 1
    let A' : OpMatrix ℂ k k (Fin m' → ℂ) :=
      OpMatrix.ofMatrix (A.toMatrix.map fun f ↦ (padVec f : Fin m' → ℂ))
    let B' : OpMatrix ℂ k k (Fin n' → ℂ) :=
      OpMatrix.ofMatrix (B.toMatrix.map fun f ↦ (padVec f : Fin n' → ℂ))
    have hV : V = BilinDom.pairOpMatrix ℂ k A B := by
      funext r
      fin_cases r <;> rfl
    have hmat :
        (formB X).matrixAmplify k (BilinDom.pairOpMatrix ℂ k A B) =
          (formB X').matrixAmplify k (BilinDom.pairOpMatrix ℂ k A' B') := by
      apply OpMatrix.ext
      ext p q
      rw [ContinuousMultilinearMap.matrixAmplify_two_apply,
        ContinuousMultilinearMap.matrixAmplify_two_apply]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      exact (formB_padMatrix_padVec hm hn X _ _).symm
    rw [hV, hmat, Fin.prod_univ_two, BilinDom.pairOpMatrix_zero, BilinDom.pairOpMatrix_one]
    have hle := ((formB X').matrixAmplify k).le_opNorm (BilinDom.pairOpMatrix ℂ k A' B')
    rw [Fin.prod_univ_two, BilinDom.pairOpMatrix_zero, BilinDom.pairOpMatrix_one] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (opMatrix_norm_map_padVec_le hm A)
        (opMatrix_norm_map_padVec_le hn B) (norm_nonneg _) (norm_nonneg _))
      (norm_nonneg _))

/-- Upper-left zero-padding preserves `(formB X).cbNorm`. -/
@[simp] lemma cbNorm_formB_padMatrix {m m' n n' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    (X : Matrix (Fin m) (Fin n) ℂ) :
    (formB (OperatorSpace.padMatrix hm hn X)).cbNorm = (formB X).cbNorm := by
  rw [ContinuousMultilinearMap.cbNorm_eq_sSup (isCompletelyBounded_formB _),
    ContinuousMultilinearMap.cbNorm_eq_sSup (isCompletelyBounded_formB X)]
  congr 1
  ext r
  simp [norm_matrixAmplify_formB_padMatrix]

private lemma norm_opF_padMatrix_apply {m m' n n' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    (X : Matrix (Fin m) (Fin n) ℂ) (a' : Fin n' → ℂ) :
    ‖opF (OperatorSpace.padMatrix hm hn X) a'‖ = ‖opF X (a' ∘ Fin.castLE hn)‖ := by
  rw [norm_opF_apply, norm_opF_apply]
  congr 1
  rw [padVec_sum_castLE hm _ fun i' hi ↦ by
    have hz : (∑ j' : Fin n', OperatorSpace.padMatrix hm hn X i' j' * a' j') = 0 :=
      Finset.sum_eq_zero fun j' _ ↦ by rw [OperatorSpace.padMatrix_apply]; simp [hi]
    simp [hz]]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 2
  rw [padVec_sum_castLE hn _ fun j' hj ↦ by
    rw [OperatorSpace.padMatrix_apply]; simp [i.isLt, hj]]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [OperatorSpace.padMatrix_castLE_castLE, Function.comp_apply]

/-- Upper-left zero-padding preserves `‖opF X‖`. -/
@[simp] lemma norm_opF_padMatrix {m m' n n' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    (X : Matrix (Fin m) (Fin n) ℂ) :
    ‖opF (OperatorSpace.padMatrix hm hn X)‖ = ‖opF X‖ := by
  let X' := OperatorSpace.padMatrix hm hn X
  refine le_antisymm ?_ ?_
  · refine (opF X').opNorm_le_bound (norm_nonneg (opF X)) fun a' ↦ ?_
    rw [norm_opF_padMatrix_apply]
    exact ((opF X).le_opNorm (a' ∘ Fin.castLE hn)).trans
      (mul_le_mul_of_nonneg_left (norm_comp_castLE_le hn a') (norm_nonneg _))
  · refine (opF X).opNorm_le_bound (norm_nonneg (opF X')) fun a ↦ ?_
    have hcomp' : ((padVec a : Fin n' → ℂ) ∘ Fin.castLE hn) = a := by
      funext j
      exact padVec_castLE hn a j
    have ha' := norm_opF_padMatrix_apply hm hn X (padVec a : Fin n' → ℂ)
    rw [hcomp'] at ha'
    rw [← ha']
    exact ((opF X').le_opNorm (padVec a)).trans
      (mul_le_mul_of_nonneg_left (norm_padVec_le a) (norm_nonneg _))

private lemma norm_blockCLM_opF_padMatrix_vec {m m' n n' k : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    (X : Matrix (Fin m) (Fin n) ℂ) (A' : OpMatrix ℂ k k (Fin n' → ℂ))
    (z : PiLp 2 fun _ : Fin k ↦ EuclideanSpace ℂ (Fin 1)) :
    let X' := OperatorSpace.padMatrix hm hn X
    let A : OpMatrix ℂ k k (Fin n → ℂ) :=
      OpMatrix.ofMatrix (A'.toMatrix.map fun f ↦ f ∘ Fin.castLE hn)
    ‖ContinuousLinearMap.blockCLM (A'.toMatrix.map (opF X')) z‖ =
      ‖ContinuousLinearMap.blockCLM (A.toMatrix.map (opF X)) z‖ := by
  intro X' A
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [ContinuousLinearMap.blockCLM_apply, ContinuousLinearMap.blockCLM_apply,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  rw [padVec_sum_castLE hm _ fun i' hi ↦ ?_]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine congrArg (fun c : ℂ ↦ ‖c‖ ^ 2) ?_
    simp only [WithLp.ofLp_sum, Finset.sum_apply, Matrix.map_apply, opF_apply, rectCLM_apply,
      Matrix.of_apply, A, OpMatrix.toMatrix_ofMatrix, Fin.sum_univ_one]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    refine congrArg (· * (z.ofLp q).ofLp 0) ?_
    rw [padVec_sum_castLE hn _ fun j' hj ↦ by
      simp [X', OperatorSpace.padMatrix_apply, i.isLt, hj]]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [X', OperatorSpace.padMatrix_castLE_castLE]
  · simp only [WithLp.ofLp_sum, Finset.sum_apply, Matrix.map_apply, opF_apply, rectCLM_apply,
      Matrix.of_apply, Fin.sum_univ_one]
    have hzero :
        (∑ q : Fin k, (∑ j' : Fin n', X' i' j' * A'.toMatrix p q j') * (z.ofLp q).ofLp 0) = 0 := by
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      have hzsum : ∑ j' : Fin n', X' i' j' * A'.toMatrix p q j' = 0 :=
        Finset.sum_eq_zero fun j' _ ↦ by simp [X', OperatorSpace.padMatrix_apply, hi]
      rw [hzsum, zero_mul]
    simp [hzero]

private lemma norm_blockCLM_opF_padMatrix {m m' n n' k : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    (X : Matrix (Fin m) (Fin n) ℂ) (A' : OpMatrix ℂ k k (Fin n' → ℂ)) :
    let X' := OperatorSpace.padMatrix hm hn X
    let A : OpMatrix ℂ k k (Fin n → ℂ) :=
      OpMatrix.ofMatrix (A'.toMatrix.map fun f ↦ f ∘ Fin.castLE hn)
    ‖(opF X').opAmplify k k A'‖ = ‖(opF X).opAmplify k k A‖ := by
  intro X' A
  rw [OpMatrix.norm_def, OpMatrix.norm_def, ContinuousLinearMap.toMatrix_opAmplify,
    ContinuousLinearMap.toMatrix_opAmplify, ContinuousLinearMap.matrixNorm_apply,
    ContinuousLinearMap.matrixNorm_apply]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z ↦ ?_
    rw [norm_blockCLM_opF_padMatrix_vec hm hn X A' z]
    exact (ContinuousLinearMap.blockCLM (A.toMatrix.map (opF X))).le_opNorm z
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z ↦ ?_
    rw [← norm_blockCLM_opF_padMatrix_vec hm hn X A' z]
    exact (ContinuousLinearMap.blockCLM (A'.toMatrix.map (opF X'))).le_opNorm z

/-- Upper-left zero-padding preserves `‖(opF X).opAmplify k k‖` for every `k : ℕ`. -/
@[simp] lemma norm_opAmplify_opF_padMatrix {m m' n n' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    (X : Matrix (Fin m) (Fin n) ℂ) (k : ℕ) :
    ‖(opF (OperatorSpace.padMatrix hm hn X)).opAmplify k k‖ = ‖(opF X).opAmplify k k‖ := by
  let X' := OperatorSpace.padMatrix hm hn X
  refine le_antisymm ?_ ?_
  · refine ((opF X').opAmplify k k).opNorm_le_bound (norm_nonneg _) fun A' ↦ ?_
    let A : OpMatrix ℂ k k (Fin n → ℂ) :=
      OpMatrix.ofMatrix (A'.toMatrix.map fun f ↦ f ∘ Fin.castLE hn)
    rw [norm_blockCLM_opF_padMatrix hm hn X A']
    exact (((opF X).opAmplify k k).le_opNorm A).trans
      (mul_le_mul_of_nonneg_left (opMatrix_norm_map_comp_castLE_le hn A') (norm_nonneg _))
  · refine ((opF X).opAmplify k k).opNorm_le_bound (norm_nonneg _) fun A ↦ ?_
    let A' : OpMatrix ℂ k k (Fin n' → ℂ) :=
      OpMatrix.ofMatrix (A.toMatrix.map fun f ↦ (padVec f : Fin n' → ℂ))
    have hA_eq :
        OpMatrix.ofMatrix (𝕜 := ℂ) (A'.toMatrix.map fun f ↦ f ∘ Fin.castLE hn) = A := by
      apply OpMatrix.ext
      ext p q j
      simp [A', padVec_castLE]
    have hblock := norm_blockCLM_opF_padMatrix hm hn X A'
    change ‖(opF X').opAmplify k k A'‖ = _ at hblock
    rw [hA_eq] at hblock
    rw [← hblock]
    exact (((opF X').opAmplify k k).le_opNorm A').trans
      (mul_le_mul_of_nonneg_left (opMatrix_norm_map_padVec_le hn A) (norm_nonneg _))

/-- Upper-left zero-padding preserves `(opF X).cbNorm`. -/
@[simp] lemma cbNorm_opF_padMatrix {m m' n n' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    (X : Matrix (Fin m) (Fin n) ℂ) :
    (opF (OperatorSpace.padMatrix hm hn X)).cbNorm = (opF X).cbNorm := by
  rw [ContinuousLinearMap.cbNorm_eq_sSup (isCompletelyBounded_opF _),
    ContinuousLinearMap.cbNorm_eq_sSup (isCompletelyBounded_opF X)]
  congr 1
  ext r
  simp [norm_opAmplify_opF_padMatrix]

/-- Definiteness of `‖formB X‖`: `‖formB X‖ = 0` iff `X = 0`. -/
lemma norm_formB_eq_zero_iff {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) :
    ‖formB X‖ = 0 ↔ X = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext i j
    let a : Fin m → ℂ := Pi.single i 1
    let b : Fin n → ℂ := Pi.single j 1
    have ha : ‖a‖ ≤ 1 := by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun r ↦ ?_
      by_cases hr : r = i <;> simp [a, hr]
    have hb : ‖b‖ ≤ 1 := by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun s ↦ ?_
      by_cases hs : s = j <;> simp [b, hs]
    have heval : formB X (BilinDom.pair a b) = X i j := by
      rw [formB_pair, Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp [a, b]
        · intro s _ hs; simp [b, hs]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      · intro r _ hr
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        simp [a, hr]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hle := (formB X).le_opNorm (BilinDom.pair a b)
    rw [heval, h, Fin.prod_univ_two, BilinDom.pair_zero, BilinDom.pair_one, zero_mul] at hle
    exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  · subst h
    have h0 : formB (0 : Matrix (Fin m) (Fin n) ℂ) = 0 := by
      ext v
      obtain ⟨a, b, rfl⟩ : ∃ (a : Fin m → ℂ) (b : Fin n → ℂ), v = BilinDom.pair a b :=
        ⟨v 0, v 1, (BilinDom.pair_eta v).symm⟩
      simp [formB_pair]
    rw [h0, norm_zero]

/-- Definiteness of `‖opF X‖`: `‖opF X‖ = 0` iff `X = 0`. -/
lemma norm_opF_eq_zero_iff {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) :
    ‖opF X‖ = 0 ↔ X = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext i j
    let a : Fin n → ℂ := Pi.single j 1
    have ha : ‖a‖ ≤ 1 := by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun s ↦ ?_
      by_cases hs : s = j <;> simp [a, hs]
    have hnorm_le : ‖opF X a‖ ≤ 0 := by
      have hle := (opF X).le_opNorm a
      rwa [h, zero_mul] at hle
    have hsq_le : ‖opF X a‖ ^ 2 ≤ 0 := by
      have hz : ‖opF X a‖ = 0 := le_antisymm hnorm_le (norm_nonneg _)
      rw [hz, zero_pow two_ne_zero]
    rw [norm_opF_apply, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq_le
    have hi_le : ‖∑ s : Fin n, X i s * a s‖ ^ 2 ≤ 0 :=
      (Finset.single_le_sum (fun r _ ↦ sq_nonneg ‖∑ s : Fin n, X r s * a s‖)
        (Finset.mem_univ i)).trans hsq_le
    have hsum : ∑ s : Fin n, X i s * a s = X i j := by
      rw [Finset.sum_eq_single j]
      · simp [a]
      · intro s _ hs; simp [a, hs]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hsum] at hi_le
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hi_le (sq_nonneg _)))
  · subst h
    have h0 : opF (0 : Matrix (Fin m) (Fin n) ℂ) = 0 := by
      ext a ξ i
      simp
    rw [h0, norm_zero]

end ZeroPadding

/-! ### Complex Grothendieck Constant `complexGrothendieckConst` -/

section ComplexGrothendieck

/-- Admissible constants `c ≥ 0` for Grothendieck's inequality on `formB X` over all finite
complex Euclidean spaces `EuclideanSpace ℂ (Fin d)`. -/
def grothendieckConstSet : Set ℝ :=
  { c : ℝ | 0 ≤ c ∧ ∀ (m n d : ℕ) (X : Matrix (Fin m) (Fin n) ℂ)
    (u : Fin m → EuclideanSpace ℂ (Fin d)) (v : Fin n → EuclideanSpace ℂ (Fin d)),
    (∀ i, ‖u i‖ ≤ 1) → (∀ j, ‖v j‖ ≤ 1) →
    ‖∑ i : Fin m, ∑ j : Fin n, X i j * ⟪u i, v j⟫_ℂ‖ ≤ c * ‖formB X‖ }

/-- Definitional unfolding of `grothendieckConstSet`. -/
lemma grothendieckConstSet_def :
    grothendieckConstSet =
      { c : ℝ | 0 ≤ c ∧ ∀ (m n d : ℕ) (X : Matrix (Fin m) (Fin n) ℂ)
        (u : Fin m → EuclideanSpace ℂ (Fin d)) (v : Fin n → EuclideanSpace ℂ (Fin d)),
        (∀ i, ‖u i‖ ≤ 1) → (∀ j, ‖v j‖ ≤ 1) →
        ‖∑ i : Fin m, ∑ j : Fin n, X i j * ⟪u i, v j⟫_ℂ‖ ≤ c * ‖formB X‖ } := rfl

/-- The complex Grothendieck constant $K_G^{\mathbb{C}}$, defined as the sharp infimum of all
constants in `grothendieckConstSet`. -/
def complexGrothendieckConst : ℝ := sInf grothendieckConstSet

/-- Definitional unfolding of `complexGrothendieckConst`. -/
lemma complexGrothendieckConst_def :
    complexGrothendieckConst = sInf grothendieckConstSet := rfl

private lemma sixteen_mem_grothendieckConstSet : (16 : ℝ) ∈ grothendieckConstSet := by
  refine ⟨by norm_num, fun m n d X u v hu hv ↦ ?_⟩
  refine Matrix.norm_sum_sum_mul_inner_le_sixteen_mul X (fun s t hs ht ↦ ?_) hu hv
  have hs_norm : ‖s‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr hs
  have ht_norm : ‖t‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr ht
  have heq : (∑ i : Fin m, ∑ j : Fin n, X i j * s i * t j) = formB X (BilinDom.pair s t) :=
    (formB_pair X s t).symm
  rw [heq]
  have hle := (formB X).le_opNorm (BilinDom.pair s t)
  rw [Fin.prod_univ_two, BilinDom.pair_zero, BilinDom.pair_one] at hle
  have hprod : ‖s‖ * ‖t‖ ≤ 1 :=
    (mul_le_mul hs_norm ht_norm (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  exact hle.trans (mul_le_of_le_one_right (norm_nonneg _) hprod)

private lemma one_le_mem_grothendieckConstSet {c : ℝ} (hc : c ∈ grothendieckConstSet) :
    1 ≤ c := by
  let X : Matrix (Fin 1) (Fin 1) ℂ := 1
  let u : Fin 1 → EuclideanSpace ℂ (Fin 1) := fun _ ↦ PiLp.single 2 0 1
  let v : Fin 1 → EuclideanSpace ℂ (Fin 1) := fun _ ↦ PiLp.single 2 0 1
  have hu : ∀ i, ‖u i‖ ≤ 1 := fun _ ↦ by simp [u]
  have hv : ∀ j, ‖v j‖ ≤ 1 := fun _ ↦ by simp [v]
  have hB : ‖formB X‖ ≤ 1 := by
    refine (formB X).opNorm_le_bound zero_le_one fun w ↦ ?_
    obtain ⟨a, b, rfl⟩ : ∃ (a : Fin 1 → ℂ) (b : Fin 1 → ℂ), w = BilinDom.pair a b :=
      ⟨w 0, w 1, (BilinDom.pair_eta w).symm⟩
    rw [one_mul, formB_pair, Fin.prod_univ_two, BilinDom.pair_zero, BilinDom.pair_one,
      Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [X, Matrix.one_apply_eq, one_mul, norm_mul]
    exact mul_le_mul (norm_le_pi_norm a 0) (norm_le_pi_norm b 0)
      (norm_nonneg _) (norm_nonneg _)
  have hmem := hc.2 1 1 1 X u v hu hv
  have hsum : (∑ i : Fin 1, ∑ j : Fin 1, X i j * ⟪u i, v j⟫_ℂ) = 1 := by
    simp [X, u, v]
  rw [hsum, norm_one] at hmem
  calc
    (1 : ℝ) ≤ c * ‖formB X‖ := hmem
    _ ≤ c * 1 := mul_le_mul_of_nonneg_left hB hc.1
    _ = c := mul_one c

private lemma grothendieckConstSet_bddBelow : BddBelow grothendieckConstSet :=
  ⟨1, fun _ hc ↦ one_le_mem_grothendieckConstSet hc⟩

private lemma grothendieckConstSet_nonempty : grothendieckConstSet.Nonempty :=
  ⟨16, sixteen_mem_grothendieckConstSet⟩

/-- Attainment: `complexGrothendieckConst` itself belongs to `grothendieckConstSet`. -/
lemma complexGrothendieckConst_mem : complexGrothendieckConst ∈ grothendieckConstSet := by
  have h1 : 1 ≤ complexGrothendieckConst :=
    le_csInf grothendieckConstSet_nonempty fun _ hc ↦ one_le_mem_grothendieckConstSet hc
  refine ⟨zero_le_one.trans h1, fun m n d X u v hu hv ↦ ?_⟩
  by_cases hX0 : ‖formB X‖ = 0
  · have hX : X = 0 := (norm_formB_eq_zero_iff X).mp hX0
    subst hX
    simp [hX0]
  · have hpos : 0 < ‖formB X‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hX0)
    have hdiv : ‖∑ i : Fin m, ∑ j : Fin n, X i j * ⟪u i, v j⟫_ℂ‖ / ‖formB X‖ ≤
        complexGrothendieckConst := by
      refine le_csInf grothendieckConstSet_nonempty fun c hc ↦ ?_
      exact (div_le_iff₀ hpos).mpr (hc.2 m n d X u v hu hv)
    exact (div_le_iff₀ hpos).mp hdiv

/-- Lower bound $1 \le K_G^{\mathbb{C}}$. -/
lemma one_le_complexGrothendieckConst : 1 ≤ complexGrothendieckConst :=
  one_le_mem_grothendieckConstSet complexGrothendieckConst_mem

/-- Nonnegativity $0 \le K_G^{\mathbb{C}}$. -/
lemma complexGrothendieckConst_nonneg : 0 ≤ complexGrothendieckConst :=
  zero_le_one.trans one_le_complexGrothendieckConst

/-- Positivity $0 < K_G^{\mathbb{C}}$. -/
lemma complexGrothendieckConst_pos : 0 < complexGrothendieckConst :=
  zero_lt_one.trans_le one_le_complexGrothendieckConst

/-- Upper bound $K_G^{\mathbb{C}} \le 16$. -/
lemma complexGrothendieckConst_le_sixteen : complexGrothendieckConst ≤ 16 :=
  csInf_le grothendieckConstSet_bddBelow sixteen_mem_grothendieckConstSet

/-- **Complex Grothendieck inequality** in any complex inner product space `E`: for families
`u : Fin m → E`, `v : Fin n → E` with `‖u i‖ ≤ 1`, `‖v j‖ ≤ 1`,
`‖∑ i j, X i j * ⟪u i, v j⟫_ℂ‖ ≤ complexGrothendieckConst * ‖formB X‖`. -/
theorem norm_sum_sum_mul_inner_le_complexGrothendieckConst {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {m n : ℕ}
    (X : Matrix (Fin m) (Fin n) ℂ) (u : Fin m → E) (v : Fin n → E)
    (hu : ∀ i, ‖u i‖ ≤ 1) (hv : ∀ j, ‖v j‖ ≤ 1) :
    ‖∑ i : Fin m, ∑ j : Fin n, X i j * ⟪u i, v j⟫_ℂ‖ ≤
      complexGrothendieckConst * ‖formB X‖ := by
  let S : Submodule ℂ E := Submodule.span ℂ (Set.range u ∪ Set.range v)
  have hfin : FiniteDimensional ℂ S :=
    FiniteDimensional.span_of_finite ℂ ((Set.finite_range u).union (Set.finite_range v))
  let b := stdOrthonormalBasis ℂ S
  let d : ℕ := Module.finrank ℂ S
  let u' : Fin m → EuclideanSpace ℂ (Fin d) := fun i ↦
    b.repr ⟨u i, Submodule.subset_span (Set.mem_union_left _ ⟨i, rfl⟩)⟩
  let v' : Fin n → EuclideanSpace ℂ (Fin d) := fun j ↦
    b.repr ⟨v j, Submodule.subset_span (Set.mem_union_right _ ⟨j, rfl⟩)⟩
  have hinner (i : Fin m) (j : Fin n) : ⟪u' i, v' j⟫_ℂ = ⟪u i, v j⟫_ℂ := by
    simp [u', v']
  have hu' (i : Fin m) : ‖u' i‖ ≤ 1 := by
    simpa [u', b.repr.norm_map] using hu i
  have hv' (j : Fin n) : ‖v' j‖ ≤ 1 := by
    simpa [v', b.repr.norm_map] using hv j
  simp_rw [← hinner]
  exact complexGrothendieckConst_mem.2 m n d X u' v' hu' hv'

/-- Scaled **complex Grothendieck inequality** in any complex inner product space `E`: for families
with `‖u i‖ ≤ R`, `‖v j‖ ≤ S` (`0 ≤ R`, `0 ≤ S`),
`‖∑ i j, X i j * ⟪u i, v j⟫_ℂ‖ ≤ complexGrothendieckConst * ‖formB X‖ * R * S`. -/
theorem norm_sum_sum_mul_inner_le_complexGrothendieckConst_mul {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {m n : ℕ}
    (X : Matrix (Fin m) (Fin n) ℂ) (u : Fin m → E) (v : Fin n → E)
    {R S : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S) (hu : ∀ i, ‖u i‖ ≤ R) (hv : ∀ j, ‖v j‖ ≤ S) :
    ‖∑ i : Fin m, ∑ j : Fin n, X i j * ⟪u i, v j⟫_ℂ‖ ≤
      complexGrothendieckConst * ‖formB X‖ * R * S := by
  rcases hR.eq_or_lt with rfl | hR_pos
  · have hu0 : ∀ i, u i = 0 := fun i ↦ norm_eq_zero.mp (le_antisymm (hu i) (norm_nonneg _))
    simp [hu0]
  rcases hS.eq_or_lt with rfl | hS_pos
  · have hv0 : ∀ j, v j = 0 := fun j ↦ norm_eq_zero.mp (le_antisymm (hv j) (norm_nonneg _))
    simp [hv0]
  have hu1 (i : Fin m) : ‖R⁻¹ • u i‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos)]
    exact inv_mul_le_one_of_le₀ (hu i) hR_pos.le
  have hv1 (j : Fin n) : ‖S⁻¹ • v j‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hS_pos)]
    exact inv_mul_le_one_of_le₀ (hv j) hS_pos.le
  have key := norm_sum_sum_mul_inner_le_complexGrothendieckConst X
    (fun i ↦ R⁻¹ • u i) (fun j ↦ S⁻¹ • v j) hu1 hv1
  have hterm (i : Fin m) (j : Fin n) :
      X i j * ⟪R⁻¹ • u i, S⁻¹ • v j⟫_ℂ =
        (((R * S)⁻¹ : ℝ) : ℂ) * (X i j * ⟪u i, v j⟫_ℂ) := by
    rw [← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal]
    push_cast
    ring
  have hsum :
      (∑ i : Fin m, ∑ j : Fin n, X i j * ⟪R⁻¹ • u i, S⁻¹ • v j⟫_ℂ) =
        ((R * S)⁻¹ : ℝ) • ∑ i : Fin m, ∑ j : Fin n, X i j * ⟪u i, v j⟫_ℂ := by
    simp_rw [hterm, ← Finset.mul_sum, Complex.real_smul]
  rw [hsum, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (mul_pos hR_pos hS_pos))] at key
  have hmul := (inv_mul_le_iff₀ (mul_pos hR_pos hS_pos)).mp key
  linarith [hmul, show (R * S) * (complexGrothendieckConst * ‖formB X‖) =
    complexGrothendieckConst * ‖formB X‖ * R * S by ring]

/-- Inner-product sums on `EuclideanSpace ℂ (Fin d)` are bounded by `‖(formB X).matrixAmplify d‖`.
-/
theorem norm_sum_sum_mul_inner_le_matrixAmplify_formB {m n d : ℕ}
    (X : Matrix (Fin m) (Fin n) ℂ) (u : Fin m → EuclideanSpace ℂ (Fin d))
    (v : Fin n → EuclideanSpace ℂ (Fin d)) (hu : ∀ i, ‖u i‖ ≤ 1) (hv : ∀ j, ‖v j‖ ≤ 1) :
    ‖∑ i : Fin m, ∑ j : Fin n, X i j * ⟪u i, v j⟫_ℂ‖ ≤ ‖(formB X).matrixAmplify d‖ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  · let p0 : Fin d := ⟨0, hd⟩
    let A : OpMatrix ℂ d d (Fin m → ℂ) :=
      OpMatrix.ofMatrix (Matrix.of fun p s i ↦ if p = p0 then star ((u i).ofLp s) else 0)
    let B : OpMatrix ℂ d d (Fin n → ℂ) :=
      OpMatrix.ofMatrix (Matrix.of fun s q j ↦ if q = p0 then (v j).ofLp s else 0)
    have hA_norm : ‖A‖ ≤ 1 := by
      rw [OpMatrix.norm_def, OpMatrix.toMatrix_ofMatrix, Pi.matrixNorm_apply,
        ← NNReal.coe_one, NNReal.coe_le_coe]
      refine Finset.sup_le fun i _ ↦ ?_
      rw [← NNReal.coe_le_coe, OperatorSpace.coe_nnMatrixNorm, OperatorSpace.matrixNorm_self,
        Matrix.l2OpNorm_def, NNReal.coe_one]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
      rw [one_mul]
      let M := ((Matrix.of fun (p s : Fin d) (i' : Fin m) ↦
        if p = p0 then star ((u i').ofLp s) else 0).map fun f ↦ f i)
      have hx : ‖M.toEuclideanLin x‖ = ‖⟪u i, x⟫_ℂ‖ := by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single p0]
        · have heq : (M.toEuclideanLin x).ofLp p0 = ⟪u i, x⟫_ℂ := by
            simp only [M, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
              Matrix.of_apply, ↓reduceIte, PiLp.inner_apply, RCLike.inner_apply,
              ← RCLike.star_def, mul_comm]
          rw [heq]
        · intro p _ hp
          simp [M, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, hp]
        · intro hp0; exact absurd (Finset.mem_univ p0) hp0
      change ‖M.toEuclideanLin x‖ ≤ ‖x‖
      rw [hx]
      exact (norm_inner_le_norm (u i) x).trans
        (mul_le_of_le_one_left (norm_nonneg x) (hu i))
    have hB_norm : ‖B‖ ≤ 1 := by
      rw [OpMatrix.norm_def, OpMatrix.toMatrix_ofMatrix, Pi.matrixNorm_apply,
        ← NNReal.coe_one, NNReal.coe_le_coe]
      refine Finset.sup_le fun j _ ↦ ?_
      rw [← NNReal.coe_le_coe, OperatorSpace.coe_nnMatrixNorm, OperatorSpace.matrixNorm_self,
        Matrix.l2OpNorm_def, NNReal.coe_one]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
      rw [one_mul]
      let N := ((Matrix.of fun (s q : Fin d) (j' : Fin n) ↦
        if q = p0 then (v j').ofLp s else 0).map fun f ↦ f j)
      have hy : ‖N.toEuclideanLin y‖ = ‖y.ofLp p0‖ * ‖v j‖ := by
        refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
        rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hs : (N.toEuclideanLin y).ofLp s = (v j).ofLp s * y.ofLp p0 := by
          simp only [N, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
            Matrix.of_apply]
          rw [Finset.sum_eq_single p0]
          · simp
          · intro q _ hq; simp [hq]
          · intro hp0; exact absurd (Finset.mem_univ p0) hp0
        rw [hs, norm_mul, mul_pow, mul_comm]
      change ‖N.toEuclideanLin y‖ ≤ ‖y‖
      rw [hy]
      exact (mul_le_mul (PiLp.norm_apply_le y p0) (hv j) (norm_nonneg _) (norm_nonneg y)).trans_eq
        (mul_one _)
    have hentry :
        ((formB X).matrixAmplify d (BilinDom.pairOpMatrix ℂ d A B)).toMatrix p0 p0 =
          ∑ i : Fin m, ∑ j : Fin n, X i j * ⟪u i, v j⟫_ℂ := by
      rw [ContinuousMultilinearMap.matrixAmplify_two_apply]
      simp only [A, B, OpMatrix.toMatrix_ofMatrix, Matrix.of_apply, ↓reduceIte, formB_pair]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [PiLp.inner_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [RCLike.inner_apply, ← RCLike.star_def]
      ring
    have h1 := OperatorSpace.norm_entry_le_matrixNorm (𝕜 := ℂ)
      ((formB X).matrixAmplify d (BilinDom.pairOpMatrix ℂ d A B)).toMatrix p0 p0
    rw [hentry, ← OpMatrix.norm_def] at h1
    have h2 := ((formB X).matrixAmplify d).le_opNorm (BilinDom.pairOpMatrix ℂ d A B)
    rw [Fin.prod_univ_two, BilinDom.pairOpMatrix_zero, BilinDom.pairOpMatrix_one] at h2
    have hAB : ‖A‖ * ‖B‖ ≤ 1 :=
      (mul_le_mul hA_norm hB_norm (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    exact h1.trans (h2.trans (mul_le_of_le_one_right (norm_nonneg _) hAB))

/-- Characterization of upper bounds on `complexGrothendieckConst`. -/
lemma le_complexGrothendieckConst_iff {c : ℝ} :
    c ≤ complexGrothendieckConst ↔
      ∀ b ∈ grothendieckConstSet, c ≤ b :=
  le_csInf_iff grothendieckConstSet_bddBelow grothendieckConstSet_nonempty

/-- Any `c ≥ 0` bounding `‖(formB Y).matrixAmplify k‖ ≤ c * ‖formB Y‖` across all square matrices
`Y : Matrix (Fin k) (Fin k) ℂ` satisfies `complexGrothendieckConst ≤ c`. -/
theorem complexGrothendieckConst_le_of_forall_square_matrixAmplify_formB {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ (k : ℕ) (Y : Matrix (Fin k) (Fin k) ℂ),
      ‖(formB Y).matrixAmplify k‖ ≤ c * ‖formB Y‖) :
    complexGrothendieckConst ≤ c := by
  refine csInf_le grothendieckConstSet_bddBelow ⟨hc, fun m n d X u v hu hv ↦ ?_⟩
  let S : Submodule ℂ (EuclideanSpace ℂ (Fin d)) := Submodule.span ℂ (Set.range u ∪ Set.range v)
  have hfin : FiniteDimensional ℂ S :=
    FiniteDimensional.span_of_finite ℂ ((Set.finite_range u).union (Set.finite_range v))
  let t : ℕ := Module.finrank ℂ S
  have ht_le : t ≤ m + n := by
    have h1 := finrank_span_le_card (R := ℂ) (Set.range u ∪ Set.range v)
    have h2 : (Set.range u ∪ Set.range v).toFinset.card ≤
        (Set.range u).toFinset.card + (Set.range v).toFinset.card := by
      rw [Set.toFinset_union]
      exact Finset.card_union_le _ _
    have h3 : (Set.range u).toFinset.card ≤ m := by
      simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin m))) (f := u)
    have h4 : (Set.range v).toFinset.card ≤ n := by
      simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin n))) (f := v)
    exact h1.trans (h2.trans (add_le_add h3 h4))
  let k : ℕ := m + n
  let b := stdOrthonormalBasis ℂ S
  let u' : Fin m → EuclideanSpace ℂ (Fin t) := fun i ↦
    b.repr ⟨u i, Submodule.subset_span (Set.mem_union_left _ ⟨i, rfl⟩)⟩
  let v' : Fin n → EuclideanSpace ℂ (Fin t) := fun j ↦
    b.repr ⟨v j, Submodule.subset_span (Set.mem_union_right _ ⟨j, rfl⟩)⟩
  let embed : EuclideanSpace ℂ (Fin t) → EuclideanSpace ℂ (Fin k) := fun z ↦
    WithLp.toLp 2 fun q : Fin k ↦ if hq : q.1 < t then z.ofLp ⟨q.1, hq⟩ else 0
  have hembed_inner (z₁ z₂ : EuclideanSpace ℂ (Fin t)) :
      ⟪embed z₁, embed z₂⟫_ℂ = ⟪z₁, z₂⟫_ℂ := by
    rw [PiLp.inner_apply, PiLp.inner_apply,
      padVec_sum_castLE ht_le _ fun q hq ↦ by simp [embed, hq]]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [embed, r.isLt]
  have hembed_norm (z : EuclideanSpace ℂ (Fin t)) : ‖embed z‖ = ‖z‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    rw [padVec_sum_castLE (β := ℝ) ht_le _ fun q hq ↦ by simp [embed, hq]]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [embed, r.isLt]
  let Xk : Matrix (Fin k) (Fin k) ℂ :=
    OperatorSpace.padMatrix (Nat.le_add_right m n) (Nat.le_add_left n m) X
  let uk : Fin k → EuclideanSpace ℂ (Fin k) := fun i' ↦
    if hi : i'.1 < m then embed (u' ⟨i'.1, hi⟩) else 0
  let vk : Fin k → EuclideanSpace ℂ (Fin k) := fun j' ↦
    if hj : j'.1 < n then embed (v' ⟨j'.1, hj⟩) else 0
  have huk (i' : Fin k) : ‖uk i'‖ ≤ 1 := by
    by_cases hi : i'.1 < m
    · simpa [uk, hi, hembed_norm, u', b.repr.norm_map] using hu ⟨i'.1, hi⟩
    · simp [uk, hi]
  have hvk (j' : Fin k) : ‖vk j'‖ ≤ 1 := by
    by_cases hj : j'.1 < n
    · simpa [vk, hj, hembed_norm, v', b.repr.norm_map] using hv ⟨j'.1, hj⟩
    · simp [vk, hj]
  have hsum_eq :
      (∑ i : Fin m, ∑ j : Fin n, X i j * ⟪u i, v j⟫_ℂ) =
        ∑ i' : Fin k, ∑ j' : Fin k, Xk i' j' * ⟪uk i', vk j'⟫_ℂ := by
    symm
    rw [padVec_sum_castLE (Nat.le_add_right m n) _ fun i' hi ↦
      Finset.sum_eq_zero fun j' _ ↦ by simp [Xk, OperatorSpace.padMatrix_apply, hi]]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [padVec_sum_castLE (Nat.le_add_left n m) _ fun j' hj ↦ by
      simp [Xk, OperatorSpace.padMatrix_apply, i.isLt, hj]]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hXij : Xk (Fin.castLE (Nat.le_add_right m n) i) (Fin.castLE (Nat.le_add_left n m) j) =
        X i j := OperatorSpace.padMatrix_castLE_castLE _ _ X i j
    have hui : uk (Fin.castLE (Nat.le_add_right m n) i) = embed (u' i) := by
      simp [uk, i.isLt]
    have hvj : vk (Fin.castLE (Nat.le_add_left n m) j) = embed (v' j) := by
      simp [vk, j.isLt]
    rw [hXij, hui, hvj, hembed_inner]
    simp [u', v']
  rw [hsum_eq]
  calc
    ‖∑ i' : Fin k, ∑ j' : Fin k, Xk i' j' * ⟪uk i', vk j'⟫_ℂ‖
        ≤ ‖(formB Xk).matrixAmplify k‖ :=
          norm_sum_sum_mul_inner_le_matrixAmplify_formB Xk uk vk huk hvk
    _ ≤ c * ‖formB Xk‖ := h k Xk
    _ = c * ‖formB X‖ := by rw [norm_formB_padMatrix]

end ComplexGrothendieck

/-! ### Little Grothendieck Constant `littleGrothendieckConst` -/

section LittleGrothendieck

/-- Applying `formB (Xᴴ * X)` gives `‖formB (Xᴴ * X)‖ ≤ ‖opF X‖ ^ 2`. -/
theorem norm_formB_conjTranspose_mul_self_le {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) :
    ‖formB (Xᴴ * X)‖ ≤ ‖opF X‖ ^ 2 := by
  refine (formB (Xᴴ * X)).opNorm_le_bound (sq_nonneg ‖opF X‖) fun v ↦ ?_
  obtain ⟨a, b, rfl⟩ : ∃ (a : Fin n → ℂ) (b : Fin n → ℂ), v = BilinDom.pair a b :=
    ⟨v 0, v 1, (BilinDom.pair_eta v).symm⟩
  rw [Fin.prod_univ_two, BilinDom.pair_zero, BilinDom.pair_one, formB_pair]
  let wa : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 fun i ↦ ∑ j : Fin n, X i j * star (a j)
  let wb : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 fun i ↦ ∑ j : Fin n, X i j * b j
  have hinner : (∑ j : Fin n, ∑ l : Fin n, (Xᴴ * X) j l * a j * b l) = ⟪wa, wb⟫_ℂ := by
    calc
      ∑ j : Fin n, ∑ l : Fin n, (Xᴴ * X) j l * a j * b l
          = ∑ j : Fin n, ∑ l : Fin n, ∑ i : Fin m,
              star (X i j) * X i l * a j * b l := by
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
      _ = ∑ j : Fin n, ∑ i : Fin m, ∑ l : Fin n,
            star (X i j) * X i l * a j * b l := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
      _ = ∑ i : Fin m, ∑ j : Fin n, ∑ l : Fin n,
            star (X i j) * X i l * a j * b l := Finset.sum_comm
      _ = ⟪wa, wb⟫_ℂ := by
          symm
          rw [PiLp.inner_apply]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [wa, wb, RCLike.inner_apply, ← RCLike.star_def, star_sum, star_mul,
            star_star, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          ring
  have hwa : ‖wa‖ ≤ ‖opF X‖ * ‖a‖ := by
    have hnorm : ‖wa‖ = ‖opF X (star a)‖ := by
      rw [norm_opF_apply, EuclideanSpace.norm_eq]
      rfl
    have hstar : ‖star a‖ = ‖a‖ := by
      simp
    rw [hnorm, ← hstar]
    exact (opF X).le_opNorm (star a)
  have hwb : ‖wb‖ ≤ ‖opF X‖ * ‖b‖ := by
    have hnorm : ‖wb‖ = ‖opF X b‖ := by
      rw [norm_opF_apply, EuclideanSpace.norm_eq]
    rw [hnorm]
    exact (opF X).le_opNorm b
  rw [hinner]
  calc
    ‖⟪wa, wb⟫_ℂ‖ ≤ ‖wa‖ * ‖wb‖ := norm_inner_le_norm wa wb
    _ ≤ (‖opF X‖ * ‖a‖) * (‖opF X‖ * ‖b‖) :=
        mul_le_mul hwa hwb (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = ‖opF X‖ ^ 2 * (‖a‖ * ‖b‖) := by ring

/-- Every square matrix amplification of `opF X` is bounded in operator norm by
`Real.sqrt complexGrothendieckConst * ‖opF X‖`. -/
theorem norm_opAmplify_opF_le_sqrt_complexGrothendieckConst {m n : ℕ}
    (X : Matrix (Fin m) (Fin n) ℂ) (k : ℕ) :
    ‖(opF X).opAmplify k k‖ ≤ Real.sqrt complexGrothendieckConst * ‖opF X‖ := by
  refine ((opF X).opAmplify k k).opNorm_le_bound
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) fun A ↦ ?_
  rw [OpMatrix.norm_def, ContinuousLinearMap.toMatrix_opAmplify,
    ContinuousLinearMap.matrixNorm_apply]
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (norm_nonneg A)) fun z ↦ ?_
  let z0 : EuclideanSpace ℂ (Fin k) := WithLp.toLp 2 fun q ↦ (z.ofLp q).ofLp 0
  have hz0 : ‖z0‖ = ‖z‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
    simp [z0]
  let u : Fin n → EuclideanSpace ℂ (Fin k) := fun j ↦
    Matrix.toEuclideanRectCLM (A.toMatrix.map fun f ↦ f j) z0
  have hu_scaled (j : Fin n) : ‖u j‖ ≤ ‖A‖ * ‖z‖ := by
    rw [← hz0]
    exact ((Matrix.toEuclideanRectCLM (A.toMatrix.map fun f ↦ f j)).le_opNorm z0).trans
      (mul_le_mul_of_nonneg_right (by
        rw [← Matrix.l2OpNorm_def, ← OperatorSpace.matrixNorm_self (𝕜 := ℂ), OpMatrix.norm_def]
        exact Pi.matrixNorm_proj_le (𝕜 := ℂ) (E := fun _ ↦ ℂ) A.toMatrix j) (norm_nonneg z0))
  have hcoord (p : Fin k) (i : Fin m) :
      ((ContinuousLinearMap.blockCLM (A.toMatrix.map (opF X)) z).ofLp p).ofLp i =
        ∑ j : Fin n, X i j * (u j).ofLp p := by
    rw [ContinuousLinearMap.blockCLM_apply]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, Matrix.map_apply, opF_apply, rectCLM_apply,
      Matrix.of_apply, Fin.sum_univ_one]
    calc
      ∑ q : Fin k, (∑ j : Fin n, X i j * A.toMatrix p q j) * (z.ofLp q).ofLp 0
          = ∑ q : Fin k, ∑ j : Fin n, X i j * (A.toMatrix p q j * (z.ofLp q).ofLp 0) := by
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ j : Fin n, ∑ q : Fin k, X i j * (A.toMatrix p q j * (z.ofLp q).ofLp 0) :=
          Finset.sum_comm
      _ = ∑ j : Fin n, X i j * (u j).ofLp p := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.mul_sum]
          rfl
  have hnorm_sq :
      (((‖ContinuousLinearMap.blockCLM (A.toMatrix.map (opF X)) z‖ ^ 2 : ℝ)) : ℂ) =
        ∑ j : Fin n, ∑ l : Fin n, (Xᴴ * X) j l * ⟪u j, u l⟫_ℂ := by
    rw [PiLp.norm_sq_eq_of_L2, Complex.ofReal_sum]
    have hrow :
        (∑ p : Fin k, (((‖(ContinuousLinearMap.blockCLM (A.toMatrix.map (opF X)) z).ofLp p‖ ^ 2 :
            ℝ)) : ℂ)) =
          ∑ p : Fin k, ∑ i : Fin m,
            star (∑ j : Fin n, X i j * (u j).ofLp p) * (∑ l : Fin n, X i l * (u l).ofLp p) := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hcoord p i, Complex.ofReal_pow, ← Complex.conj_mul', RCLike.star_def]
    rw [hrow, Finset.sum_comm]
    simp_rw [star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
    calc
      ∑ i : Fin m, ∑ p : Fin k, ∑ j : Fin n, ∑ l : Fin n,
          star ((u j).ofLp p) * star (X i j) * (X i l * (u l).ofLp p)
        = ∑ i : Fin m, ∑ j : Fin n, ∑ l : Fin n, ∑ p : Fin k,
            star ((u j).ofLp p) * star (X i j) * (X i l * (u l).ofLp p) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
      _ = ∑ j : Fin n, ∑ l : Fin n, ∑ i : Fin m, ∑ p : Fin k,
            star ((u j).ofLp p) * star (X i j) * (X i l * (u l).ofLp p) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
      _ = ∑ j : Fin n, ∑ l : Fin n, (Xᴴ * X) j l * ⟪u j, u l⟫_ℂ := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Matrix.mul_apply, PiLp.inner_apply, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Matrix.conjTranspose_apply, RCLike.inner_apply, ← RCLike.star_def]
          ring
  have hgro := norm_sum_sum_mul_inner_le_complexGrothendieckConst_mul (Xᴴ * X) u u
    (mul_nonneg (norm_nonneg A) (norm_nonneg z)) (mul_nonneg (norm_nonneg A) (norm_nonneg z))
    hu_scaled hu_scaled
  have hsq_le :
      ‖ContinuousLinearMap.blockCLM (A.toMatrix.map (opF X)) z‖ ^ 2 ≤
        (Real.sqrt complexGrothendieckConst * ‖opF X‖ * ‖A‖ * ‖z‖) ^ 2 := by
    have hre : ‖ContinuousLinearMap.blockCLM (A.toMatrix.map (opF X)) z‖ ^ 2 =
        ‖∑ j : Fin n, ∑ l : Fin n, (Xᴴ * X) j l * ⟪u j, u l⟫_ℂ‖ := by
      rw [← hnorm_sq, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    rw [hre]
    calc
      ‖∑ j : Fin n, ∑ l : Fin n, (Xᴴ * X) j l * ⟪u j, u l⟫_ℂ‖
          ≤ complexGrothendieckConst * ‖formB (Xᴴ * X)‖ * (‖A‖ * ‖z‖) * (‖A‖ * ‖z‖) := hgro
      _ ≤ complexGrothendieckConst * ‖opF X‖ ^ 2 * (‖A‖ * ‖z‖) * (‖A‖ * ‖z‖) := by
          gcongr
          · exact complexGrothendieckConst_nonneg
          · exact norm_formB_conjTranspose_mul_self_le X
      _ = (Real.sqrt complexGrothendieckConst * ‖opF X‖ * ‖A‖ * ‖z‖) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt complexGrothendieckConst_nonneg]
          ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq_le

/-- Bound `(opF X).cbNorm ≤ Real.sqrt complexGrothendieckConst * ‖opF X‖`. -/
theorem cbNorm_opF_le_sqrt_complexGrothendieckConst {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) :
    (opF X).cbNorm ≤ Real.sqrt complexGrothendieckConst * ‖opF X‖ :=
  ((opF X).cbNorm_le_iff (isCompletelyBounded_opF X) (by positivity)).mpr
    fun k ↦ norm_opAmplify_opF_le_sqrt_complexGrothendieckConst X k

/-- Admissible constants `c ≥ 0` bounding `(opF X).cbNorm ≤ c * ‖opF X‖` over all matrix sizes
`(m, n)` and `X : Matrix (Fin m) (Fin n) ℂ`. -/
def littleGrothendieckSet : Set ℝ :=
  { c : ℝ | 0 ≤ c ∧ ∀ (m n : ℕ) (X : Matrix (Fin m) (Fin n) ℂ), (opF X).cbNorm ≤ c * ‖opF X‖ }

/-- Definitional unfolding of `littleGrothendieckSet`. -/
lemma littleGrothendieckSet_def :
    littleGrothendieckSet =
      { c : ℝ | 0 ≤ c ∧ ∀ (m n : ℕ) (X : Matrix (Fin m) (Fin n) ℂ),
        (opF X).cbNorm ≤ c * ‖opF X‖ } := rfl

/-- The complex little Grothendieck constant $k_G^{\mathbb{C}}$, defined as the sharp infimum
of all constants in `littleGrothendieckSet`. -/
def littleGrothendieckConst : ℝ := sInf littleGrothendieckSet

/-- Definitional unfolding of `littleGrothendieckConst`. -/
lemma littleGrothendieckConst_def :
    littleGrothendieckConst = sInf littleGrothendieckSet := rfl

private lemma sqrt_complex_mem_littleGrothendieckSet :
    Real.sqrt complexGrothendieckConst ∈ littleGrothendieckSet :=
  ⟨Real.sqrt_nonneg _, fun _ _ X ↦ cbNorm_opF_le_sqrt_complexGrothendieckConst X⟩

private lemma one_le_mem_littleGrothendieckSet {c : ℝ} (hc : c ∈ littleGrothendieckSet) :
    1 ≤ c := by
  let X : Matrix (Fin 1) (Fin 1) ℂ := 1
  have hcb : 1 ≤ (opF X).cbNorm := by
    have hnorm : 1 ≤ ‖opF X‖ := by
      let a : Fin 1 → ℂ := fun _ ↦ 1
      have ha : ‖a‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp [a]
      have heval : ‖opF X a‖ = 1 := by
        rw [norm_opF_apply]
        simp [X, a]
      exact heval ▸ ((opF X).le_opNorm a).trans (mul_le_of_le_one_right (norm_nonneg _) ha)
    exact hnorm.trans ((opF X).norm_le_cbNorm (isCompletelyBounded_opF X))
  have hle : ‖opF X‖ ≤ 1 := by
    refine (opF X).opNorm_le_bound zero_le_one fun a ↦ ?_
    rw [one_mul, norm_opF_apply]
    simp [X, norm_le_pi_norm a 0]
  have hmem := hc.2 1 1 X
  calc
    (1 : ℝ) ≤ (opF X).cbNorm := hcb
    _ ≤ c * ‖opF X‖ := hmem
    _ ≤ c * 1 := mul_le_mul_of_nonneg_left hle hc.1
    _ = c := mul_one c

private lemma littleGrothendieckSet_bddBelow : BddBelow littleGrothendieckSet :=
  ⟨1, fun _ hc ↦ one_le_mem_littleGrothendieckSet hc⟩

private lemma littleGrothendieckSet_nonempty : littleGrothendieckSet.Nonempty :=
  ⟨Real.sqrt complexGrothendieckConst, sqrt_complex_mem_littleGrothendieckSet⟩

/-- Attainment: `littleGrothendieckConst` belongs to `littleGrothendieckSet`. -/
lemma littleGrothendieckConst_mem : littleGrothendieckConst ∈ littleGrothendieckSet := by
  have h1 : 1 ≤ littleGrothendieckConst :=
    le_csInf littleGrothendieckSet_nonempty fun _ hc ↦ one_le_mem_littleGrothendieckSet hc
  refine ⟨zero_le_one.trans h1, fun m n X ↦ ?_⟩
  by_cases hX0 : ‖opF X‖ = 0
  · have hX : X = 0 := (norm_opF_eq_zero_iff X).mp hX0
    have hcb0 : (opF X).cbNorm = 0 := by
      have h0 : opF X = 0 := by ext a ξ i; simp [hX]
      rw [h0, ContinuousLinearMap.cbNorm_zero]
    rw [hcb0, hX0, mul_zero]
  · have hpos : 0 < ‖opF X‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hX0)
    have hdiv : (opF X).cbNorm / ‖opF X‖ ≤ littleGrothendieckConst := by
      refine le_csInf littleGrothendieckSet_nonempty fun c hc ↦ ?_
      exact (div_le_iff₀ hpos).mpr (hc.2 m n X)
    exact (div_le_iff₀ hpos).mp hdiv

/-- Lower bound $1 \le k_G^{\mathbb{C}}$. -/
lemma one_le_littleGrothendieckConst : 1 ≤ littleGrothendieckConst :=
  one_le_mem_littleGrothendieckSet littleGrothendieckConst_mem

/-- Nonnegativity $0 \le k_G^{\mathbb{C}}$. -/
lemma littleGrothendieckConst_nonneg : 0 ≤ littleGrothendieckConst :=
  zero_le_one.trans one_le_littleGrothendieckConst

/-- Positivity $0 < k_G^{\mathbb{C}}$. -/
lemma littleGrothendieckConst_pos : 0 < littleGrothendieckConst :=
  zero_lt_one.trans_le one_le_littleGrothendieckConst

/-- Upper bound $k_G^{\mathbb{C}} \le \sqrt{K_G^{\mathbb{C}}}$. -/
lemma littleGrothendieckConst_le_sqrt_complexGrothendieckConst :
    littleGrothendieckConst ≤ Real.sqrt complexGrothendieckConst :=
  csInf_le littleGrothendieckSet_bddBelow sqrt_complex_mem_littleGrothendieckSet

/-- Explicit numerical upper bound $k_G^{\mathbb{C}} \le 4$. -/
lemma littleGrothendieckConst_le_four : littleGrothendieckConst ≤ 4 :=
  littleGrothendieckConst_le_sqrt_complexGrothendieckConst.trans
    ((Real.sqrt_le_sqrt complexGrothendieckConst_le_sixteen).trans_eq
      (by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]))

/-- Little Grothendieck inequality for `opF X`:
`(opF X).cbNorm ≤ littleGrothendieckConst * ‖opF X‖`. -/
theorem cbNorm_opF_le {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) :
    (opF X).cbNorm ≤ littleGrothendieckConst * ‖opF X‖ :=
  littleGrothendieckConst_mem.2 m n X

/-- Little Grothendieck inequality for `opG X`:
`(opG X).cbNorm ≤ littleGrothendieckConst * ‖opG X‖`. -/
theorem cbNorm_opG_le {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) :
    (opG X).cbNorm ≤ littleGrothendieckConst * ‖opG X‖ := by
  rw [cbNorm_opG_eq_cbNorm_opF_conjTranspose, norm_opG_eq_norm_opF_conjTranspose]
  exact cbNorm_opF_le Xᴴ

/-- Hilbert-space vector-sum form of the little Grothendieck bound: for any complex inner product
space `E` and `v : Fin n → E` with `‖v j‖ ≤ 1`,
`Real.sqrt (∑ i : Fin m, ‖∑ j : Fin n, X i j • v j‖ ^ 2) ≤ (opF X).cbNorm`. -/
theorem sum_norm_sq_smul_le_cbNorm_opF {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) (v : Fin n → E) (hv : ∀ j, ‖v j‖ ≤ 1) :
    Real.sqrt (∑ i : Fin m, ‖∑ j : Fin n, X i j • v j‖ ^ 2) ≤ (opF X).cbNorm := by
  let S : Submodule ℂ E := Submodule.span ℂ (Set.range v)
  have hfin : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
  let b := stdOrthonormalBasis ℂ S
  let d : ℕ := Module.finrank ℂ S
  let v' : Fin n → EuclideanSpace ℂ (Fin d) := fun j ↦
    b.repr ⟨v j, Submodule.subset_span ⟨j, rfl⟩⟩
  have hv' (j : Fin n) : ‖v' j‖ ≤ 1 := by simpa [v', b.repr.norm_map] using hv j
  let k := max 1 d
  have hk0 : 0 < k := lt_of_lt_of_le zero_lt_one (le_max_left 1 d)
  let p0 : Fin k := ⟨0, hk0⟩
  let A : OpMatrix ℂ k k (Fin n → ℂ) :=
    OpMatrix.ofMatrix (Matrix.of fun p q j ↦
      if q = p0 then if hp : p.1 < d then (v' j).ofLp ⟨p.1, hp⟩ else 0 else 0)
  have hA_norm : ‖A‖ ≤ 1 := by
    rw [OpMatrix.norm_def, OpMatrix.toMatrix_ofMatrix, Pi.matrixNorm_apply,
      ← NNReal.coe_one, NNReal.coe_le_coe]
    refine Finset.sup_le fun j _ ↦ ?_
    rw [← NNReal.coe_le_coe, OperatorSpace.coe_nnMatrixNorm, OperatorSpace.matrixNorm_self,
      Matrix.l2OpNorm_def, NNReal.coe_one]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
    rw [one_mul]
    let M := ((Matrix.of fun (p q : Fin k) (j' : Fin n) ↦
      if q = p0 then if hp : p.1 < d then (v' j').ofLp ⟨p.1, hp⟩ else 0 else 0).map fun f ↦ f j)
    have hact : ‖M.toEuclideanLin z‖ = ‖z.ofLp p0‖ * ‖v' j‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
      rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq]
      rw [padVec_sum_castLE (le_max_right 1 d) _ fun p hp ↦ by
        simp [M, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, hp]]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hs : (M.toEuclideanLin z).ofLp (Fin.castLE (le_max_right 1 d) s) =
          (v' j).ofLp s * z.ofLp p0 := by
        simp only [M, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
          Matrix.of_apply]
        rw [Finset.sum_eq_single p0]
        · simp [s.isLt]
        · intro q _ hq; simp [hq]
        · intro hp0; exact absurd (Finset.mem_univ p0) hp0
      rw [hs, norm_mul, mul_pow, mul_comm]
    change ‖M.toEuclideanLin z‖ ≤ ‖z‖
    rw [hact]
    exact (mul_le_mul (PiLp.norm_apply_le z p0) (hv' j) (norm_nonneg _) (norm_nonneg z)).trans_eq
      (mul_one _)
  let z : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℂ (Fin 1)) :=
    PiLp.single 2 p0 (WithLp.toLp 2 fun _ ↦ 1)
  have hz : ‖z‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single p0]
    · simp [z, EuclideanSpace.norm_sq_eq]
    · intro q _ hq; simp [z, hq]
    · intro hp0; exact absurd (Finset.mem_univ p0) hp0
  have hout :
      Real.sqrt (∑ i : Fin m, ‖∑ j : Fin n, X i j • v j‖ ^ 2) =
        ‖ContinuousLinearMap.blockCLM (((opF X).opAmplify k k A).toMatrix) z‖ := by
    refine (sq_eq_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).mp ?_
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have hnorm_sum (i : Fin m) :
        ‖∑ j : Fin n, X i j • v j‖ ^ 2 =
          ∑ p : Fin d, ‖∑ j : Fin n, X i j * (v' j).ofLp p‖ ^ 2 := by
      let svec : S := ⟨∑ j : Fin n, X i j • v j,
        Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)⟩
      have hsub : svec = ∑ j : Fin n, X i j •
          (⟨v j, Submodule.subset_span ⟨j, rfl⟩⟩ : S) := Subtype.ext (by simp [svec])
      have hvec : b.repr svec = ∑ j : Fin n, X i j • v' j := by
        rw [hsub, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul]
      have hsnorm : ‖svec‖ = ‖∑ j : Fin n, X i j • v j‖ := rfl
      rw [← hsnorm, ← b.repr.norm_map, hvec, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp [WithLp.ofLp_sum, WithLp.ofLp_smul]
    simp_rw [hnorm_sum]
    rw [PiLp.norm_sq_eq_of_L2, ContinuousLinearMap.toMatrix_opAmplify, Finset.sum_comm]
    symm
    rw [padVec_sum_castLE (le_max_right 1 d) _ fun p hp ↦ ?_]
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [ContinuousLinearMap.blockCLM_apply, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hcoord :
          (∑ q : Fin k, (A.toMatrix.map (opF X)) (Fin.castLE (le_max_right 1 d) p) q (z q)).ofLp i =
            ∑ j : Fin n, X i j * (v' j).ofLp p := by
        simp only [WithLp.ofLp_sum, Finset.sum_apply, Matrix.map_apply, opF_apply, rectCLM_apply,
          Matrix.of_apply, Fin.sum_univ_one]
        rw [Finset.sum_eq_single p0]
        · simp [z, A, p.isLt]
        · intro q _ hq; simp [z, hq]
        · intro hp0; exact absurd (Finset.mem_univ p0) hp0
      rw [hcoord]
    · have hp_zero : ContinuousLinearMap.blockCLM (A.toMatrix.map (opF X)) z p = 0 := by
        ext i
        rw [ContinuousLinearMap.blockCLM_apply]
        simp only [WithLp.ofLp_sum, Finset.sum_apply, Matrix.map_apply, WithLp.ofLp_zero,
          Pi.zero_apply]
        refine Finset.sum_eq_zero fun q _ ↦ ?_
        have hzero_a : A.toMatrix p q = 0 := by funext j; simp [A, hp]
        simp [hzero_a]
      simp [hp_zero]
  rw [hout]
  have h1 := (ContinuousLinearMap.blockCLM (((opF X).opAmplify k k A).toMatrix)).le_opNorm z
  rw [hz, mul_one, ← ContinuousLinearMap.matrixNorm_apply, ← OpMatrix.norm_def] at h1
  have h2 := ((opF X).opAmplify k k).le_opNorm A
  exact h1.trans (h2.trans ((mul_le_of_le_one_right (norm_nonneg _) hA_norm).trans
    (ContinuousLinearMap.norm_opAmplify_le_cbNorm (isCompletelyBounded_opF X) k k)))

/-- Vector-sum corollary: `Real.sqrt (∑ i, ‖∑ j, X i j • v j‖ ^ 2) ≤ k_G^ℂ * ‖opF X‖`. -/
theorem littleGrothendieck_vector_ineq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) (v : Fin n → E) (hv : ∀ j, ‖v j‖ ≤ 1) :
    Real.sqrt (∑ i : Fin m, ‖∑ j : Fin n, X i j • v j‖ ^ 2) ≤
      littleGrothendieckConst * ‖opF X‖ :=
  (sum_norm_sq_smul_le_cbNorm_opF X v hv).trans (cbNorm_opF_le X)

/-- Any `c ≥ 0` bounding `‖(opF Y).opAmplify k k‖ ≤ c * ‖opF Y‖` across all square matrices
`Y : Matrix (Fin k) (Fin k) ℂ` satisfies `littleGrothendieckConst ≤ c`. -/
theorem littleGrothendieckConst_le_of_forall_square_opAmplify_opF {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ (k : ℕ) (Y : Matrix (Fin k) (Fin k) ℂ),
      ‖(opF Y).opAmplify k k‖ ≤ c * ‖opF Y‖) :
    littleGrothendieckConst ≤ c := by
  refine csInf_le littleGrothendieckSet_bddBelow ⟨hc, fun m n X ↦ ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have hX : X = 0 := Subsingleton.elim _ _
    have h0 : opF X = 0 := by ext a ξ i; exact Fin.elim0 i
    simp [h0]
  · let k : ℕ := max m n
    let Xk : Matrix (Fin k) (Fin k) ℂ :=
      OperatorSpace.padMatrix (le_max_left m n) (le_max_right m n) X
    have hsmith := ContinuousLinearMap.cbNorm_eq_norm_opAmplify_col (opF X) (by
      rw [finrank_euclideanSpace_fin]
      exact hm_pos)
    rw [finrank_euclideanSpace_fin] at hsmith
    rw [hsmith]
    calc
      ‖(opF X).opAmplify m m‖ ≤ ‖(opF X).opAmplify k k‖ :=
        ContinuousLinearMap.norm_opAmplify_mono (le_max_left m n) (le_max_left m n) (opF X)
      _ = ‖(opF Xk).opAmplify k k‖ := (norm_opAmplify_opF_padMatrix _ _ X k).symm
      _ ≤ c * ‖opF Xk‖ := h k Xk
      _ = c * ‖opF X‖ := by rw [norm_opF_padMatrix]

end LittleGrothendieck

/-! ### Concrete 2 × 2 Nontrivial Sanity Witness -/

section ConcreteWitness

/-- Concrete `2 × 2` check on the Hadamard matrix `H = [[1, 1], [1, -1]]`: both `‖formB H‖` and
`‖opF H‖` are strictly positive (`‖opF H‖ = 2`), and both Grothendieck bounds hold cleanly. -/
theorem hadamardTwo_grothendieck_witness :
    (let H : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -1 else 1
    0 < ‖formB H‖ ∧
      ‖opF H‖ = 2 ∧
      (opF H).cbNorm ≤ littleGrothendieckConst * ‖opF H‖ ∧
      1 ≤ littleGrothendieckConst ∧ littleGrothendieckConst ≤ 4 ∧
      1 ≤ complexGrothendieckConst ∧ complexGrothendieckConst ≤ 16) := by
  let H : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -1 else 1
  have hB_pos : 0 < ‖formB H‖ := by
    refine lt_of_le_of_ne (norm_nonneg _) (Ne.symm ?_)
    intro hz
    have hH0 : H = 0 := (norm_formB_eq_zero_iff H).mp hz
    have h00 : H 0 0 = 0 := congrFun (congrFun hH0 0) 0
    simp [H] at h00
  have hF_norm : ‖opF H‖ = 2 := by
    refine le_antisymm ?_ ?_
    · refine (opF H).opNorm_le_bound (by norm_num) fun a ↦ ?_
      rw [norm_opF_apply, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      have h0 : H 0 0 * a 0 + H 0 1 * a 1 = a 0 + a 1 := by simp [H]
      have h1 : H 1 0 * a 0 + H 1 1 * a 1 = a 0 - a 1 := by simp [H, sub_eq_add_neg]
      rw [h0, h1, Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have hpar := parallelogram_law_with_norm ℂ (a 0) (a 1)
      have ha0 : ‖a 0‖ ^ 2 ≤ ‖a‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm a 0) 2
      have ha1 : ‖a 1‖ ^ 2 ≤ ‖a‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm a 1) 2
      nlinarith
    · let a : Fin 2 → ℂ := fun _ ↦ 1
      have ha : ‖a‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp [a]
      have heval : ‖opF H a‖ = 2 := by
        rw [norm_opF_apply, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
        simp [H, a]
        norm_num
      exact heval ▸ ((opF H).le_opNorm a).trans (mul_le_of_le_one_right (norm_nonneg _) ha)
  exact ⟨hB_pos, hF_norm, cbNorm_opF_le H, one_le_littleGrothendieckConst,
    littleGrothendieckConst_le_four, one_le_complexGrothendieckConst,
    complexGrothendieckConst_le_sixteen⟩

end ConcreteWitness

end

end Papers.arxiv_2301_05005
