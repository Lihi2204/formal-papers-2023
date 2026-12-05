/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Shanpu Shen, Hongyu Li,
   Bruno Clerckx, "Beyond Diagonal Reconfigurable Intelligent Surfaces Utilizing Graph Theory:
   Modeling, Architecture Design, and Optimization", arXiv:2305.05013 (v2),
   https://arxiv.org/abs/2305.05013v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05013.TreeSystem
public import Papers.arxiv_2305_05013.Model
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Closed-Form Global Optimization of Tree-Connected RIS

This module re-exports `Papers.arxiv_2305_05013.TreeSystem` and formalizes Section IV.A and
Appendices C–D of Nerini, Shen, Li, and Clerckx (`arXiv:2305.05013v2`):

* Sharp full-column-rank characterization (`pro:rank1`, Appendix C): for a finite tree $T$ on
  $N \ge 1$ vertices, $\mathrm{rank}(\mathbf{A}(T, \boldsymbol{\alpha})) = 2N - 1$ if and only
  if `TreeEdgeNonCollinear T α` holds.
* Consistency, augmented matrix rank $\mathrm{rank}([\mathbf{A} \mid \mathbf{b}]) = 2N - 1$
  (`pro:rank2`, Appendix D), positive definiteness of $\mathbf{A}^T \mathbf{A}$, and uniqueness
  of the closed-form pseudoinverse solution $\mathbf{x}^* = (\mathbf{A}^T \mathbf{A})^{-1}
  \mathbf{A}^T \mathbf{b}$ (`alg:B-design`).
* End-to-end channel-level Algorithm 1 (`algBDesignFromChannel`) achieving $\bar{P}_R$
  (`algBDesignFromChannel_optimal`), and open-density of the non-collinearity condition
  (`isOpen_treeEdgeNonCollinear`, `isOpen_treeEdgeNonCollinear_channel`,
  `dense_treeEdgeNonCollinear_channel`).

## Main declarations

* `Papers.arxiv_2305_05013.treeSystemMatrix_rank_eq_iff`: sharp rank characterization
  (`pro:rank1`).
* `Papers.arxiv_2305_05013.augmentedMatrix_rank_eq`,
  `Papers.arxiv_2305_05013.algBDesign`, and `Papers.arxiv_2305_05013.algBDesign_unique`:
  augmented rank (`pro:rank2`), closed-form Algorithm 1 (`alg:B-design`), and uniqueness.
* `Papers.arxiv_2305_05013.unitConjRowVec`, `Papers.arxiv_2305_05013.algBDesignFromChannel`,
  and `Papers.arxiv_2305_05013.algBDesignFromChannel_optimal`: end-to-end channel Algorithm 1.
* `Papers.arxiv_2305_05013.isOpen_treeEdgeNonCollinear`,
  `Papers.arxiv_2305_05013.isOpen_treeEdgeNonCollinear_channel`, and
  `Papers.arxiv_2305_05013.dense_treeEdgeNonCollinear_channel`: open-density of tree edge
  non-collinearity.
-/

public section

namespace Papers.arxiv_2305_05013

open Complex Matrix SimpleGraph

section RankAndSolvability

variable {N : ℕ}

/-- Helper: two complex numbers $z_1, z_2$ satisfy $\Im(\overline{z_1} z_2) = 0$ iff they are
$\mathbb{R}$-linearly dependent. -/
private lemma exists_real_linear_dep_of_im_star_mul_eq_zero {z₁ z₂ : ℂ}
    (him : (star z₁ * z₂).im = 0) :
    ∃ c₁ c₂ : ℝ, (c₁ ≠ 0 ∨ c₂ ≠ 0) ∧ (c₁ : ℂ) * z₁ + (c₂ : ℂ) * z₂ = 0 := by
  simp only [star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im, neg_mul] at him
  by_cases h1 : z₁ = 0
  · refine ⟨1, 0, Or.inl one_ne_zero, ?_⟩
    simp [h1]
  · refine ⟨-(star z₁ * z₂).re, Complex.normSq z₁,
      Or.inr (Complex.normSq_pos.mpr h1).ne', ?_⟩
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.zero_re, star_def, Complex.conj_re, Complex.conj_im,
        neg_mul, Complex.normSq_apply]
      linear_combination -z₁.im * him
    · simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, Complex.zero_im, star_def, Complex.conj_re,
        Complex.conj_im, neg_mul, Complex.normSq_apply]
      linear_combination z₁.re * him

/-- **Proposition 2 (`\label{pro:rank1}`, sharp characterization)**: for any finite tree $T$ on
$N \ge 1$ ports, the linear map $\mathbf{x} \mapsto \mathbf{A}(T, \boldsymbol{\alpha})\mathbf{x}$
is injective if and only if `TreeEdgeNonCollinear T α` holds. -/
theorem injective_treeSystemMatrix_mulVec_iff {T : SimpleGraph (Fin N)} [DecidableRel T.Adj]
    (hT : T.IsTree) (α : Fin N → ℂ) :
    Function.Injective (treeSystemMatrix T α).mulVec ↔ TreeEdgeNonCollinear T α := by
  constructor
  · intro hinj
    refine ⟨fun v ↦ ?_, fun u v hadj him ↦ ?_⟩
    · by_contra hv
      let x : Fin N ⊕ T.edgeSet → ℝ := fun col ↦ match col with
        | Sum.inl i => if i = v then 1 else 0
        | Sum.inr _ => 0
      have hx0 : treeSystemMatrix T α *ᵥ x = 0 := by
        have hzero : realImagVec (0 : Fin N → ℂ) = 0 := by ext ⟨p, k⟩; fin_cases p <;> rfl
        rw [← hzero, treeSystemMatrix_mulVec_eq_iff]
        ext k
        simp only [Matrix.mulVec, dotProduct, ofRealMatrix_apply, Pi.zero_apply]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases hkj : k = j
        · subst hkj
          by_cases hkv : k = v
          · subst hkv; simp [hv]
          · simp [x, hkv]
        · by_cases hadj' : T.Adj k j
          · rw [symmMatrixOfParams_apply_adj T _ _ hadj']
            simp [x]
          · rw [symmMatrixOfParams_apply_not_adj T _ _ hkj hadj']
            simp
      have hx_eq : x = 0 := hinj (hx0.trans (Matrix.mulVec_zero _).symm)
      have h1 := congrFun hx_eq (Sum.inl v)
      simp [x] at h1
    · obtain ⟨c₁, c₂, hne, hlin⟩ := exists_real_linear_dep_of_im_star_mul_eq_zero him
      have huv_ne : u ≠ v := T.ne_of_adj hadj
      let e0 : T.edgeSet := ⟨s(u, v), T.mem_edgeSet.mpr hadj⟩
      let d : Fin N → ℝ := fun i ↦ if i = u then c₁ ^ 2 else if i = v then c₂ ^ 2 else 0
      let w : T.edgeSet → ℝ := fun e ↦ if e = e0 then c₁ * c₂ else 0
      let x : Fin N ⊕ T.edgeSet → ℝ := Sum.elim d w
      have hBα : ofRealMatrix (symmMatrixOfParams T d w) *ᵥ α = 0 := by
        ext k
        simp only [Matrix.mulVec, dotProduct, ofRealMatrix_apply, Pi.zero_apply]
        by_cases hku : k = u
        · subst hku
          have he1 := Finset.add_sum_erase Finset.univ
            (fun j ↦ (symmMatrixOfParams T d w k j : ℂ) * α j) (Finset.mem_univ k)
          have he2 := Finset.add_sum_erase (Finset.univ.erase k)
            (fun j ↦ (symmMatrixOfParams T d w k j : ℂ) * α j)
            (Finset.mem_erase.mpr ⟨huv_ne.symm, Finset.mem_univ v⟩)
          conv_lhs => rw [← he1, ← he2]
          have hrest :
              ∑ j ∈ (Finset.univ.erase k).erase v,
                (symmMatrixOfParams T d w k j : ℂ) * α j = 0 := by
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            have hjv : j ≠ v := (Finset.mem_erase.mp hj).1
            have hjk : j ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
            by_cases hadj' : T.Adj k j
            · have he_ne : (⟨s(k, j), T.mem_edgeSet.mpr hadj'⟩ : T.edgeSet) ≠ e0 := by
                intro heq
                have hsym := congrArg Subtype.val heq
                simp only [e0, Sym2.eq_iff] at hsym
                rcases hsym with ⟨_, h⟩ | ⟨_, h⟩
                · exact hjv h
                · exact hjk h
              rw [symmMatrixOfParams_apply_adj T d w hadj']
              simp [w, he_ne]
            · rw [symmMatrixOfParams_apply_not_adj T d w hjk.symm hadj']
              simp
          rw [hrest, add_zero, symmMatrixOfParams_apply_self,
            symmMatrixOfParams_apply_adj T d w hadj]
          simp only [d, w, e0, ↓reduceIte, Complex.ofReal_pow, Complex.ofReal_mul]
          calc
            (c₁ : ℂ) ^ 2 * α k + (c₁ : ℂ) * (c₂ : ℂ) * α v =
                (c₁ : ℂ) * ((c₁ : ℂ) * α k + (c₂ : ℂ) * α v) := by ring
            _ = 0 := by rw [hlin, mul_zero]
        · by_cases hkv : k = v
          · subst hkv
            have he1 := Finset.add_sum_erase Finset.univ
              (fun j ↦ (symmMatrixOfParams T d w k j : ℂ) * α j) (Finset.mem_univ k)
            have he2 := Finset.add_sum_erase (Finset.univ.erase k)
              (fun j ↦ (symmMatrixOfParams T d w k j : ℂ) * α j)
              (Finset.mem_erase.mpr ⟨huv_ne, Finset.mem_univ u⟩)
            conv_lhs => rw [← he1, ← he2]
            have hrest :
                ∑ j ∈ (Finset.univ.erase k).erase u,
                  (symmMatrixOfParams T d w k j : ℂ) * α j = 0 := by
              refine Finset.sum_eq_zero fun j hj ↦ ?_
              have hju : j ≠ u := (Finset.mem_erase.mp hj).1
              have hjk : j ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
              by_cases hadj' : T.Adj k j
              · have he_ne : (⟨s(k, j), T.mem_edgeSet.mpr hadj'⟩ : T.edgeSet) ≠ e0 := by
                  intro heq
                  have hsym := congrArg Subtype.val heq
                  simp only [e0, Sym2.eq_iff] at hsym
                  rcases hsym with ⟨_, h⟩ | ⟨_, h⟩
                  · exact hjk h
                  · exact hju h
                rw [symmMatrixOfParams_apply_adj T d w hadj']
                simp [w, he_ne]
              · rw [symmMatrixOfParams_apply_not_adj T d w hjk.symm hadj']
                simp
            rw [hrest, add_zero, symmMatrixOfParams_apply_self,
              symmMatrixOfParams_apply_adj T d w hadj.symm]
            have he_eq : (⟨s(k, u), T.mem_edgeSet.mpr hadj.symm⟩ : T.edgeSet) = e0 :=
              Subtype.ext Sym2.eq_swap
            rw [he_eq]
            simp only [d, w, huv_ne.symm, ↓reduceIte, Complex.ofReal_pow, Complex.ofReal_mul]
            calc
              (c₂ : ℂ) ^ 2 * α k + (c₁ : ℂ) * (c₂ : ℂ) * α u =
                  (c₂ : ℂ) * ((c₁ : ℂ) * α u + (c₂ : ℂ) * α k) := by ring
              _ = 0 := by rw [hlin, mul_zero]
          · refine Finset.sum_eq_zero fun j _ ↦ ?_
            by_cases hkj : k = j
            · subst hkj
              simp [d, hku, hkv]
            · by_cases hadj' : T.Adj k j
              · have he_ne : (⟨s(k, j), T.mem_edgeSet.mpr hadj'⟩ : T.edgeSet) ≠ e0 := by
                  intro heq
                  have hsym := congrArg Subtype.val heq
                  simp only [e0, Sym2.eq_iff] at hsym
                  rcases hsym with ⟨h, _⟩ | ⟨h, _⟩
                  · exact hku h
                  · exact hkv h
                rw [symmMatrixOfParams_apply_adj T d w hadj']
                simp [w, he_ne]
              · rw [symmMatrixOfParams_apply_not_adj T d w hkj hadj']
                simp
      have hx0 : treeSystemMatrix T α *ᵥ x = 0 := by
        have hzero : realImagVec (0 : Fin N → ℂ) = 0 := by ext ⟨p, k⟩; fin_cases p <;> rfl
        rw [← hzero, treeSystemMatrix_mulVec_eq_iff]
        exact hBα
      have hx_eq : x = 0 := hinj (hx0.trans (Matrix.mulVec_zero _).symm)
      rcases hne with hc1 | hc2
      · have hdu := congrFun hx_eq (Sum.inl u)
        simp only [x, d, Sum.elim_inl, ↓reduceIte, Pi.zero_apply, sq] at hdu
        exact hc1 (mul_self_eq_zero.mp hdu)
      · have hdv := congrFun hx_eq (Sum.inl v)
        simp only [x, d, Sum.elim_inl, huv_ne.symm, ↓reduceIte, Pi.zero_apply, sq] at hdv
        exact hc2 (mul_self_eq_zero.mp hdv)
  · intro hnc
    change Function.Injective (treeSystemMatrix T α).mulVecLin
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
    have hzero : realImagVec (0 : Fin N → ℂ) = 0 := by ext ⟨p, k⟩; fin_cases p <;> rfl
    rw [← hzero, treeSystemMatrix_mulVec_eq_iff] at hx
    have hB0 := symmMatrix_eq_zero_of_treeEdgeNonCollinear hT hnc
      (symmMatrixOfParams_isSymm T _ _) (symmMatrixOfParams_isGraphSupported T _ _) hx
    ext col
    cases col with
    | inl i =>
      have hi := congrFun (congrFun hB0 i) i
      simpa using hi
    | inr e =>
      induction e using Subtype.rec with
      | mk s hs =>
        induction s using Sym2.ind with
        | _ a b =>
          have hadj : T.Adj a b := T.mem_edgeSet.mp hs
          have hab := congrFun (congrFun hB0 a) b
          rw [symmMatrixOfParams_apply_adj T _ _ hadj] at hab
          simpa using hab

/-- **Proposition 2**: for any finite tree $T$ on $N \ge 1$ vertices,
$\mathrm{rank}(\mathbf{A}(T, \boldsymbol{\alpha})) = 2N - 1$ if and only if
`TreeEdgeNonCollinear T α` holds. -/
theorem treeSystemMatrix_rank_eq_iff {N : ℕ} (hN : 0 < N) {T : SimpleGraph (Fin N)}
    [DecidableRel T.Adj] (hT : T.IsTree) (α : Fin N → ℂ) :
    (treeSystemMatrix T α).rank = 2 * N - 1 ↔ TreeEdgeNonCollinear T α := by
  have hcard : Fintype.card (Fin N ⊕ T.edgeSet) = 2 * N - 1 := by
    have htree := (SimpleGraph.isTree_iff_connected_and_card.mp hT).2
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin] at htree
    rw [Fintype.card_sum, Fintype.card_fin]
    omega
  rw [← injective_treeSystemMatrix_mulVec_iff hT α, ← hcard]
  change Module.finrank ℝ (LinearMap.range (treeSystemMatrix T α).mulVecLin) =
      Fintype.card (Fin N ⊕ T.edgeSet) ↔
    Function.Injective (treeSystemMatrix T α).mulVecLin
  have hrr := LinearMap.finrank_range_add_finrank_ker (treeSystemMatrix T α).mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at hrr
  rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
  omega

/-- Orthogonality identity (Appendix D, eqs. (59)--(60) corrected): for any $Z_0 \in \mathbb{R}$
and vectors $\mathbf{u}_{IT}, \hat{\mathbf{h}}_{RI}^H \in \mathbb{C}^N$ of equal Euclidean norm
($\|\mathbf{u}_{IT}\|_2^2 = \|\hat{\mathbf{h}}_{RI}^H\|_2^2$), setting
$\boldsymbol{\alpha} = j Z_0 (\mathbf{u}_{IT} + \hat{\mathbf{h}}_{RI}^H)$ and
$\boldsymbol{\beta} = \mathbf{u}_{IT} - \hat{\mathbf{h}}_{RI}^H$ yields
$\sum_{n=0}^{N-1} \Im(\overline{\alpha_n} \beta_n) = 0$. -/
theorem sum_im_star_mul_eq_zero (Z0 : ℝ) {uIT hRIH : Fin N → ℂ}
    (hnorm : vecNormSq uIT = vecNormSq hRIH) :
    ∑ n : Fin N,
      (star (((Complex.I * (Z0 : ℂ)) • (uIT + hRIH)) n) * (uIT - hRIH) n).im = 0 := by
  have hterm :
      ∀ n : Fin N,
        (star (((Complex.I * (Z0 : ℂ)) • (uIT + hRIH)) n) * (uIT - hRIH) n).im =
          -Z0 * (Complex.normSq (uIT n) - Complex.normSq (hRIH n)) := by
    intro n
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, star_mul',
      Complex.star_def, Complex.conj_I, Complex.conj_ofReal, Complex.mul_im, Complex.mul_re,
      Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.normSq_apply]
    ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [vecNormSq_def, vecNormSq_def] at hnorm
  rw [hnorm, sub_self, mul_zero]

/-- Null row vector $w_0 = (-\Im(\boldsymbol{\alpha}), \Re(\boldsymbol{\alpha})) \in
\mathbb{R}^{2N}$ of $\mathbf{A}(G, \boldsymbol{\alpha})$ (Appendix D). -/
@[expose] def treeNullRow (α : Fin N → ℂ) : Fin 2 × Fin N → ℝ
  | (0, k) => -(α k).im
  | (1, k) => (α k).re

/-- Evaluation of `treeNullRow` on real-part rows `(0, k)`. -/
@[simp]
theorem treeNullRow_zero (α : Fin N → ℂ) (k : Fin N) : treeNullRow α (0, k) = -(α k).im := rfl

/-- Evaluation of `treeNullRow` on imaginary-part rows `(1, k)`. -/
@[simp]
theorem treeNullRow_one (α : Fin N → ℂ) (k : Fin N) : treeNullRow α (1, k) = (α k).re := rfl

/-- Pairing `treeNullRow α` with `realImagVec β` equals
$\sum_k \Im(\overline{\alpha_k} \beta_k)$. -/
theorem treeNullRow_dotProduct_realImagVec (α β : Fin N → ℂ) :
    treeNullRow α ⬝ᵥ realImagVec β = ∑ k : Fin N, (star (α k) * β k).im := by
  rw [dotProduct, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, treeNullRow, realImagVec_zero, realImagVec_one,
    star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im, Finset.sum_add_distrib]
  ring

/-- `treeNullRow α` annihilates every column of `treeSystemMatrix G α` because $\mathbf{B}$ is
real symmetric ($\Im(\boldsymbol{\alpha}^H \mathbf{B} \boldsymbol{\alpha}) = 0$). -/
theorem treeNullRow_vecMul_treeSystemMatrix (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (α : Fin N → ℂ) :
    treeNullRow α ᵥ* treeSystemMatrix G α = 0 := by
  ext col
  rw [Matrix.vecMul_apply, Pi.zero_apply]
  have hcol : (treeSystemMatrix G α).col col =
      realImagVec (ofRealMatrix (treeBasisMatrix G col) *ᵥ α) := treeSystemMatrix_col G α col
  change treeNullRow α ⬝ᵥ (treeSystemMatrix G α).col col = 0
  rw [hcol, treeNullRow_dotProduct_realImagVec]
  have hsymm : (treeBasisMatrix G col).IsSymm := by
    cases col with
    | inl i => exact symmMatrixOfParams_isSymm G (Pi.single i 1) 0
    | inr e => exact symmMatrixOfParams_isSymm G 0 (Pi.single e 1)
  have hcomm := (ofRealMatrix_isHermitian hsymm).star_dotProduct_mulVec_comm α α
  have him := Complex.conj_eq_iff_im.mp hcomm
  simpa [dotProduct] using him

/-- Consistency and uniqueness of $\mathbf{A}\mathbf{x} = \mathbf{b}$ on a tree: if
$\mathbf{A}(T, \boldsymbol{\alpha})$ has injective `mulVec` and
$\sum_k \Im(\overline{\alpha_k} \beta_k) = 0$, then $\mathbf{A}^T \mathbf{A}$ is invertible and
$\mathbf{x}^* = (\mathbf{A}^T \mathbf{A})^{-1} \mathbf{A}^T \mathbf{b}$ is the unique solution
to $\mathbf{A}\mathbf{x} = \mathbf{b}$. -/
theorem exists_unique_treeSystem_solution {N : ℕ} (hN : 0 < N) {T : SimpleGraph (Fin N)}
    [DecidableRel T.Adj] (hT : T.IsTree) {α β : Fin N → ℂ} (hnc : TreeEdgeNonCollinear T α)
    (horth : ∑ k : Fin N, (star (α k) * β k).im = 0) :
    IsUnit ((treeSystemMatrix T α)ᵀ * treeSystemMatrix T α).det ∧
      ∃! x : Fin N ⊕ T.edgeSet → ℝ, treeSystemMatrix T α *ᵥ x = realImagVec β := by
  set A := treeSystemMatrix T α
  set b := realImagVec β
  have hinj : Function.Injective A.mulVec := (injective_treeSystemMatrix_mulVec_iff hT α).mpr hnc
  have hAtA_inj : Function.Injective (Aᵀ * A).mulVec := by
    change Function.Injective (Aᵀ * A).mulVecLin
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
    have hdot : x ⬝ᵥ ((Aᵀ * A) *ᵥ x) = 0 := by rw [hx, dotProduct_zero]
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at hdot
    have hsum : ∑ r : Fin 2 × Fin N, (A *ᵥ x) r ^ 2 = 0 := by
      simpa [dotProduct, sq] using hdot
    have hAx0 : A *ᵥ x = 0 := by
      ext r
      have hr := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg ((A *ᵥ x) j))).mp hsum
        r (Finset.mem_univ r)
      exact sq_eq_zero_iff.mp hr
    exact hinj (hAx0.trans (Matrix.mulVec_zero _).symm)
  have hAtA_unit : IsUnit (Aᵀ * A).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hAtA_inj)
  let f : (Fin N ⊕ T.edgeSet → ℝ) →ₗ[ℝ] (Fin 2 × Fin N → ℝ) := A.mulVecLin
  let g : (Fin 2 × Fin N → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun y ↦ treeNullRow α ⬝ᵥ y
      map_add' := fun y₁ y₂ ↦ dotProduct_add _ _ _
      map_smul' := fun c y ↦ dotProduct_smul _ _ _ }
  have hfg : LinearMap.range f ≤ LinearMap.ker g := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    change treeNullRow α ⬝ᵥ (A *ᵥ x) = 0
    rw [Matrix.dotProduct_mulVec, treeNullRow_vecMul_treeSystemMatrix T α, zero_dotProduct]
  have hw0_ne : treeNullRow α ≠ 0 := by
    intro hw
    have h0_re := congrFun hw (1, ⟨0, hN⟩)
    have h0_im := congrFun hw (0, ⟨0, hN⟩)
    simp only [treeNullRow, Pi.zero_apply, neg_eq_zero] at h0_re h0_im
    exact hnc.1 ⟨0, hN⟩ (Complex.ext h0_re h0_im)
  have hg_surj : Function.Surjective g := by
    obtain ⟨idx, hidx⟩ : ∃ idx, treeNullRow α idx ≠ 0 := Function.ne_iff.mp hw0_ne
    intro r
    refine ⟨Pi.single idx (r / treeNullRow α idx), ?_⟩
    simp only [g, LinearMap.coe_mk, AddHom.coe_mk, dotProduct, Pi.single_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact mul_div_cancel₀ r hidx
  have hker_dim : Module.finrank ℝ (LinearMap.ker g) + 1 = 2 * N := by
    have hrr := LinearMap.finrank_range_add_finrank_ker g
    rw [LinearMap.range_eq_top.mpr hg_surj, finrank_top, Module.finrank_self,
      Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin] at hrr
    omega
  have hrange_dim : Module.finrank ℝ (LinearMap.range f) = 2 * N - 1 := by
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card,
      Fintype.card_sum, Fintype.card_fin]
    have htree := (SimpleGraph.isTree_iff_connected_and_card.mp hT).2
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin] at htree
    omega
  have hrange_eq : LinearMap.range f = LinearMap.ker g :=
    Submodule.eq_of_le_of_finrank_eq hfg (by omega)
  have hb_mem : b ∈ LinearMap.range f := by
    rw [hrange_eq, LinearMap.mem_ker]
    change treeNullRow α ⬝ᵥ realImagVec β = 0
    rw [treeNullRow_dotProduct_realImagVec, horth]
  obtain ⟨x₀, hx₀⟩ := hb_mem
  refine ⟨hAtA_unit, x₀, hx₀, fun x hx ↦ hinj (hx.trans hx₀.symm)⟩

/-- **Proposition 3**: under `TreeEdgeNonCollinear T α` and equal norms
$\|\mathbf{u}_{IT}\|_2 = \|\hat{\mathbf{h}}_{RI}^H\|_2 = 1$, the augmented matrix
$[\mathbf{A} \mid \mathbf{b}]$ has rank $2N - 1$. -/
theorem augmentedMatrix_rank_eq {N : ℕ} (hN : 0 < N) {T : SimpleGraph (Fin N)}
    [DecidableRel T.Adj] (hT : T.IsTree) (Z0 : ℝ) {uIT hRIH : Fin N → ℂ}
    (hnorm : vecNormSq uIT = vecNormSq hRIH)
    (hnc : TreeEdgeNonCollinear T ((Complex.I * (Z0 : ℂ)) • (uIT + hRIH))) :
    (augmentedMatrix (treeSystemMatrix T ((Complex.I * (Z0 : ℂ)) • (uIT + hRIH)))
      (realImagVec (uIT - hRIH))).rank = 2 * N - 1 := by
  set α := (Complex.I * (Z0 : ℂ)) • (uIT + hRIH)
  set β := uIT - hRIH
  set A := treeSystemMatrix T α
  set b := realImagVec β
  obtain ⟨_, x₀, hx₀, _⟩ :=
    exists_unique_treeSystem_solution hN hT hnc (sum_im_star_mul_eq_zero Z0 hnorm)
  have hrkA : A.rank = 2 * N - 1 := (treeSystemMatrix_rank_eq_iff hN hT α).mpr hnc
  rw [← hrkA, Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
  have hspan :
      Submodule.span ℝ (Set.range (augmentedMatrix A b).col) =
        Submodule.span ℝ (Set.range A.col) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨col | ⟨⟩, rfl⟩
      · exact Submodule.subset_span ⟨col, rfl⟩
      · have hb_col : (augmentedMatrix A b).col (Sum.inr ()) = ∑ j, x₀ j • A.col j := by
          ext r
          simpa [Matrix.col_apply, augmentedMatrix_apply_inr, Matrix.mulVec, dotProduct,
            mul_comm] using (congrFun hx₀ r).symm
        rw [hb_col]
        exact Submodule.sum_mem _ fun j _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · rintro _ ⟨j, rfl⟩
      exact Submodule.subset_span ⟨Sum.inl j, rfl⟩
  rw [hspan]

/-- **Algorithm 1**: closed-form pseudoinverse solution
$\mathbf{x}^* = (\mathbf{A}^T \mathbf{A})^{-1} \mathbf{A}^T \mathbf{b}$ and reconstructed
tree-supported susceptance matrix $\mathbf{B}^* \in \mathbb{R}^{N \times N}$. -/
noncomputable def algBDesign {N : ℕ} (T : SimpleGraph (Fin N)) [DecidableRel T.Adj]
    (Z0 : ℝ) (uIT hRIH : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℝ :=
  let α := (Complex.I * (Z0 : ℂ)) • (uIT + hRIH)
  let β := uIT - hRIH
  let A := treeSystemMatrix T α
  let b := realImagVec β
  let x := (Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ b)
  symmMatrixOfParams T (fun i ↦ x (Sum.inl i)) (fun e ↦ x (Sum.inr e))

/-- Unfolding lemma for `algBDesign`. -/
theorem algBDesign_def {N : ℕ} (T : SimpleGraph (Fin N)) [DecidableRel T.Adj]
    (Z0 : ℝ) (uIT hRIH : Fin N → ℂ) :
    algBDesign T Z0 uIT hRIH =
      let α := (Complex.I * (Z0 : ℂ)) • (uIT + hRIH)
      let β := uIT - hRIH
      let A := treeSystemMatrix T α
      let b := realImagVec β
      let x := (Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ b)
      symmMatrixOfParams T (fun i ↦ x (Sum.inl i)) (fun e ↦ x (Sum.inr e)) := by
  unfold algBDesign; rfl

/-- Symmetry of the susceptance matrix produced by `algBDesign`. -/
theorem algBDesign_isSymm {N : ℕ} (T : SimpleGraph (Fin N)) [DecidableRel T.Adj] (Z0 : ℝ)
    (uIT hRIH : Fin N → ℂ) :
    (algBDesign T Z0 uIT hRIH).IsSymm := by
  unfold algBDesign
  exact symmMatrixOfParams_isSymm T _ _

/-- Graph support of the susceptance matrix produced by `algBDesign`. -/
theorem algBDesign_isGraphSupported {N : ℕ} (T : SimpleGraph (Fin N)) [DecidableRel T.Adj]
    (Z0 : ℝ) (uIT hRIH : Fin N → ℂ) :
    (algBDesign T Z0 uIT hRIH).IsGraphSupported T := by
  unfold algBDesign
  exact symmMatrixOfParams_isGraphSupported T _ _

/-- Correctness of Algorithm 1: for any tree $T$ on $N \ge 1$ ports, when
`TreeEdgeNonCollinear T α` holds and $\|\mathbf{u}_{IT}\|_2^2 = \|\hat{\mathbf{h}}_{RI}^H\|_2^2$,
`algBDesign` produces a real symmetric $T$-supported susceptance matrix $\mathbf{B}^*$ satisfying
$\boldsymbol{\Theta}(Z_0, \mathbf{B}^*) \mathbf{u}_{IT} = \hat{\mathbf{h}}_{RI}^H$. -/
theorem algBDesign_cayley_mulVec {N : ℕ} (hN : 0 < N) {T : SimpleGraph (Fin N)}
    [DecidableRel T.Adj] (hT : T.IsTree) (Z0 : ℝ) {uIT hRIH : Fin N → ℂ}
    (hnorm : vecNormSq uIT = vecNormSq hRIH)
    (hnc : TreeEdgeNonCollinear T ((Complex.I * (Z0 : ℂ)) • (uIT + hRIH))) :
    cayleyScattering Z0 (algBDesign T Z0 uIT hRIH) *ᵥ uIT = hRIH := by
  obtain ⟨hAtA_unit, x₀, hx₀, _⟩ :=
    exists_unique_treeSystem_solution hN hT hnc (sum_im_star_mul_eq_zero Z0 hnorm)
  rw [cayleyScattering_mulVec_eq_iff Z0 (algBDesign_isSymm T Z0 uIT hRIH)]
  unfold algBDesign
  dsimp only
  set α := (Complex.I * (Z0 : ℂ)) • (uIT + hRIH)
  set β := uIT - hRIH
  set A := treeSystemMatrix T α
  set b := realImagVec β
  have hx_eq : (Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ b) = x₀ := by
    rw [← hx₀, Matrix.mulVec_mulVec x₀ Aᵀ A, Matrix.mulVec_mulVec x₀ (Aᵀ * A)⁻¹ (Aᵀ * A),
      Matrix.nonsing_inv_mul _ hAtA_unit, Matrix.one_mulVec]
  rw [hx_eq, ← treeSystemMatrix_mulVec_eq_iff]
  exact hx₀

/-- Uniqueness of the Algorithm 1 susceptance matrix (`main.tex:777-783`): under
`TreeEdgeNonCollinear T α` and $\|\mathbf{u}_{IT}\|_2^2 = \|\hat{\mathbf{h}}_{RI}^H\|_2^2$, any
real symmetric $T$-supported matrix $\mathbf{B}$ solving
$\boldsymbol{\Theta}(Z_0, \mathbf{B}) \mathbf{u}_{IT} = \hat{\mathbf{h}}_{RI}^H$ equals
`algBDesign T Z0 uIT hRIH`. -/
theorem algBDesign_unique {N : ℕ} (hN : 0 < N) {T : SimpleGraph (Fin N)} [DecidableRel T.Adj]
    (hT : T.IsTree) (Z0 : ℝ) {uIT hRIH : Fin N → ℂ} (hnorm : vecNormSq uIT = vecNormSq hRIH)
    (hnc : TreeEdgeNonCollinear T ((Complex.I * (Z0 : ℂ)) • (uIT + hRIH)))
    {B : Matrix (Fin N) (Fin N) ℝ} (hB : B.IsSymm) (hsupp : B.IsGraphSupported T)
    (hΘ : cayleyScattering Z0 B *ᵥ uIT = hRIH) :
    B = algBDesign T Z0 uIT hRIH := by
  obtain ⟨d, w, rfl⟩ := exists_symmMatrixOfParams hB hsupp
  obtain ⟨hAtA_unit, x₀, hx₀, hx_uniq⟩ :=
    exists_unique_treeSystem_solution hN hT hnc (sum_im_star_mul_eq_zero Z0 hnorm)
  have hB_eq :
      ofRealMatrix (symmMatrixOfParams T d w) *ᵥ
        ((Complex.I * (Z0 : ℂ)) • (uIT + hRIH)) = uIT - hRIH :=
    (cayleyScattering_mulVec_eq_iff Z0 hB uIT hRIH).mp hΘ
  let x : Fin N ⊕ T.edgeSet → ℝ := Sum.elim d w
  have hx_sol :
      treeSystemMatrix T ((Complex.I * (Z0 : ℂ)) • (uIT + hRIH)) *ᵥ x =
        realImagVec (uIT - hRIH) :=
    (treeSystemMatrix_mulVec_eq_iff T _ _ x).mpr hB_eq
  have hx_eq_x₀ : x = x₀ := hx_uniq x hx_sol
  set α := (Complex.I * (Z0 : ℂ)) • (uIT + hRIH)
  set β := uIT - hRIH
  set A := treeSystemMatrix T α
  set b := realImagVec β
  have hx_pinv : (Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ b) = x₀ := by
    rw [← hx₀, Matrix.mulVec_mulVec x₀ Aᵀ A, Matrix.mulVec_mulVec x₀ (Aᵀ * A)⁻¹ (Aᵀ * A),
      Matrix.nonsing_inv_mul _ hAtA_unit, Matrix.one_mulVec]
  have hx_match : x = (Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ b) := hx_eq_x₀.trans hx_pinv.symm
  rw [algBDesign_def]
  dsimp only
  congr 1
  · ext i; exact congrFun hx_match (Sum.inl i)
  · ext e; exact congrFun hx_match (Sum.inr e)

end RankAndSolvability

section ChannelDesign

private lemma mul_star_eq_normSq (z : ℂ) : z * star z = (Complex.normSq z : ℂ) := by
  apply Complex.ext <;> simp [Complex.normSq_apply]; ring

private lemma normSq_star_eq (z : ℂ) : Complex.normSq (star z) = Complex.normSq z := by
  simp [Complex.normSq_apply]

/-- Normalized conjugate channel vector
$\hat{\mathbf{h}}_{RI}^H = \mathbf{h}_{RI}^H / \|\mathbf{h}_{RI}\|_2 \in \mathbb{C}^N$
(\eqref{eq:optimal fully}). -/
@[expose] noncomputable def unitConjRowVec {N : ℕ} (hRI : Matrix (Fin 1) (Fin N) ℂ) : Fin N → ℂ :=
  fun k ↦ star (hRI 0 k) / (Real.sqrt (vecNormSq (hRI 0)) : ℂ)

/-- Entry evaluation of `unitConjRowVec`. -/
@[simp]
theorem unitConjRowVec_apply {N : ℕ} (hRI : Matrix (Fin 1) (Fin N) ℂ) (k : Fin N) :
    unitConjRowVec hRI k = star (hRI 0 k) / (Real.sqrt (vecNormSq (hRI 0)) : ℂ) := rfl

/-- Unit $\ell^2$-norm property $\|\hat{\mathbf{h}}_{RI}^H\|_2^2 = 1$ when
$\|\mathbf{h}_{RI}\|_2^2 > 0$. -/
theorem vecNormSq_unitConjRowVec {N : ℕ} {hRI : Matrix (Fin 1) (Fin N) ℂ}
    (hpos : 0 < vecNormSq (hRI 0)) :
    vecNormSq (unitConjRowVec hRI) = 1 := by
  let ρ : ℝ := vecNormSq (hRI 0)
  have hsqrt_sq : Real.sqrt ρ ^ 2 = ρ := Real.sq_sqrt hpos.le
  rw [vecNormSq_def]
  have hsum : ∑ k : Fin N, Complex.normSq (unitConjRowVec hRI k) = ρ / ρ := by
    simp only [unitConjRowVec, Complex.normSq_div, normSq_star_eq, Complex.normSq_ofReal, ← sq,
      ← Finset.sum_div]
    rw [hsqrt_sq, ← vecNormSq_def]
  rw [hsum, div_self hpos.ne']

/-- End-to-end channel-input Algorithm 1 (`\label{alg:B-design}`, `main.tex:757-772`): extracts
the dominant unit left singular vector $\mathbf{u}_{IT}$ of $\mathbf{H}_{IT}$ and normalized
conjugate channel vector $\hat{\mathbf{h}}_{RI}^H$, and computes $\mathbf{B}^*$ via
`algBDesign`. -/
@[expose] noncomputable def algBDesignFromChannel {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (T : SimpleGraph (Fin N)) [DecidableRel T.Adj] (Z0 : ℝ)
    (hRI : Matrix (Fin 1) (Fin N) ℂ) (HIT : Matrix (Fin N) (Fin M) ℂ) :
    Matrix (Fin N) (Fin N) ℝ :=
  algBDesign T Z0 (dominantLeftSingularVec hN hM HIT) (unitConjRowVec hRI)

/-- Unfolding lemma for `algBDesignFromChannel`. -/
theorem algBDesignFromChannel_def {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (T : SimpleGraph (Fin N)) [DecidableRel T.Adj] (Z0 : ℝ)
    (hRI : Matrix (Fin 1) (Fin N) ℂ) (HIT : Matrix (Fin N) (Fin M) ℂ) :
    algBDesignFromChannel hN hM T Z0 hRI HIT =
      algBDesign T Z0 (dominantLeftSingularVec hN hM HIT) (unitConjRowVec hRI) := rfl

/-- End-to-end optimality and uniqueness of `algBDesignFromChannel` (`\label{alg:B-design}`,
`main.tex:757-772`): when $\mathbf{h}_{RI} \ne 0$ and `TreeEdgeNonCollinear` holds at
$(\mathbf{u}_{IT}, \hat{\mathbf{h}}_{RI}^H)$, Algorithm 1 produces the unique real symmetric
$T$-supported susceptance matrix achieving $\bar{P}_R$ with the dominant right singular
precoder. -/
theorem algBDesignFromChannel_optimal {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {T : SimpleGraph (Fin N)} [DecidableRel T.Adj] (hT : T.IsTree) (Z0 : ℝ)
    {hRI : Matrix (Fin 1) (Fin N) ℂ} (hhRI : 0 < vecNormSq (hRI 0))
    (HIT : Matrix (Fin N) (Fin M) ℂ)
    (hnc : TreeEdgeNonCollinear T
      ((Complex.I * (Z0 : ℂ)) • (dominantLeftSingularVec hN hM HIT + unitConjRowVec hRI))) :
    let B := algBDesignFromChannel hN hM T Z0 hRI HIT
    B.IsSymm ∧ B.IsGraphSupported T ∧
      (∀ PT : ℝ, 0 ≤ PT →
        receivedPower PT hRI (cayleyScattering Z0 B) HIT (dominantRightSingularVec hN hM HIT) =
          receivedPowerUpperBound PT hRI HIT) ∧
      (∀ B' : Matrix (Fin N) (Fin N) ℝ, B'.IsSymm → B'.IsGraphSupported T →
        cayleyScattering Z0 B' *ᵥ dominantLeftSingularVec hN hM HIT = unitConjRowVec hRI →
          B' = B) := by
  let u := dominantLeftSingularVec hN hM HIT
  let v := unitConjRowVec hRI
  let w := dominantRightSingularVec hN hM HIT
  let B := algBDesign T Z0 u v
  have hnorm : vecNormSq u = vecNormSq v :=
    (vecNormSq_dominantLeftSingularVec hN hM HIT).trans (vecNormSq_unitConjRowVec hhRI).symm
  have hΘu : cayleyScattering Z0 B *ᵥ u = v := algBDesign_cayley_mulVec hN hT Z0 hnorm hnc
  refine ⟨algBDesign_isSymm T Z0 u v, algBDesign_isGraphSupported T Z0 u v, ?_, ?_⟩
  · intro PT _
    let σ : ℝ := ‖HIT.toEuclideanLin.toContinuousLinearMap‖
    let ρ : ℝ := vecNormSq (hRI 0)
    have hsqrt_sq : Real.sqrt ρ ^ 2 = ρ := Real.sq_sqrt hhRI.le
    have hsqrt_ne : (Real.sqrt ρ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr ((Real.sqrt_ne_zero hhRI.le).mpr hhRI.ne')
    have hv_inner : ∑ k : Fin N, hRI 0 k * v k = (Real.sqrt ρ : ℂ) := by
      have hsum : ∑ k : Fin N, hRI 0 k * v k = (ρ : ℂ) / (Real.sqrt ρ : ℂ) := by
        simp only [v, unitConjRowVec, mul_div_assoc', ← Finset.sum_div]
        congr 1
        dsimp only [ρ]
        rw [vecNormSq_def, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun k _ ↦ mul_star_eq_normSq (hRI 0 k)
      rw [hsum]
      calc
        (ρ : ℂ) / (Real.sqrt ρ : ℂ) =
            ((Real.sqrt ρ : ℂ) * (Real.sqrt ρ : ℂ)) / (Real.sqrt ρ : ℂ) := by
          congr 1; rw [← Complex.ofReal_mul, Real.mul_self_sqrt hhRI.le]
        _ = (Real.sqrt ρ : ℂ) := mul_div_cancel_right₀ _ hsqrt_ne
    have hchannel :
        ((misoChannel hRI (cayleyScattering Z0 B) HIT) *ᵥ w) 0 =
          (σ : ℂ) * (Real.sqrt ρ : ℂ) := by
      calc
        ((misoChannel hRI (cayleyScattering Z0 B) HIT) *ᵥ w) 0 =
            (hRI *ᵥ (cayleyScattering Z0 B *ᵥ (HIT *ᵥ w))) 0 := by
          simp only [misoChannel_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
        _ = (σ : ℂ) * (∑ k : Fin N, hRI 0 k * v k) := by
          rw [mulVec_dominantRightSingularVec hN hM HIT, Matrix.mulVec_smul, hΘu,
            Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_apply, dotProduct]
          simp only [Matrix.row_apply]
          rfl
        _ = (σ : ℂ) * (Real.sqrt ρ : ℂ) := by rw [hv_inner]
    change receivedPower PT hRI (cayleyScattering Z0 B) HIT w = receivedPowerUpperBound PT hRI HIT
    rw [receivedPower_def, receivedPowerUpperBound_def, hchannel]
    simp only [Complex.normSq_mul, Complex.normSq_ofReal, ← sq, hsqrt_sq]
    ring
  · intro B' hB' hsupp' hΘ'
    exact algBDesign_unique hN hT Z0 hnorm hnc hB' hsupp' hΘ'

end ChannelDesign

section GenericOptimality

/-- Openness of the edge non-collinearity condition `TreeEdgeNonCollinear T α`
(`main.tex:1291-1292`). -/
theorem isOpen_treeEdgeNonCollinear {N : ℕ} (T : SimpleGraph (Fin N)) :
    IsOpen {α : Fin N → ℂ | TreeEdgeNonCollinear T α} := by
  classical
  have heq :
      {α : Fin N → ℂ | TreeEdgeNonCollinear T α} =
        (⋂ v : Fin N, {α : Fin N → ℂ | α v ≠ 0}) ∩
          ⋂ e : Fin N × Fin N,
            if T.Adj e.1 e.2 then {α : Fin N → ℂ | (star (α e.1) * α e.2).im ≠ 0}
            else Set.univ := by
    ext α
    simp only [Set.mem_ofPred_eq, treeEdgeNonCollinear_iff, Set.mem_inter_iff, Set.mem_iInter,
      Prod.forall]
    refine and_congr_right' ⟨fun h u v ↦ ?_, fun h u v hadj ↦ ?_⟩
    · split_ifs with hadj
      · exact h u v hadj
      · exact Set.mem_univ _
    · have hu := h u v
      simp only [hadj, ↓reduceIte, Set.mem_ofPred_eq] at hu
      exact hu
  rw [heq]
  refine IsOpen.inter (isOpen_iInter_of_finite fun v ↦ isOpen_ne.preimage (continuous_apply v))
    (isOpen_iInter_of_finite fun e ↦ ?_)
  split_ifs
  · exact isOpen_ne.preimage
      (Complex.continuous_im.comp
        ((continuous_star.comp (continuous_apply e.1)).mul (continuous_apply e.2)))
  · exact isOpen_univ

/-- Openness of the channel-domain non-collinearity locus where $\mathbf{h}_{RI} \ne 0$ and
`TreeEdgeNonCollinear` holds at $(\mathbf{u}_{IT}, \hat{\mathbf{h}}_{RI}^H)$
(`main.tex:1291-1292`). -/
theorem isOpen_treeEdgeNonCollinear_channel {N : ℕ} (T : SimpleGraph (Fin N)) (Z0 : ℝ)
    (uIT : Fin N → ℂ) :
    IsOpen {hRI : Matrix (Fin 1) (Fin N) ℂ |
      0 < vecNormSq (hRI 0) ∧
        TreeEdgeNonCollinear T ((Complex.I * (Z0 : ℂ)) • (uIT + unitConjRowVec hRI))} := by
  have hcont_normSq : Continuous fun hRI : Matrix (Fin 1) (Fin N) ℂ ↦ vecNormSq (hRI 0) := by
    simp_rw [vecNormSq_def]
    refine Finset.induction_on (Finset.univ : Finset (Fin N)) (by simp [continuous_const]) ?_
    intro a s ha ih
    have hsplit :
        (fun hRI : Matrix (Fin 1) (Fin N) ℂ ↦ ∑ i ∈ insert a s, Complex.normSq (hRI 0 i)) =
          fun hRI : Matrix (Fin 1) (Fin N) ℂ ↦
            Complex.normSq (hRI 0 a) + ∑ i ∈ s, Complex.normSq (hRI 0 i) := by
      funext hRI
      exact Finset.sum_insert ha
    rw [hsplit]
    exact (Complex.continuous_normSq.comp ((continuous_apply a).comp (continuous_apply 0))).add ih
  let U : Set (Matrix (Fin 1) (Fin N) ℂ) := {hRI | 0 < vecNormSq (hRI 0)}
  have hU_open : IsOpen U := isOpen_lt continuous_const hcont_normSq
  let Φ : Matrix (Fin 1) (Fin N) ℂ → Fin N → ℂ :=
    fun hRI ↦ (Complex.I * (Z0 : ℂ)) • (uIT + unitConjRowVec hRI)
  have hΦ_cont : ContinuousOn Φ U := by
    rw [continuousOn_pi]
    intro k
    have h1 : Continuous fun hRI : Matrix (Fin 1) (Fin N) ℂ ↦ star (hRI 0 k) :=
      continuous_star.comp ((continuous_apply k).comp (continuous_apply 0))
    have h2 : Continuous fun hRI : Matrix (Fin 1) (Fin N) ℂ ↦
        (Real.sqrt (vecNormSq (hRI 0)) : ℂ) :=
      Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp hcont_normSq)
    have hdiv : ContinuousOn (fun hRI : Matrix (Fin 1) (Fin N) ℂ ↦ unitConjRowVec hRI k) U := by
      refine h1.continuousOn.div h2.continuousOn fun hRI hhRI ↦ ?_
      exact Complex.ofReal_ne_zero.mpr ((Real.sqrt_ne_zero hhRI.le).mpr hhRI.ne')
    exact continuous_const.continuousOn.mul (continuous_const.continuousOn.add hdiv)
  exact hΦ_cont.isOpen_inter_preimage hU_open (isOpen_treeEdgeNonCollinear T)

private noncomputable def cayleyUnit (t : ℝ) : ℂ :=
  ((1 : ℂ) + Complex.I * (t : ℂ)) / ((1 : ℂ) - Complex.I * (t : ℂ))

private lemma cayleyUnit_denom_ne_zero (t : ℝ) : (1 : ℂ) - Complex.I * (t : ℂ) ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp at hre

private lemma normSq_cayleyUnit (t : ℝ) : Complex.normSq (cayleyUnit t) = 1 := by
  rw [cayleyUnit, Complex.normSq_div]
  have h1 : Complex.normSq ((1 : ℂ) + Complex.I * (t : ℂ)) = 1 + t ^ 2 := by
    simp [Complex.normSq_apply]; ring
  have h2 : Complex.normSq ((1 : ℂ) - Complex.I * (t : ℂ)) = 1 + t ^ 2 := by
    simp [Complex.normSq_apply]; ring
  rw [h1, h2, div_self (by positivity)]

private lemma norm_cayleyUnit_sub_one_le (t : ℝ) : ‖cayleyUnit t - 1‖ ≤ 2 * |t| := by
  have hd : (1 : ℂ) - Complex.I * (t : ℂ) ≠ 0 := cayleyUnit_denom_ne_zero t
  have hsub : cayleyUnit t - 1 = (2 * Complex.I * (t : ℂ)) / ((1 : ℂ) - Complex.I * (t : ℂ)) := by
    rw [cayleyUnit, div_sub_one hd]
    congr 1; ring
  rw [hsub, norm_div]
  have hnum : ‖2 * Complex.I * (t : ℂ)‖ = 2 * |t| := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
  have hden : (1 : ℝ) ≤ ‖(1 : ℂ) - Complex.I * (t : ℂ)‖ := by
    calc
      (1 : ℝ) = ((1 : ℂ) - Complex.I * (t : ℂ)).re := by simp
      _ ≤ |((1 : ℂ) - Complex.I * (t : ℂ)).re| := le_abs_self _
      _ ≤ ‖(1 : ℂ) - Complex.I * (t : ℂ)‖ := Complex.abs_re_le_norm _
  rw [hnum]
  exact div_le_self (by positivity) hden

private lemma cayleyUnit_sub_one_mul_im (t : ℝ) (a : ℂ) :
    ((cayleyUnit t - 1) * a).im = (2 * t / (1 + t ^ 2)) * (a.re - t * a.im) := by
  have hd : (1 : ℂ) - Complex.I * (t : ℂ) ≠ 0 := cayleyUnit_denom_ne_zero t
  have hsub :
      (cayleyUnit t - 1) * a =
        ((2 * Complex.I * (t : ℂ) * ((1 : ℂ) + Complex.I * (t : ℂ))) * a) /
          ((1 + t ^ 2 : ℝ) : ℂ) := by
    have hmul :
        ((1 : ℂ) - Complex.I * (t : ℂ)) * ((1 : ℂ) + Complex.I * (t : ℂ)) =
          ((1 + t ^ 2 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [sq]
    rw [cayleyUnit, div_sub_one hd, ← hmul]
    have hnum :
        (1 : ℂ) + Complex.I * (t : ℂ) - ((1 : ℂ) - Complex.I * (t : ℂ)) =
          2 * Complex.I * (t : ℂ) := by ring
    have hden2 : (1 : ℂ) + Complex.I * (t : ℂ) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp at hre
    rw [hnum, div_mul_eq_mul_div, ← mul_div_mul_right _ _ hden2]
    congr 1
    ring
  rw [hsub, Complex.div_ofReal_im]
  simp only [Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.one_re,
    Complex.one_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofNat, Complex.im_ofNat]
  ring

private lemma exists_unit_circle_perturb {wNbr uV z₀ : ℂ} (hw : wNbr ≠ 0) (hz₀ : z₀ ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ z : ℂ, Complex.normSq z = Complex.normSq z₀ ∧ ‖z - z₀‖ < ε ∧
      (star wNbr * (uV + z)).im ≠ 0 := by
  by_cases h0 : (star wNbr * (uV + z₀)).im ≠ 0
  · exact ⟨z₀, rfl, by simpa using hε, h0⟩
  · push Not at h0
    let a : ℂ := star wNbr * z₀
    have ha : a ≠ 0 := mul_ne_zero (star_ne_zero.mpr hw) hz₀
    let t₁ : ℝ := ε / (4 * ‖z₀‖ + 1)
    have ht₁_pos : 0 < t₁ := by positivity
    have hcheck :
        ∀ t : ℝ, 0 < t → t ≤ 2 * t₁ → a.re - t * a.im ≠ 0 →
          ∃ z : ℂ, Complex.normSq z = Complex.normSq z₀ ∧ ‖z - z₀‖ < ε ∧
            (star wNbr * (uV + z)).im ≠ 0 := by
      intro t ht_pos ht_le ht_ne
      refine ⟨cayleyUnit t * z₀, ?_, ?_, ?_⟩
      · rw [Complex.normSq_mul, normSq_cayleyUnit, one_mul]
      · have hdiff : cayleyUnit t * z₀ - z₀ = (cayleyUnit t - 1) * z₀ := by ring
        rw [hdiff, norm_mul]
        calc
          ‖cayleyUnit t - 1‖ * ‖z₀‖ ≤ (2 * |t|) * ‖z₀‖ :=
            mul_le_mul_of_nonneg_right (norm_cayleyUnit_sub_one_le t) (norm_nonneg z₀)
          _ = 2 * t * ‖z₀‖ := by rw [abs_of_pos ht_pos]
          _ ≤ 4 * t₁ * ‖z₀‖ := by nlinarith [norm_nonneg z₀]
          _ < ε := by
            dsimp only [t₁]
            have hden : 0 < 4 * ‖z₀‖ + 1 := by positivity
            have hrw : 4 * (ε / (4 * ‖z₀‖ + 1)) * ‖z₀‖ = (4 * ‖z₀‖ * ε) / (4 * ‖z₀‖ + 1) := by
              ring
            rw [hrw, div_lt_iff₀ hden]
            nlinarith [norm_nonneg z₀]
      · have hid :
            star wNbr * (uV + cayleyUnit t * z₀) =
              star wNbr * (uV + z₀) + (cayleyUnit t - 1) * a := by
          dsimp only [a]; ring
        rw [hid, Complex.add_im, h0, zero_add, cayleyUnit_sub_one_mul_im]
        exact mul_ne_zero (div_ne_zero (by positivity) (by positivity)) ht_ne
    by_cases h1 : a.re - t₁ * a.im ≠ 0
    · exact hcheck t₁ ht₁_pos (by linarith) h1
    · push Not at h1
      refine hcheck (2 * t₁) (by linarith) le_rfl fun h2 ↦ ha ?_
      have him0 : a.im = 0 := by
        have hsub : t₁ * a.im = 0 := by linarith
        exact (mul_eq_zero.mp hsub).resolve_left ht₁_pos.ne'
      have hre0 : a.re = 0 := by linarith
      exact Complex.ext hre0 him0

private lemma exists_all_nonzero_unit_sphere {N : ℕ} (hN : 0 < N) {v₀ : Fin N → ℂ}
    (hv₀ : vecNormSq v₀ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ v₁ : Fin N → ℂ, vecNormSq v₁ = 1 ∧ (∀ k : Fin N, ‖v₁ k - v₀ k‖ < ε) ∧
      ∀ k : Fin N, v₁ k ≠ 0 := by
  let δ : ℝ := min (ε / (4 * ((N : ℝ) + 1))) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_half : δ ≤ 1 / 2 := min_le_right _ _
  let w : Fin N → ℂ := fun k ↦ if v₀ k = 0 then ((δ : ℝ) : ℂ) else v₀ k
  have hw_ne : ∀ k : Fin N, w k ≠ 0 := by
    intro k
    dsimp only [w]
    split_ifs with hk
    · exact Complex.ofReal_ne_zero.mpr hδ_pos.ne'
    · exact hk
  have hw_dist : ∀ k : Fin N, ‖w k - v₀ k‖ ≤ δ := by
    intro k
    dsimp only [w]
    split_ifs with hk
    · simp [hk, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ_pos]
    · simp [hδ_pos.le]
  have hw_pos : 0 < vecNormSq w := by
    rw [vecNormSq_def]
    refine lt_of_lt_of_le (Complex.normSq_pos.mpr (hw_ne ⟨0, hN⟩)) ?_
    exact Finset.single_le_sum (fun k _ ↦ Complex.normSq_nonneg (w k)) (Finset.mem_univ _)
  let s : ℝ := Real.sqrt (vecNormSq w)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hw_pos
  have hs_sq : s ^ 2 = vecNormSq w := Real.sq_sqrt hw_pos.le
  let v₁ : Fin N → ℂ := fun k ↦ w k / (s : ℂ)
  have hs_close : |s - 1| ≤ 3 * (N : ℝ) * δ := by
    have hterm : ∀ k : Fin N, |Complex.normSq (w k) - Complex.normSq (v₀ k)| ≤ 3 * δ := by
      intro k
      have hv0_le : ‖v₀ k‖ ≤ 1 := by
        have h1 : ‖v₀ k‖ ^ 2 ≤ 1 := by
          rw [← Complex.normSq_eq_norm_sq, ← hv₀, vecNormSq_def]
          exact Finset.single_le_sum (fun j _ ↦ Complex.normSq_nonneg (v₀ j)) (Finset.mem_univ k)
        nlinarith [norm_nonneg (v₀ k)]
      have hw_le : ‖w k‖ ≤ 2 := by
        have htri : ‖w k‖ ≤ ‖v₀ k‖ + ‖w k - v₀ k‖ := by
          simpa [sub_add_cancel] using norm_add_le (v₀ k) (w k - v₀ k)
        linarith [hw_dist k]
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
        show ‖w k‖ ^ 2 - ‖v₀ k‖ ^ 2 = (‖w k‖ - ‖v₀ k‖) * (‖w k‖ + ‖v₀ k‖) by ring, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ ‖w k‖ + ‖v₀ k‖)]
      calc
        |‖w k‖ - ‖v₀ k‖| * (‖w k‖ + ‖v₀ k‖) ≤ ‖w k - v₀ k‖ * (‖w k‖ + ‖v₀ k‖) :=
          mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _) (by positivity)
        _ ≤ ‖w k - v₀ k‖ * (2 + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg (w k - v₀ k))
        _ ≤ δ * (2 + 1) := mul_le_mul_of_nonneg_right (hw_dist k) (by norm_num : (0 : ℝ) ≤ 2 + 1)
        _ = 3 * δ := by ring
    have hsq_diff : |s ^ 2 - 1| ≤ 3 * (N : ℝ) * δ := by
      rw [hs_sq, ← hv₀, vecNormSq_def, vecNormSq_def, ← Finset.sum_sub_distrib]
      calc
        |∑ k : Fin N, (Complex.normSq (w k) - Complex.normSq (v₀ k))| ≤
            ∑ k : Fin N, |Complex.normSq (w k) - Complex.normSq (v₀ k)| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin N, 3 * δ := Finset.sum_le_sum fun k _ ↦ hterm k
        _ = 3 * (N : ℝ) * δ := by simp [mul_assoc, mul_left_comm]
    calc
      |s - 1| ≤ |s - 1| * (s + 1) := le_mul_of_one_le_right (abs_nonneg _) (by linarith)
      _ = |s ^ 2 - 1| := by
        rw [← abs_of_pos (by linarith : 0 < s + 1), ← abs_mul]
        congr 1; ring
      _ ≤ 3 * (N : ℝ) * δ := hsq_diff
  refine ⟨v₁, ?_, ?_, fun k ↦ div_ne_zero (hw_ne k) (Complex.ofReal_ne_zero.mpr hs_pos.ne')⟩
  · rw [vecNormSq_def]
    have hsum : ∑ k : Fin N, Complex.normSq (v₁ k) = vecNormSq w / vecNormSq w := by
      simp only [v₁, Complex.normSq_div, Complex.normSq_ofReal, ← sq, ← Finset.sum_div]
      rw [hs_sq, ← vecNormSq_def]
    rw [hsum, div_self hw_pos.ne']
  · intro k
    have hwk_le : ‖w k‖ ≤ s := by
      have h1 : ‖w k‖ ^ 2 ≤ s ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, hs_sq, vecNormSq_def]
        exact Finset.single_le_sum (fun j _ ↦ Complex.normSq_nonneg (w j)) (Finset.mem_univ k)
      nlinarith [norm_nonneg (w k)]
    have hv1_w : ‖v₁ k - w k‖ ≤ |s - 1| := by
      have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
      have hdiff : v₁ k - w k = w k * (((1 - s : ℝ) : ℂ) / (s : ℂ)) := by
        dsimp only [v₁]
        rw [Complex.ofReal_sub, Complex.ofReal_one]
        field_simp [hs0]
      rw [hdiff, norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos hs_pos, abs_sub_comm]
      rw [← mul_div_assoc, div_le_iff₀ hs_pos, mul_comm |s - 1| s]
      exact mul_le_mul_of_nonneg_right hwk_le (abs_nonneg _)
    have htri : ‖v₁ k - v₀ k‖ ≤ ‖v₁ k - w k‖ + ‖w k - v₀ k‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (v₁ k - w k) (w k - v₀ k)
    calc
      ‖v₁ k - v₀ k‖ ≤ 3 * (N : ℝ) * δ + δ := by linarith [hv1_w, hs_close, hw_dist k]
      _ = δ * (3 * (N : ℝ) + 1) := by ring
      _ ≤ (ε / (4 * ((N : ℝ) + 1))) * (3 * (N : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith

private lemma isTree_comap_succAbove {m : ℕ} {T : SimpleGraph (Fin (m + 2))} (hT : T.IsTree)
    {v u : Fin (m + 2)} [Fintype ↑(T.neighborSet v)] (hu_set : T.neighborFinset v = {u}) :
    (T.comap v.succAbove).IsTree := by
  let e : Fin (m + 1) ≃ {w : Fin (m + 2) // w ≠ v} :=
    Equiv.ofBijective
      (fun i : Fin (m + 1) ↦
        (⟨v.succAbove i, Fin.succAbove_ne v i⟩ : {w : Fin (m + 2) // w ≠ v}))
      ⟨fun _ _ h ↦ Fin.succAbove_right_injective (congrArg Subtype.val h),
       fun ⟨w, hw⟩ ↦ by obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hw; exact ⟨i, rfl⟩⟩
  have hInd_conn : (T.induce {v}ᶜ).Connected :=
    hT.connected.induce_compl_singleton_of_degree_eq_one
      (by rw [← SimpleGraph.card_neighborFinset_eq_degree, hu_set, Finset.card_singleton])
  refine ⟨⟨fun i j ↦ ?_⟩,
    hT.isAcyclic.comap ⟨v.succAbove, fun h ↦ h⟩ Fin.succAbove_right_injective⟩
  obtain ⟨w⟩ :=
    hInd_conn ⟨v.succAbove i, Fin.succAbove_ne v i⟩ ⟨v.succAbove j, Fin.succAbove_ne v j⟩
  let hom : (T.induce {v}ᶜ) →g T.comap v.succAbove :=
    { toFun := fun z ↦ e.symm z
      map_rel' := by
        intro z₁ z₂ hadj
        change T.Adj (v.succAbove (e.symm z₁)) (v.succAbove (e.symm z₂))
        have hz1 : v.succAbove (e.symm z₁) = z₁.1 := congrArg Subtype.val (e.apply_symm_apply z₁)
        have hz2 : v.succAbove (e.symm z₂) = z₂.1 := congrArg Subtype.val (e.apply_symm_apply z₂)
        rw [hz1, hz2]
        exact hadj }
  exact ⟨(w.map hom).copy (e.symm_apply_apply i) (e.symm_apply_apply j)⟩

private lemma exists_unit_sphere_treeEdgeNonCollinear :
    ∀ {m : ℕ} {T : SimpleGraph (Fin (m + 1))} (_ : T.IsTree) (u v₁ : Fin (m + 1) → ℂ)
      (_ : ∀ k, v₁ k ≠ 0) {ε : ℝ} (_ : 0 < ε),
      ∃ v : Fin (m + 1) → ℂ,
        vecNormSq v = vecNormSq v₁ ∧ (∀ k, ‖v k - v₁ k‖ < ε) ∧ TreeEdgeNonCollinear T (u + v)
  | 0, T, _, u, v₁, hv₁_ne, ε, hε => by
    by_cases h0 : u 0 + v₁ 0 ≠ 0
    · refine ⟨v₁, rfl, fun k ↦ by fin_cases k; simpa using hε, ⟨fun k ↦ by fin_cases k; exact h0,
        fun a b hadj ↦ ?_⟩⟩
      have hab : a = b := Fin.ext (by omega)
      exact False.elim (T.loopless.irrefl a (hab ▸ hadj))
    · push Not at h0
      let t : ℝ := ε / (4 * ‖v₁ 0‖ + 1)
      have ht_pos : 0 < t := by positivity
      let v : Fin 1 → ℂ := fun _ ↦ cayleyUnit t * v₁ 0
      have hv0_ne : (u + v) 0 ≠ 0 := by
        have hcalc : (u + v) 0 = (cayleyUnit t - 1) * v₁ 0 := by
          simp only [Pi.add_apply, v]; linear_combination h0
        rw [hcalc]
        refine mul_ne_zero (fun h1 ↦ ?_) (hv₁_ne 0)
        have him := cayleyUnit_sub_one_mul_im t 1
        rw [h1, zero_mul, Complex.zero_im] at him
        have hne : (2 * t / (1 + t ^ 2)) * ((1 : ℂ).re - t * (1 : ℂ).im) ≠ 0 := by
          simp only [Complex.one_re, Complex.one_im, mul_zero, sub_zero, mul_one]
          positivity
        exact hne him.symm
      refine ⟨v, ?_, ?_, ⟨fun k ↦ by fin_cases k; exact hv0_ne, fun a b hadj ↦ ?_⟩⟩
      · simp [vecNormSq_def, v, Complex.normSq_mul, normSq_cayleyUnit]
      · intro k
        fin_cases k
        have hdiff : v 0 - v₁ 0 = (cayleyUnit t - 1) * v₁ 0 := by dsimp [v]; ring
        change ‖v 0 - v₁ 0‖ < ε
        rw [hdiff, norm_mul]
        calc
          ‖cayleyUnit t - 1‖ * ‖v₁ 0‖ ≤ (2 * |t|) * ‖v₁ 0‖ :=
            mul_le_mul_of_nonneg_right (norm_cayleyUnit_sub_one_le t) (norm_nonneg _)
          _ = 2 * t * ‖v₁ 0‖ := by rw [abs_of_pos ht_pos]
          _ < ε := by
            dsimp only [t]
            have hden : 0 < 4 * ‖v₁ 0‖ + 1 := by positivity
            have hrw : 2 * (ε / (4 * ‖v₁ 0‖ + 1)) * ‖v₁ 0‖ =
                (2 * ‖v₁ 0‖ * ε) / (4 * ‖v₁ 0‖ + 1) := by
              ring
            rw [hrw, div_lt_iff₀ hden]
            nlinarith [norm_nonneg (v₁ 0)]
      · have hab : a = b := Fin.ext (by omega)
        exact False.elim (T.loopless.irrefl a (hab ▸ hadj))
  | m + 1, T, hT, u, v₁, hv₁_ne, ε, hε => by
    classical
    obtain ⟨v, hdeg⟩ := hT.exists_vert_degree_one_of_nontrivial
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_one] at hdeg
    obtain ⟨uNbr, hu_set⟩ := hdeg
    have hvu_adj : T.Adj v uNbr :=
      (SimpleGraph.mem_neighborFinset T v uNbr).mp (hu_set ▸ Finset.mem_singleton_self uNbr)
    have honly : ∀ w : Fin (m + 2), T.Adj v w → w = uNbr := by
      intro w hw
      have hmem : w ∈ T.neighborFinset v := (SimpleGraph.mem_neighborFinset T v w).mpr hw
      rw [hu_set, Finset.mem_singleton] at hmem
      exact hmem
    let T' : SimpleGraph (Fin (m + 1)) := T.comap v.succAbove
    have hT'_tree : T'.IsTree := isTree_comap_succAbove hT hu_set
    let u' : Fin (m + 1) → ℂ := fun i ↦ u (v.succAbove i)
    let v₁' : Fin (m + 1) → ℂ := fun i ↦ v₁ (v.succAbove i)
    obtain ⟨z', hz'_norm, hz'_dist, hnc'⟩ :=
      exists_unit_sphere_treeEdgeNonCollinear hT'_tree u' v₁' (fun i ↦ hv₁_ne (v.succAbove i)) hε
    obtain ⟨iNbr, hiNbr⟩ := Fin.exists_succAbove_eq (T.ne_of_adj hvu_adj).symm
    let wNbr : ℂ := u uNbr + z' iNbr
    have hwNbr : wNbr ≠ 0 := by
      have heq : wNbr = (u' + z') iNbr := by simp [wNbr, u', hiNbr]
      rw [heq]
      exact hnc'.1 iNbr
    obtain ⟨zv, hzv_norm, hzv_dist, hzv_im⟩ :=
      exists_unit_circle_perturb hwNbr (hv₁_ne v) hε
    let z : Fin (m + 2) → ℂ := Fin.insertNth v zv z'
    refine ⟨z, ?_, ?_, ?_⟩
    · rw [vecNormSq_def, Fin.sum_univ_succAbove _ v, vecNormSq_def, Fin.sum_univ_succAbove _ v]
      simp only [z, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, hzv_norm]
      rw [← vecNormSq_def z', hz'_norm, vecNormSq_def v₁']
    · intro k
      by_cases hkv : k = v
      · subst hkv; simpa [z] using hzv_dist
      · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hkv
        simpa [z, v₁'] using hz'_dist i
    · refine ⟨fun k ↦ ?_, fun a b hadj ↦ ?_⟩
      · by_cases hkv : k = v
        · subst hkv
          intro h0
          apply hzv_im
          have huv : u k + zv = 0 := by simpa [z] using h0
          rw [huv, mul_zero, Complex.zero_im]
        · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hkv
          have heq : (u + z) (v.succAbove i) = (u' + z') i := by simp [z, u']
          rw [heq]
          exact hnc'.1 i
      · by_cases hav : a = v
        · subst hav
          have hbu : b = uNbr := honly b hadj
          subst hbu
          have ha_eq : (u + z) a = u a + zv := by simp [z]
          have hb_eq : (u + z) b = wNbr := by
            dsimp only [wNbr]
            rw [← hiNbr]
            simp [z]
          rw [ha_eq, hb_eq]
          intro him0
          apply hzv_im
          have hconj : (star (star (u a + zv) * wNbr)).im = 0 := by
            change (starRingEnd ℂ (star (u a + zv) * wNbr)).im = 0
            rw [Complex.conj_im, him0, neg_zero]
          have hswap : star (star (u a + zv) * wNbr) = star wNbr * (u a + zv) := by
            simp only [star_mul, star_star]
          rwa [hswap] at hconj
        · by_cases hbv : b = v
          · subst hbv
            have hau : a = uNbr := honly a hadj.symm
            subst hau
            have ha_eq : (u + z) a = wNbr := by
              dsimp only [wNbr]
              rw [← hiNbr]
              simp [z]
            have hb_eq : (u + z) b = u b + zv := by simp [z]
            rw [ha_eq, hb_eq]
            exact hzv_im
          · obtain ⟨ia, rfl⟩ := Fin.exists_succAbove_eq hav
            obtain ⟨ib, rfl⟩ := Fin.exists_succAbove_eq hbv
            have ha_eq : (u + z) (v.succAbove ia) = (u' + z') ia := by simp [z, u']
            have hb_eq : (u + z) (v.succAbove ib) = (u' + z') ib := by simp [z, u']
            rw [ha_eq, hb_eq]
            exact hnc'.2 ia ib hadj

private lemma treeEdgeNonCollinear_smul {N : ℕ} {T : SimpleGraph (Fin N)} {c : ℂ} (hc : c ≠ 0)
    {α : Fin N → ℂ} (hnc : TreeEdgeNonCollinear T α) :
    TreeEdgeNonCollinear T (c • α) := by
  refine ⟨fun v ↦ mul_ne_zero hc (hnc.1 v), fun u v hadj ↦ ?_⟩
  have hid :
      star ((c • α) u) * (c • α) v = (Complex.normSq c : ℂ) * (star (α u) * α v) := by
    simp only [Pi.smul_apply, smul_eq_mul, star_mul']
    calc
      star c * star (α u) * (c * α v) = (c * star c) * (star (α u) * α v) := by ring
      _ = (Complex.normSq c : ℂ) * (star (α u) * α v) := by rw [mul_star_eq_normSq]
  rw [hid, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  exact mul_ne_zero (Complex.normSq_pos.mpr hc).ne' (hnc.2 u v hadj)

/-- Density of the channel-domain non-collinearity locus (`main.tex:1291-1292`): for any finite tree
$T$ on $N \ge 1$ ports, $Z_0 \ne 0$, and arbitrary $\mathbf{u}_{IT} \in \mathbb{C}^N$, the set
of channels $\mathbf{h}_{RI} \ne 0$ for which `TreeEdgeNonCollinear` holds at
$(\mathbf{u}_{IT}, \hat{\mathbf{h}}_{RI}^H)$ is dense in $\mathbb{C}^{1 \times N}$. -/
theorem dense_treeEdgeNonCollinear_channel {N : ℕ} (hN : 0 < N) {T : SimpleGraph (Fin N)}
    (hT : T.IsTree) {Z0 : ℝ} (hZ0 : Z0 ≠ 0) (uIT : Fin N → ℂ) :
    Dense {hRI : Matrix (Fin 1) (Fin N) ℂ |
      0 < vecNormSq (hRI 0) ∧
        TreeEdgeNonCollinear T ((Complex.I * (Z0 : ℂ)) • (uIT + unitConjRowVec hRI))} := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  rw [dense_iff_inter_open]
  intro U hU_open ⟨h₀, hh₀_mem⟩
  have hU_pi : IsOpen (Matrix.of ⁻¹' U) := by
    refine hU_open.preimage (continuous_pi fun r ↦ continuous_pi fun c ↦ ?_)
    exact (continuous_apply c).comp (continuous_apply r)
  rw [isOpen_pi_iff] at hU_pi
  obtain ⟨I0, u0, hu0, hsub0⟩ := hU_pi (Matrix.of.symm h₀) hh₀_mem
  have hrow0 : ∃ J0 : Finset (Fin (m + 1)), ∃ v0 : Fin (m + 1) → Set ℂ,
      (∀ c ∈ J0, IsOpen (v0 c) ∧ h₀ 0 c ∈ v0 c) ∧
      ((0 : Fin 1) ∈ I0 → (J0 : Set (Fin (m + 1))).pi v0 ⊆ u0 0) := by
    by_cases h0_in : (0 : Fin 1) ∈ I0
    · obtain ⟨J0, v0, hv0, hsub⟩ := isOpen_pi_iff.mp (hu0 0 h0_in).1 (h₀ 0) (hu0 0 h0_in).2
      exact ⟨J0, v0, hv0, fun _ ↦ hsub⟩
    · exact ⟨∅, fun _ ↦ Set.univ, fun _ h ↦ (Finset.notMem_empty _ h).elim,
        fun h ↦ (h0_in h).elim⟩
  obtain ⟨J0, v0, hv0, hv0_sub⟩ := hrow0
  have hcol : ∀ c : Fin (m + 1), ∃ δc > 0,
      Metric.ball (h₀ 0 c) δc ⊆ if c ∈ J0 then v0 c else Set.univ := by
    intro c
    by_cases hc : c ∈ J0
    · simp only [hc, ↓reduceIte]
      exact Metric.mem_nhds_iff.mp ((hv0 c hc).1.mem_nhds (hv0 c hc).2)
    · simp only [hc, ↓reduceIte]
      exact ⟨1, zero_lt_one, Set.subset_univ _⟩
  choose δc hδc_pos hδc_sub using hcol
  have huniv_ne : (Finset.univ : Finset (Fin (m + 1))).Nonempty := ⟨0, Finset.mem_univ _⟩
  have himg_ne : (Finset.univ.image δc).Nonempty := Finset.image_nonempty.mpr huniv_ne
  let δ : ℝ := (Finset.univ.image δc).min' himg_ne
  have hδ : 0 < δ := by
    obtain ⟨c, _, hc⟩ := Finset.mem_image.mp (Finset.min'_mem (Finset.univ.image δc) himg_ne)
    change 0 < (Finset.univ.image δc).min' himg_ne
    rw [← hc]
    exact hδc_pos c
  have hδ_le : ∀ c : Fin (m + 1), δ ≤ δc c :=
    fun c ↦ Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ c))
  have hex_nz :
      ∃ h₀' : Matrix (Fin 1) (Fin (m + 1)) ℂ,
        0 < vecNormSq (h₀' 0) ∧ ∀ k : Fin (m + 1), ‖h₀' 0 k - h₀ 0 k‖ < δ / 2 := by
    by_cases hpos : 0 < vecNormSq (h₀ 0)
    · exact ⟨h₀, hpos, fun k ↦ by simpa using half_pos hδ⟩
    · let hconst : Matrix (Fin 1) (Fin (m + 1)) ℂ := Matrix.of fun _ _ ↦ ((δ / 4 : ℝ) : ℂ)
      refine ⟨hconst, ?_, ?_⟩
      · rw [vecNormSq_def]
        have hpos0 : 0 < Complex.normSq (hconst 0 0) := by
          simp only [hconst, Matrix.of_apply]
          exact Complex.normSq_pos.mpr (Complex.ofReal_ne_zero.mpr (by positivity))
        exact lt_of_lt_of_le hpos0
          (Finset.single_le_sum (fun j _ ↦ Complex.normSq_nonneg (hconst 0 j))
            (Finset.mem_univ (0 : Fin (m + 1))))
      · intro k
        have h0k : h₀ 0 k = 0 := by
          have hle : vecNormSq (h₀ 0) ≤ 0 := le_of_not_gt hpos
          have hge : 0 ≤ vecNormSq (h₀ 0) := by
            rw [vecNormSq_def]
            exact Finset.sum_nonneg fun j _ ↦ Complex.normSq_nonneg (h₀ 0 j)
          have heq0 : vecNormSq (h₀ 0) = 0 := le_antisymm hle hge
          rw [vecNormSq_def] at heq0
          exact Complex.normSq_eq_zero.mp
            ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ Complex.normSq_nonneg (h₀ 0 j))).mp
              heq0 k (Finset.mem_univ k))
        simp only [hconst, Matrix.of_apply, h0k, sub_zero, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by positivity : 0 < δ / 4)]
        linarith
  obtain ⟨h₀', hh₀'_pos, hh₀'_dist⟩ := hex_nz
  let r₀ : ℝ := Real.sqrt (vecNormSq (h₀' 0))
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr hh₀'_pos
  have hr₀_ne : (r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₀_pos.ne'
  let v₀ : Fin (m + 1) → ℂ := unitConjRowVec h₀'
  have hv₀ : vecNormSq v₀ = 1 := vecNormSq_unitConjRowVec hh₀'_pos
  let ε : ℝ := δ / (4 * r₀)
  have hε_pos : 0 < ε := by positivity
  obtain ⟨v₁, hv₁_norm, hv₁_dist, hv₁_ne⟩ := exists_all_nonzero_unit_sphere hN hv₀ hε_pos
  obtain ⟨v, hv_norm, hv_dist, hv_nc⟩ :=
    exists_unit_sphere_treeEdgeNonCollinear hT uIT v₁ hv₁_ne hε_pos
  have hv_unit : vecNormSq v = 1 := hv_norm.trans hv₁_norm
  let h₁ : Matrix (Fin 1) (Fin (m + 1)) ℂ := Matrix.of fun _ k ↦ (r₀ : ℂ) * star (v k)
  have hh₁_normSq : vecNormSq (h₁ 0) = r₀ ^ 2 := by
    rw [vecNormSq_def]
    have hsum : ∑ k : Fin (m + 1), Complex.normSq (h₁ 0 k) = r₀ ^ 2 * vecNormSq v := by
      rw [vecNormSq_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [h₁, Complex.normSq_mul, Complex.normSq_ofReal, sq]
    rw [hsum, hv_unit, mul_one]
  have hh₁_pos : 0 < vecNormSq (h₁ 0) := by rw [hh₁_normSq]; positivity
  have hh₁_conj : unitConjRowVec h₁ = v := by
    ext k
    have hsqrt : Real.sqrt (vecNormSq (h₁ 0)) = r₀ := by
      rw [hh₁_normSq, Real.sqrt_sq hr₀_pos.le]
    rw [unitConjRowVec_apply, hsqrt]
    simp only [h₁, Matrix.of_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
    rw [starRingEnd_self_apply]
    exact mul_div_cancel_left₀ (v k) hr₀_ne
  refine ⟨h₁, ?_, ⟨hh₁_pos, ?_⟩⟩
  · apply hsub0
    intro r hr
    fin_cases r
    change h₁ 0 ∈ u0 0
    apply hv0_sub hr
    intro c hc
    have hc' : c ∈ J0 := hc
    have hmem_ball : h₁ 0 c ∈ Metric.ball (h₀ 0 c) (δc c) := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hh₀'k : h₀' 0 c = (r₀ : ℂ) * star (v₀ c) := by
        dsimp only [v₀, r₀]
        rw [unitConjRowVec_apply]
        simp only [star_div₀, Complex.star_def, Complex.conj_ofReal]
        rw [starRingEnd_self_apply]
        exact (mul_div_cancel₀ (h₀' 0 c) hr₀_ne).symm
      have h1_h0' : ‖h₁ 0 c - h₀' 0 c‖ < δ / 2 := by
        have hdiff : h₁ 0 c - h₀' 0 c = (r₀ : ℂ) * star (v c - v₀ c) := by
          rw [hh₀'k]; simp [h₁]; ring
        rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₀_pos, norm_star]
        have htri : ‖v c - v₀ c‖ ≤ ‖v c - v₁ c‖ + ‖v₁ c - v₀ c‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (v c - v₁ c) (v₁ c - v₀ c)
        calc
          r₀ * ‖v c - v₀ c‖ < r₀ * (ε + ε) :=
            mul_lt_mul_of_pos_left (by linarith [hv_dist c, hv₁_dist c]) hr₀_pos
          _ = δ / 2 := by
            dsimp only [ε]
            field_simp [hr₀_pos.ne']
            ring
      have htri2 : ‖h₁ 0 c - h₀ 0 c‖ ≤ ‖h₁ 0 c - h₀' 0 c‖ + ‖h₀' 0 c - h₀ 0 c‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (h₁ 0 c - h₀' 0 c) (h₀' 0 c - h₀ 0 c)
      linarith [hh₀'_dist c, hδ_le c]
    have hsub_c := hδc_sub c hmem_ball
    simp only [hc', ↓reduceIte] at hsub_c
    exact hsub_c
  · rw [hh₁_conj]
    exact treeEdgeNonCollinear_smul
      (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hZ0)) hv_nc

/-- Unconditional non-vacuity witness for Algorithm 1 (`algBDesignFromChannel_optimal`) and
Propositions 2–3 (`treeSystemMatrix_rank_eq_iff`, `augmentedMatrix_rank_eq`): on the $2$-port
path tree `SimpleGraph.pathGraph 2` with $M = 2$ and $Z_0 = 50\,\Omega$, there exist concrete
channels $(\mathbf{h}_{RI}, \mathbf{H}_{IT})$ with injective $\mathbf{H}_{IT}$ satisfying all
joint hypotheses simultaneously. -/
theorem nonvacuous_treeEdgeNonCollinear_channel :
    ∃ (hRI : Matrix (Fin 1) (Fin 2) ℂ) (HIT : Matrix (Fin 2) (Fin 2) ℂ),
      Function.Injective HIT.mulVec ∧ 0 < vecNormSq (hRI 0) ∧
      TreeEdgeNonCollinear (SimpleGraph.pathGraph 2)
        ((Complex.I * (z0Standard : ℂ)) •
          (dominantLeftSingularVec (by omega : 0 < 2) (by omega : 0 < 2) HIT +
            unitConjRowVec hRI)) := by
  let HIT : Matrix (Fin 2) (Fin 2) ℂ := 1
  have hdense := dense_treeEdgeNonCollinear_channel (by omega : 0 < 2)
    (SimpleGraph.isTree_pathGraph.mpr (by omega))
    (by rw [z0Standard_def]; norm_num : z0Standard ≠ 0)
    (dominantLeftSingularVec (by omega : 0 < 2) (by omega : 0 < 2) HIT)
  obtain ⟨hRI, hhRI⟩ := hdense.nonempty
  exact ⟨hRI, HIT, fun _ _ h ↦ by simpa [HIT] using h, hhRI⟩

end GenericOptimality

end Papers.arxiv_2305_05013
