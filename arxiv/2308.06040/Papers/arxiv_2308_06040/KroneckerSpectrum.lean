module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivani Chauhan, A. Satyanarayana Reddy,
   "Algebraic connectivity of Kronecker products of line graphs", arXiv:2308.06040,
   https://arxiv.org/abs/2308.06040, DOI: https://doi.org/10.1142/S1793830923500751. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_06040.Defs
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import PaperLib.Analysis.Matrix.AscendingWeyl
import PaperLib.Combinatorics.SpectralGraph.AlgebraicConnectivity.VertexDeletion
import PaperLib.Combinatorics.SimpleGraph.TensorProdMetric
import PaperLib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Spectrum and Algebraic Connectivity of Kronecker Products with Complete Graphs

This module formalizes the foundational spectral decomposition and bounds for Kronecker products
$G \times K_m$ and $\beta_m(G) = L(G) \times K_m$ from `main.tex`
under standard Lean axioms:

- **Laplacian block structure and spectrum union** (`main.tex:92-108`): exact Kronecker
  decomposition of $(G \times K_m).\mathrm{lapMatrix}\;\mathbb{R}$ via `genSignlessLapMatrix`,
  the characteristic polynomial factorization `charpoly_lapMatrix_tensorProd_top`, and the
  algebraic connectivity formulas `algebraicConnectivity_tensorProd_top` and
  `algebraicConnectivity_betaProd`.
- **Complete-graph Kronecker product example** (`main.tex:111-113`, `ex:star`): explicit
  eigenvalues and characteristic polynomial of
  `genSignlessLapMatrix (⊤ : SimpleGraph (Fin k)) r ℝ`, `charpoly_lapMatrix_top_tensorProd_top`,
  and `algebraicConnectivity_top_tensorProd_top` giving
  $a(K_{n-1} \times K_m) = (n - 2)(m - 1) - 1$ for $n \ge 3$ and $m \ge 2$.
- **Weyl lower bound** (`main.tex:488, 565`, Horn–Johnson Theorem 4.3.1):
  `minSignlessLapEigenvalue_add_minDegree_le_minGenSignlessLapEigenvalue` showing
  $q_{\min}^1(G) + (m - 2)\delta(G) \le q_{\min}^{m-1}(G)$ for $m \ge 2$.
- **Cut-vertex and connectivity bounds** (`main.tex:116-119`):
  `algebraicConnectivity_le_one_of_isCutVertex`, `algebraicConnectivity_tensorProd_top_le`,
  `algebraicConnectivity_betaProd_le_of_isCutVertex`, and positivity criteria via Weichsel's
  connectedness theorem.
-/

@[expose] public section

namespace Papers.arxiv_2308_06040

open Matrix SimpleGraph PaperLib.SimpleGraph Polynomial
open scoped Matrix Kronecker InnerProductSpace

/-! ### 1. Laplacian Decomposition and Spectral Union for `G × K_m` -/

section KroneckerLaplacian

private lemma prod_erase_eq {ι α : Type*} [Fintype ι] [CommMonoid α] (i0 : ι) (f : ι → α)
    (a b : α) (h0 : f i0 = a) (hne : ∀ i ≠ i0, f i = b) :
    ∏ i : ι, f i = a * b ^ (Fintype.card ι - 1) := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i0), h0,
    Finset.prod_congr rfl fun i hi ↦ hne i (Finset.ne_of_mem_erase hi),
    Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ]

/-- The Laplacian matrix of the Kronecker product `G.tensorProd (⊤ : SimpleGraph (Fin m))`
decomposes as `(-G.adjMatrix ℝ) ⊗ₖ J_m + genSignlessLapMatrix G (m - 1) ℝ ⊗ₖ I_m`. -/
theorem lapMatrix_tensorProd_top {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) :
    (G.tensorProd (⊤ : SimpleGraph (Fin m))).lapMatrix ℝ =
      (-G.adjMatrix ℝ) ⊗ₖ (Matrix.of fun _ _ : Fin m ↦ (1 : ℝ)) +
        (genSignlessLapMatrix G (m - 1) ℝ) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ) := by
  have hdeg_prod (u : V) (i : Fin m) :
      (G.tensorProd (⊤ : SimpleGraph (Fin m))).degree (u, i) =
        G.degree u * (⊤ : SimpleGraph (Fin m)).degree i := by
    have hnb : (G.tensorProd (⊤ : SimpleGraph (Fin m))).neighborFinset (u, i) =
        G.neighborFinset u ×ˢ (⊤ : SimpleGraph (Fin m)).neighborFinset i := by
      ext ⟨u', i'⟩
      simp [ne_comm]
    rw [← card_neighborFinset_eq_degree, hnb, Finset.card_product,
      card_neighborFinset_eq_degree, card_neighborFinset_eq_degree]
  ext ⟨u₁, i₁⟩ ⟨u₂, i₂⟩
  simp only [lapMatrix, genSignlessLapMatrix_def]
  by_cases hu : u₁ = u₂ <;> by_cases hi : i₁ = i₂
  · subst hu hi; simp [degMatrix, hdeg_prod, mul_comm]
  · subst hu; simp [degMatrix, adjMatrix_apply, hi]
  · subst hi; simp [degMatrix, adjMatrix_apply, hu]
  · simp [degMatrix, adjMatrix_apply, hu, hi]

private noncomputable def kronVec {V W : Type*} (u : V → ℝ) (v : W → ℝ) :
    EuclideanSpace ℝ (V × W) :=
  WithLp.toLp 2 fun p : V × W ↦ u p.1 * v p.2

private lemma inner_kronVec {V W : Type*} [Fintype V] [Fintype W]
    (u₁ u₂ : EuclideanSpace ℝ V) (v₁ v₂ : EuclideanSpace ℝ W) :
    ⟪kronVec (⇑u₁) (⇑v₁), kronVec (⇑u₂) (⇑v₂)⟫_ℝ = ⟪u₁, u₂⟫_ℝ * ⟪v₁, v₂⟫_ℝ := by
  simp only [kronVec, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma charpoly_eq_prod_of_orthonormalBasis {W ι : Type*} [Fintype W] [DecidableEq W]
    [Fintype ι] (A : Matrix W W ℝ) (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ W))
    (lam : ι → ℝ) (heig : ∀ i : ι, A *ᵥ ⇑(b i) = lam i • ⇑(b i)) :
    A.charpoly = ∏ i : ι, (Polynomial.X - Polynomial.C (lam i)) := by
  classical
  let e : EuclideanSpace ℝ W ≃ₗ[ℝ] (W → ℝ) := WithLp.linearEquiv 2 ℝ (W → ℝ)
  let B : Module.Basis ι ℝ (W → ℝ) := b.toBasis.map e
  have hB : ∀ i : ι, B i = ⇑(b i) := fun _ ↦ rfl
  have hmat : LinearMap.toMatrix B B A.toLin' = Matrix.diagonal lam := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.toLin'_apply, hB j, heig j, ← hB j, map_smul,
      B.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply,
      Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  rw [← Matrix.charpoly_toLin', ← LinearMap.charpoly_toMatrix A.toLin' B, hmat,
    Matrix.charpoly_diagonal]

private noncomputable def topConstSpec (m : ℕ) (hm : 1 ≤ m) :
    {b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)) //
      b ⟨0, hm⟩ = (1 / Real.sqrt (m : ℝ)) • WithLp.toLp 2 (fun _ : Fin m ↦ (1 : ℝ))} := by
  let i0 : Fin m := ⟨0, hm⟩
  let u0 : EuclideanSpace ℝ (Fin m) :=
    (1 / Real.sqrt (m : ℝ)) • WithLp.toLp 2 (fun _ : Fin m ↦ (1 : ℝ))
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hu0_norm : ‖u0‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have h1 : ‖WithLp.toLp 2 (fun _ : Fin m ↦ (1 : ℝ))‖ = Real.sqrt (m : ℝ) := by
      rw [EuclideanSpace.norm_eq]; simp
    rw [h1, one_div, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr hm_pos)]
  let v : Fin m → EuclideanSpace ℝ (Fin m) := fun _ ↦ u0
  have hv : Orthonormal ℝ (({i0} : Set (Fin m)).domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro a b
    have hab : a = b :=
      Subtype.ext ((Set.mem_singleton_iff.mp a.2).trans (Set.mem_singleton_iff.mp b.2).symm)
    subst hab
    simp only [↓reduceIte, Set.domRestrict_apply, v, real_inner_self_eq_norm_sq, hu0_norm,
      one_pow]
  have hex := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨Classical.choose hex, Classical.choose_spec hex i0 (Set.mem_singleton i0)⟩

private lemma topConstBasis_zero_apply {m : ℕ} (hm : 1 ≤ m) (x : Fin m) :
    ((topConstSpec m hm).1 ⟨0, hm⟩ : EuclideanSpace ℝ (Fin m)) x = 1 / Real.sqrt (m : ℝ) := by
  rw [(topConstSpec m hm).2]; simp

private lemma allOnes_mulVec_topConstBasis_zero {m : ℕ} (hm : 1 ≤ m) :
    (Matrix.of fun _ _ : Fin m ↦ (1 : ℝ)) *ᵥ ⇑((topConstSpec m hm).1 ⟨0, hm⟩) =
      (m : ℝ) • ⇑((topConstSpec m hm).1 ⟨0, hm⟩) := by
  ext x
  simp only [mulVec, dotProduct, of_apply, one_mul, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_congr rfl fun y _ ↦ topConstBasis_zero_apply hm y, topConstBasis_zero_apply hm x]
  simp [Finset.sum_const, nsmul_eq_mul]

private lemma sum_topConstBasis_ne_zero {m : ℕ} (hm : 1 ≤ m) {j : Fin m} (hj : j ≠ ⟨0, hm⟩) :
    ∑ y : Fin m, ((topConstSpec m hm).1 j : EuclideanSpace ℝ (Fin m)) y = 0 := by
  have horth : ⟪(topConstSpec m hm).1 ⟨0, hm⟩, (topConstSpec m hm).1 j⟫_ℝ = 0 :=
    (topConstSpec m hm).1.orthonormal.2 hj.symm
  rw [(topConstSpec m hm).2, inner_smul_left, PiLp.inner_apply] at horth
  simp only [RCLike.inner_apply, conj_trivial, mul_one] at horth
  have hne : (1 / Real.sqrt (m : ℝ)) ≠ 0 := by positivity
  exact (mul_eq_zero.mp horth).resolve_left hne

private lemma allOnes_mulVec_topConstBasis_of_ne {m : ℕ} (hm : 1 ≤ m) {j : Fin m}
    (hj : j ≠ ⟨0, hm⟩) :
    (Matrix.of fun _ _ : Fin m ↦ (1 : ℝ)) *ᵥ ⇑((topConstSpec m hm).1 j) = 0 := by
  ext x
  simp [mulVec, dotProduct, sum_topConstBasis_ne_zero hm hj]

private lemma lapMatrix_tensorProd_top_mulVec_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ} (hm : 1 ≤ m)
    (u : V → ℝ) {lam : ℝ} (hu : G.lapMatrix ℝ *ᵥ u = lam • u) :
    (G.tensorProd (⊤ : SimpleGraph (Fin m))).lapMatrix ℝ *ᵥ
        ⇑(kronVec u ⇑((topConstSpec m hm).1 ⟨0, hm⟩)) =
      (((m : ℝ) - 1) * lam) • ⇑(kronVec u ⇑((topConstSpec m hm).1 ⟨0, hm⟩)) := by
  rw [lapMatrix_tensorProd_top, Matrix.add_mulVec]
  change ((-G.adjMatrix ℝ) ⊗ₖ (Matrix.of fun _ _ : Fin m ↦ (1 : ℝ))) *ᵥ
      (fun p : V × Fin m ↦ u p.1 * ⇑((topConstSpec m hm).1 ⟨0, hm⟩) p.2) +
    ((genSignlessLapMatrix G (m - 1) ℝ) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ
      (fun p : V × Fin m ↦ u p.1 * ⇑((topConstSpec m hm).1 ⟨0, hm⟩) p.2) = _
  rw [Matrix.kronecker_mulVec_mul, Matrix.kronecker_mulVec_mul,
    allOnes_mulVec_topConstBasis_zero hm, Matrix.one_mulVec]
  ext ⟨x, y⟩
  have hrow := congrFun hu x
  simp only [lapMatrix, sub_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hrow
  have hmcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
  simp only [Pi.add_apply, neg_mulVec, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
    genSignlessLapMatrix_def, add_mulVec, smul_mulVec, hmcast, kronVec, WithLp.ofLp_toLp]
  linear_combination ((m : ℝ) - 1) * ⇑((topConstSpec m hm).1 ⟨0, hm⟩) y * hrow

private lemma lapMatrix_tensorProd_top_mulVec_ne {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ} (hm : 1 ≤ m) {j : Fin m}
    (hj : j ≠ ⟨0, hm⟩) (w : V → ℝ) {mu : ℝ}
    (hw : genSignlessLapMatrix G (m - 1) ℝ *ᵥ w = mu • w) :
    (G.tensorProd (⊤ : SimpleGraph (Fin m))).lapMatrix ℝ *ᵥ
        ⇑(kronVec w ⇑((topConstSpec m hm).1 j)) =
      mu • ⇑(kronVec w ⇑((topConstSpec m hm).1 j)) := by
  rw [lapMatrix_tensorProd_top, Matrix.add_mulVec]
  change ((-G.adjMatrix ℝ) ⊗ₖ (Matrix.of fun _ _ : Fin m ↦ (1 : ℝ))) *ᵥ
      (fun p : V × Fin m ↦ w p.1 * ⇑((topConstSpec m hm).1 j) p.2) +
    ((genSignlessLapMatrix G (m - 1) ℝ) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ
      (fun p : V × Fin m ↦ w p.1 * ⇑((topConstSpec m hm).1 j) p.2) = _
  rw [Matrix.kronecker_mulVec_mul, Matrix.kronecker_mulVec_mul,
    allOnes_mulVec_topConstBasis_of_ne hm hj, Matrix.one_mulVec, hw]
  ext ⟨x, y⟩
  simp [kronVec, mul_assoc]

private noncomputable def tensorTopVec {V ιV : Type*} [Fintype V] [DecidableEq V] [Fintype ιV]
    (G : SimpleGraph V) [DecidableRel G.Adj] (bV : OrthonormalBasis ιV ℝ (EuclideanSpace ℝ V))
    {m : ℕ} (hm : 1 ≤ m) :
    (ιV ⊕ (V × {j : Fin m // j ≠ ⟨0, hm⟩})) → EuclideanSpace ℝ (V × Fin m)
  | .inl t => kronVec ⇑(bV t) ⇑((topConstSpec m hm).1 ⟨0, hm⟩)
  | .inr (v, j) =>
      kronVec ⇑((isHermitian_genSignlessLapMatrix G (m - 1) ℝ).eigenvectorBasis v)
        ⇑((topConstSpec m hm).1 j.1)

private lemma tensorTopVec_orthonormal {V ιV : Type*} [Fintype V] [DecidableEq V] [Fintype ιV]
    (G : SimpleGraph V) [DecidableRel G.Adj] (bV : OrthonormalBasis ιV ℝ (EuclideanSpace ℝ V))
    {m : ℕ} (hm : 1 ≤ m) :
    Orthonormal ℝ (tensorTopVec G bV hm) := by
  classical
  rw [orthonormal_iff_ite]
  rintro (t₁ | ⟨v₁, j₁⟩) (t₂ | ⟨v₂, j₂⟩)
  · simp only [tensorTopVec, inner_kronVec, OrthonormalBasis.inner_eq_one, mul_one,
      OrthonormalBasis.inner_eq_ite, Sum.inl.injEq]
  · have h0 : ⟪(topConstSpec m hm).1 ⟨0, hm⟩, (topConstSpec m hm).1 j₂.1⟫_ℝ = 0 :=
      (topConstSpec m hm).1.orthonormal.2 j₂.2.symm
    simp [tensorTopVec, inner_kronVec, h0]
  · have h0 : ⟪(topConstSpec m hm).1 j₁.1, (topConstSpec m hm).1 ⟨0, hm⟩⟫_ℝ = 0 :=
      (topConstSpec m hm).1.orthonormal.2 j₁.2
    simp [tensorTopVec, inner_kronVec, h0]
  · simp only [tensorTopVec, inner_kronVec, OrthonormalBasis.inner_eq_ite, Sum.inr.injEq,
      Prod.mk.injEq]
    by_cases hv : v₁ = v₂ <;> by_cases hj : j₁ = j₂
    · subst hv hj; simp
    · have hj' : j₁.1 ≠ j₂.1 := fun h ↦ hj (Subtype.ext h)
      simp [hj', hj]
    · simp [hv]
    · simp [hv]

private lemma tensorTop_card_eq_finrank {V ιV : Type*} [Fintype V] [Fintype ιV]
    (bV : OrthonormalBasis ιV ℝ (EuclideanSpace ℝ V)) {m : ℕ} (hm : 1 ≤ m) :
    Fintype.card (ιV ⊕ (V × {j : Fin m // j ≠ ⟨0, hm⟩})) =
      Module.finrank ℝ (EuclideanSpace ℝ (V × Fin m)) := by
  have hV : Fintype.card ιV = Fintype.card V := by
    simpa [finrank_euclideanSpace] using (Module.finrank_eq_card_basis bV.toBasis).symm
  have hK : Fintype.card {j : Fin m // j ≠ ⟨0, hm⟩} = m - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  simp only [Fintype.card_sum, Fintype.card_prod, hV, hK, finrank_euclideanSpace,
    Fintype.card_fin]
  calc
    Fintype.card V + Fintype.card V * (m - 1) = Fintype.card V * (1 + (m - 1)) := by ring
    _ = Fintype.card V * m := by rw [Nat.add_sub_cancel' hm]

private noncomputable def tensorTopBasis {V ιV : Type*} [Fintype V] [DecidableEq V] [Fintype ιV]
    (G : SimpleGraph V) [DecidableRel G.Adj] (bV : OrthonormalBasis ιV ℝ (EuclideanSpace ℝ V))
    {m : ℕ} (hm : 1 ≤ m) :
    OrthonormalBasis (ιV ⊕ (V × {j : Fin m // j ≠ ⟨0, hm⟩})) ℝ (EuclideanSpace ℝ (V × Fin m)) :=
  OrthonormalBasis.mk (tensorTopVec_orthonormal G bV hm)
    ((tensorTopVec_orthonormal G bV hm).linearIndependent.span_eq_top_of_card_eq_finrank'
      (tensorTop_card_eq_finrank bV hm)).ge

private lemma tensorTopBasis_apply {V ιV : Type*} [Fintype V] [DecidableEq V] [Fintype ιV]
    (G : SimpleGraph V) [DecidableRel G.Adj] (bV : OrthonormalBasis ιV ℝ (EuclideanSpace ℝ V))
    {m : ℕ} (hm : 1 ≤ m) (s : ιV ⊕ (V × {j : Fin m // j ≠ ⟨0, hm⟩})) :
    (tensorTopBasis G bV hm s : EuclideanSpace ℝ (V × Fin m)) = tensorTopVec G bV hm s :=
  congrFun (OrthonormalBasis.coe_mk (tensorTopVec_orthonormal G bV hm) _) s

private lemma tensorTopBasis_mulVec {V ιV : Type*} [Fintype V] [DecidableEq V] [Fintype ιV]
    (G : SimpleGraph V) [DecidableRel G.Adj] (bV : OrthonormalBasis ιV ℝ (EuclideanSpace ℝ V))
    {m : ℕ} (hm : 1 ≤ m) (lamV : ιV → ℝ)
    (heigV : ∀ t : ιV, G.lapMatrix ℝ *ᵥ ⇑(bV t) = lamV t • ⇑(bV t))
    (s : ιV ⊕ (V × {j : Fin m // j ≠ ⟨0, hm⟩})) :
    (G.tensorProd (⊤ : SimpleGraph (Fin m))).lapMatrix ℝ *ᵥ ⇑(tensorTopBasis G bV hm s) =
      Sum.elim (fun t ↦ ((m : ℝ) - 1) * lamV t)
        (fun p : V × {j : Fin m // j ≠ ⟨0, hm⟩} ↦
          (isHermitian_genSignlessLapMatrix G (m - 1) ℝ).eigenvalues p.1) s •
        ⇑(tensorTopBasis G bV hm s) := by
  rw [tensorTopBasis_apply]
  rcases s with t | ⟨v, j⟩
  · exact lapMatrix_tensorProd_top_mulVec_zero G hm ⇑(bV t) (heigV t)
  · exact lapMatrix_tensorProd_top_mulVec_ne G hm j.2 _
      ((isHermitian_genSignlessLapMatrix G (m - 1) ℝ).mulVec_eigenvectorBasis v)

/-- Characteristic polynomial of the Laplacian matrix of `G.tensorProd (⊤ : SimpleGraph (Fin m))`
for `1 ≤ m`, splitting into the characteristic polynomials of `(m - 1) • G.lapMatrix ℝ` and
`m - 1` copies of `genSignlessLapMatrix G (m - 1) ℝ`. -/
theorem charpoly_lapMatrix_tensorProd_top {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ} (hm : 1 ≤ m) :
    ((G.tensorProd (⊤ : SimpleGraph (Fin m))).lapMatrix ℝ).charpoly =
      (((m : ℝ) - 1) • G.lapMatrix ℝ).charpoly *
        (genSignlessLapMatrix G (m - 1) ℝ).charpoly ^ (m - 1) := by
  classical
  let hL := G.isHermitian_lapMatrix ℝ
  let hQ := isHermitian_genSignlessLapMatrix G (m - 1) ℝ
  have hchar_prod := charpoly_eq_prod_of_orthonormalBasis
    ((G.tensorProd (⊤ : SimpleGraph (Fin m))).lapMatrix ℝ)
    (tensorTopBasis G hL.eigenvectorBasis hm)
    (Sum.elim (fun t ↦ ((m : ℝ) - 1) * hL.eigenvalues t)
      (fun p : V × {j : Fin m // j ≠ ⟨0, hm⟩} ↦ hQ.eigenvalues p.1))
    (tensorTopBasis_mulVec G hL.eigenvectorBasis hm hL.eigenvalues hL.mulVec_eigenvectorBasis)
  have hchar_L : (((m : ℝ) - 1) • G.lapMatrix ℝ).charpoly =
      ∏ v : V, (Polynomial.X - Polynomial.C (((m : ℝ) - 1) * hL.eigenvalues v)) := by
    refine charpoly_eq_prod_of_orthonormalBasis _ hL.eigenvectorBasis
      (fun v ↦ ((m : ℝ) - 1) * hL.eigenvalues v) fun v ↦ ?_
    rw [Matrix.smul_mulVec, hL.mulVec_eigenvectorBasis v, smul_smul]
  have hchar_Q : (genSignlessLapMatrix G (m - 1) ℝ).charpoly =
      ∏ v : V, (Polynomial.X - Polynomial.C (hQ.eigenvalues v)) :=
    charpoly_eq_prod_of_orthonormalBasis _ hQ.eigenvectorBasis hQ.eigenvalues
      hQ.mulVec_eigenvectorBasis
  rw [hchar_prod, hchar_L, hchar_Q, Fintype.prod_sum_type, Fintype.prod_prod_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [Finset.prod_comm, Finset.prod_const, Finset.card_univ, Fintype.card_subtype_compl,
    Fintype.card_fin, Fintype.card_unique]

/-- On any subsingleton vertex type `V`, `(G.tensorProd (⊤ : SimpleGraph (Fin m)))` is edgeless
and hence has algebraic connectivity `0`. -/
theorem algebraicConnectivity_tensorProd_top_of_subsingleton {V : Type*} [Fintype V]
    [Subsingleton V] (G : SimpleGraph V) (m : ℕ) :
    (G.tensorProd (⊤ : SimpleGraph (Fin m))).algebraicConnectivity = 0 := by
  have hbot : G.tensorProd (⊤ : SimpleGraph (Fin m)) = ⊥ := by
    ext ⟨u₁, i₁⟩ ⟨u₂, i₂⟩
    simp [SimpleGraph.tensorProd_adj, Subsingleton.elim u₁ u₂]
  rw [hbot, algebraicConnectivity_bot]

private theorem minGenSignlessLapEigenvalue_of_subsingleton {V : Type*} [Fintype V]
    [Subsingleton V] (G : SimpleGraph V) (r : ℕ) :
    minGenSignlessLapEigenvalue G r = 0 := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · exact minGenSignlessLapEigenvalue_isEmpty G r
  · rw [minGenSignlessLapEigenvalue_def]
    simp only [Fintype.card_pos, ↓reduceDIte]
    have hbot : G = ⊥ := Subsingleton.elim _ _
    have h0 : genSignlessLapMatrix G r ℝ = 0 := by
      ext u v
      have huv : u = v := Subsingleton.elim u v
      subst huv
      simp [genSignlessLapMatrix_def, degMatrix, hbot]
    rw [IsHermitian.eigenvaluesInc_congr h0 (isHermitian_genSignlessLapMatrix G r ℝ)
      isHermitian_zero, IsHermitian.eigenvaluesInc_zero]

private theorem algebraicConnectivity_tensorProd_top_of_nontrivial {V : Type*} [Fintype V]
    [Nontrivial V] (G : SimpleGraph V) {m : ℕ} (hm : 2 ≤ m) :
    (G.tensorProd (⊤ : SimpleGraph (Fin m))).algebraicConnectivity =
      min (((m : ℝ) - 1) * G.algebraicConnectivity)
        (minGenSignlessLapEigenvalue G (m - 1)) := by
  classical
  have hm_pos : 1 ≤ m := by omega
  let i0 : Fin m := ⟨0, hm_pos⟩
  let ones : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))
  let cV : ℝ := 1 / Real.sqrt (Fintype.card V : ℝ)
  let uV : EuclideanSpace ℝ V := cV • ones
  have hcV_pos : 0 < cV := by positivity
  have huV_norm : ‖uV‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg hcV_pos.le]
    have hones : ‖ones‖ = Real.sqrt (Fintype.card V : ℝ) := by
      rw [EuclideanSpace.norm_eq]; simp [ones]
    simp only [cV, hones, one_div, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr
      Fintype.card_pos))]
  have huV_ne : uV ≠ 0 := fun h0 ↦ by simp [h0] at huV_norm
  let W : Submodule ℝ (EuclideanSpace ℝ V) := (ℝ ∙ uV)ᗮ
  let d : ℕ := Module.finrank ℝ W
  have hd_add : 1 + d = Fintype.card V := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ uV)
    rwa [finrank_span_singleton huV_ne, finrank_euclideanSpace] at h1
  have hd_pos : 0 < d := by have := Fintype.one_lt_card (α := V); omega
  let L : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V := Matrix.toEuclideanLin (G.lapMatrix ℝ)
  have hL_symm : L.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (G.isHermitian_lapMatrix ℝ)
  have hL_uV : L uV = 0 := by
    apply PiLp.ext; intro x
    have hrow := congrFun (G.lapMatrix_mulVec_one_eq_zero ℝ) x
    change (G.lapMatrix ℝ *ᵥ (cV • (1 : V → ℝ))) x = 0
    rw [Matrix.mulVec_smul, Pi.smul_apply, hrow, Pi.zero_apply, smul_zero]
  have hW_inv : ∀ v ∈ W, L v ∈ W := fun v hv ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hv ⊢
    rw [hL_symm v uV, hL_uV, inner_zero_right]
  let LW : W →ₗ[ℝ] W := L.restrict hW_inv
  have hLW_symm : LW.IsSymmetric := hL_symm.restrict_invariant hW_inv
  let bW : OrthonormalBasis (Fin d) ℝ W := hLW_symm.eigenvectorBasis rfl
  let lamW : Fin d → ℝ := hLW_symm.eigenvalues rfl
  let vecV : (Unit ⊕ Fin d) → EuclideanSpace ℝ V
    | .inl () => uV
    | .inr k => (bW k : EuclideanSpace ℝ V)
  have hvV_ortho : Orthonormal ℝ vecV := by
    rw [orthonormal_iff_ite]
    rintro (_ | k₁) (_ | k₂)
    · simp [vecV, huV_norm]
    · have hk₂ := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (bW k₂).2
      simp [vecV, hk₂]
    · have hk₁ := Submodule.mem_orthogonal_singleton_iff_inner_left.mp (bW k₁).2
      simp [vecV, hk₁]
    · change ⟪bW k₁, bW k₂⟫_ℝ = _
      simp [bW.inner_eq_ite]
  have hcardV : Fintype.card (Unit ⊕ Fin d) = Module.finrank ℝ (EuclideanSpace ℝ V) := by
    simp [finrank_euclideanSpace, hd_add]
  let bV : OrthonormalBasis (Unit ⊕ Fin d) ℝ (EuclideanSpace ℝ V) :=
    OrthonormalBasis.mk hvV_ortho
      (hvV_ortho.linearIndependent.span_eq_top_of_card_eq_finrank' hcardV).ge
  have hbV_coe : ∀ s, (bV s : EuclideanSpace ℝ V) = vecV s :=
    fun s ↦ congrFun (OrthonormalBasis.coe_mk hvV_ortho _) s
  let lamV : (Unit ⊕ Fin d) → ℝ := Sum.elim (fun _ ↦ 0) lamW
  have hV_eig : ∀ s : Unit ⊕ Fin d, G.lapMatrix ℝ *ᵥ ⇑(bV s) = lamV s • ⇑(bV s) := by
    rintro (_ | k)
    · rw [hbV_coe]
      ext x
      simpa [L, Matrix.toLpLin_apply, lamV] using
        congrArg (fun z : EuclideanSpace ℝ V ↦ z x) hL_uV
    · rw [hbV_coe]
      exact congrArg WithLp.ofLp
        (congrArg Subtype.val (hLW_symm.apply_eigenvectorBasis rfl k))
  let kmin : Fin d := ⟨d - 1, Nat.sub_lt hd_pos Nat.one_pos⟩
  have hlamW_min : ∀ k : Fin d, lamW kmin ≤ lamW k := fun k ↦
    hLW_symm.eigenvalues_antitone rfl (by simp only [kmin, Fin.le_def]; omega)
  have hG_alg : G.algebraicConnectivity = lamW kmin :=
    algebraicConnectivity_eq_of_orthonormalBasis G bV lamV (.inl ()) (lamW kmin) (c := cV) hV_eig
      (fun _ ↦ by rw [hbV_coe]; simp [vecV, uV, ones])
      (fun s hs ↦ match s with | .inl () => absurd rfl hs | .inr k => hlamW_min k)
      ⟨.inr kmin, ⟨by simp, rfl⟩⟩
  let hQ := isHermitian_genSignlessLapMatrix G (m - 1) ℝ
  let lamProd : ((Unit ⊕ Fin d) ⊕ (V × {j : Fin m // j ≠ i0})) → ℝ :=
    Sum.elim (fun t ↦ ((m : ℝ) - 1) * lamV t) (fun p ↦ hQ.eigenvalues p.1)
  let eV : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let vMin : V := eV ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hvMin_eq : hQ.eigenvalues vMin = minGenSignlessLapEigenvalue G (m - 1) := by
    rw [minGenSignlessLapEigenvalue_def]
    simp only [Fintype.card_pos, ↓reduceDIte, Matrix.IsHermitian.eigenvaluesInc_def, vMin, eV,
      hQ.eigenvalues_apply_equivOfCardEq]
    congr 1
  have hQ_le : ∀ v : V, minGenSignlessLapEigenvalue G (m - 1) ≤ hQ.eigenvalues v := fun v ↦ by
    rw [← hvMin_eq, ← eV.apply_symm_apply v]
    simp only [vMin, eV, hQ.eigenvalues_apply_equivOfCardEq]
    exact hQ.eigenvalues₀_antitone (Fin.le_def.mpr (Nat.le_sub_one_of_lt (eV.symm v).isLt))
  have hm1_nonneg : (0 : ℝ) ≤ (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  let j1 : {j : Fin m // j ≠ i0} :=
    ⟨⟨1, by omega⟩, fun h ↦ by have := congrArg Fin.val h; simp [i0] at this⟩
  refine algebraicConnectivity_eq_of_orthonormalBasis
    (G.tensorProd (⊤ : SimpleGraph (Fin m))) (tensorTopBasis G bV hm_pos) lamProd (.inl (.inl ()))
    (min (((m : ℝ) - 1) * G.algebraicConnectivity) (minGenSignlessLapEigenvalue G (m - 1)))
    (c := cV * (1 / Real.sqrt (m : ℝ)))
    (tensorTopBasis_mulVec G bV hm_pos lamV hV_eig)
    (fun ⟨x, y⟩ ↦ by
      rw [tensorTopBasis_apply]
      simp [tensorTopVec, kronVec, hbV_coe, vecV, uV, ones, topConstBasis_zero_apply hm_pos y])
    ?_ ?_
  · rintro ((_ | k) | ⟨v, j⟩) hs
    · exact absurd rfl hs
    · rw [hG_alg]; exact min_le_of_left_le (mul_le_mul_of_nonneg_left (hlamW_min k) hm1_nonneg)
    · exact min_le_of_right_le (hQ_le v)
  · rcases le_total (((m : ℝ) - 1) * G.algebraicConnectivity)
        (minGenSignlessLapEigenvalue G (m - 1)) with hle | hle
    · exact ⟨.inl (.inr kmin), ⟨by simp, by rw [min_eq_left hle]; simp [lamProd, lamV, hG_alg]⟩⟩
    · exact ⟨.inr (vMin, j1), ⟨by simp, by rw [min_eq_right hle]; simp [lamProd, hvMin_eq]⟩⟩

/-- Exact formula for the algebraic connectivity of `G.tensorProd (⊤ : SimpleGraph (Fin m))`
when `2 ≤ m`: `a(G × K_m) = min ((m - 1) * a(G), q_{min}^{m-1}(G))`. -/
theorem algebraicConnectivity_tensorProd_top {V : Type*} [Fintype V] (G : SimpleGraph V)
    {m : ℕ} (hm : 2 ≤ m) :
    (G.tensorProd (⊤ : SimpleGraph (Fin m))).algebraicConnectivity =
      min (((m : ℝ) - 1) * G.algebraicConnectivity)
        (minGenSignlessLapEigenvalue G (m - 1)) := by
  by_cases hsub : Subsingleton V
  · rw [algebraicConnectivity_tensorProd_top_of_subsingleton,
      algebraicConnectivity_of_subsingleton, minGenSignlessLapEigenvalue_of_subsingleton,
      mul_zero, min_self]
  · have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
    exact algebraicConnectivity_tensorProd_top_of_nontrivial G hm

/-- Exact formula for the algebraic connectivity of `betaProd m G = L(G) × K_m` when `2 ≤ m`. -/
theorem algebraicConnectivity_betaProd {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    {m : ℕ} (hm : 2 ≤ m) :
    (betaProd m G).algebraicConnectivity =
      min (((m : ℝ) - 1) * G.lineGraph.algebraicConnectivity)
        (minGenSignlessLapEigenvalue G.lineGraph (m - 1)) :=
  algebraicConnectivity_tensorProd_top G.lineGraph hm

end KroneckerLaplacian

/-! ### 2. Complete Graph Spectra and Example `K_{n-1} × K_m` -/

section CompleteGraphExample

/-- Exact decomposition `Q_r(K_V) = J_V + (r * (|V| - 1) - 1) • I_V` over any commutative ring
`R` when `V` is nonempty. -/
theorem genSignlessLapMatrix_top {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (r : ℕ) (R : Type*) [CommRing R] :
    genSignlessLapMatrix (⊤ : SimpleGraph V) r R =
      (Matrix.of fun _ _ : V ↦ (1 : R)) +
        ((r : R) * ((Fintype.card V : R) - 1) - 1) • (1 : Matrix V V R) := by
  ext u v
  have hcast : ((Fintype.card V - 1 : ℕ) : R) = (Fintype.card V : R) - 1 := by
    rw [Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  by_cases huv : u = v
  · subst huv; simp [genSignlessLapMatrix_def, degMatrix, hcast]
  · simp [genSignlessLapMatrix_def, degMatrix, huv]

/-- Characteristic polynomial of `Q_r(K_k)` over `ℝ` for `1 ≤ k`. -/
theorem charpoly_genSignlessLapMatrix_top {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    (genSignlessLapMatrix (⊤ : SimpleGraph (Fin k)) r ℝ).charpoly =
      (Polynomial.X - Polynomial.C (((r : ℝ) + 1) * ((k : ℝ) - 1))) *
        (Polynomial.X - Polynomial.C ((r : ℝ) * ((k : ℝ) - 1) - 1)) ^ (k - 1) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let bK := (topConstSpec k hk).1
  let i0 : Fin k := ⟨0, hk⟩
  let μ0 : ℝ := ((r : ℝ) + 1) * ((k : ℝ) - 1)
  let μ1 : ℝ := (r : ℝ) * ((k : ℝ) - 1) - 1
  let lam : Fin k → ℝ := fun j ↦ if j = i0 then μ0 else μ1
  have heig : ∀ j : Fin k,
      genSignlessLapMatrix (⊤ : SimpleGraph (Fin k)) r ℝ *ᵥ ⇑(bK j) = lam j • ⇑(bK j) := by
    intro j
    rw [genSignlessLapMatrix_top r ℝ, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp only [Fintype.card_fin]
    by_cases hj : j = i0
    · subst hj
      rw [allOnes_mulVec_topConstBasis_zero hk]
      ext x
      simp only [lam, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul, μ0]
      ring
    · rw [allOnes_mulVec_topConstBasis_of_ne hk hj, zero_add]
      simp [lam, hj, μ1]
  rw [charpoly_eq_prod_of_orthonormalBasis _ bK lam heig]
  simpa only [Fintype.card_fin] using
    prod_erase_eq i0 (fun j ↦ Polynomial.X - Polynomial.C (lam j))
      (Polynomial.X - Polynomial.C μ0) (Polynomial.X - Polynomial.C μ1)
      (by simp [lam]) fun j hj ↦ by simp [lam, hj]

/-- Minimum eigenvalue `q_min^r(K_V) = r * (|V| - 1) - 1` whenever `2 ≤ Fintype.card V`. -/
theorem minGenSignlessLapEigenvalue_top {V : Type*} [Fintype V] (hV : 2 ≤ Fintype.card V)
    (r : ℕ) :
    minGenSignlessLapEigenvalue (⊤ : SimpleGraph V) r =
      (r : ℝ) * ((Fintype.card V : ℝ) - 1) - 1 := by
  classical
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let c : ℝ := (r : ℝ) * ((Fintype.card V : ℝ) - 1) - 1
  refine le_antisymm ?_ ?_
  · obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
    let x : V → ℝ := Pi.single u 1 - Pi.single v 1
    have hx_ne : x ≠ 0 := fun h0 ↦ by have hxu := congrFun h0 u; simp [x, huv] at hxu
    have hx_sum : ∑ w : V, x w = 0 := by simp [x, Finset.sum_sub_distrib]
    have hx_eig : genSignlessLapMatrix (⊤ : SimpleGraph V) r ℝ *ᵥ x = c • x := by
      rw [genSignlessLapMatrix_top r ℝ, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      have hJ : (Matrix.of fun _ _ : V ↦ (1 : ℝ)) *ᵥ x = 0 := by
        ext w; simp [mulVec, dotProduct, hx_sum]
      rw [hJ, zero_add]
    exact minGenSignlessLapEigenvalue_le_of_eigenvector hx_ne hx_eig
  · refine le_minGenSignlessLapEigenvalue_of_dotProduct_mulVec fun x ↦ ?_
    rw [genSignlessLapMatrix_top r ℝ, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hJ_nonneg : 0 ≤ x ⬝ᵥ ((Matrix.of fun _ _ : V ↦ (1 : ℝ)) *ᵥ x) := by
      have heq : x ⬝ᵥ ((Matrix.of fun _ _ : V ↦ (1 : ℝ)) *ᵥ x) = (∑ w : V, x w) ^ 2 := by
        simp only [dotProduct, mulVec, of_apply, one_mul]
        rw [sq, Finset.sum_mul]
      rw [heq]
      exact sq_nonneg _
    linarith

/-- Characteristic polynomial factorization for `(⊤ : SimpleGraph (Fin k)).tensorProd
(⊤ : SimpleGraph (Fin m))` with `2 ≤ k` and `2 ≤ m`. -/
theorem charpoly_lapMatrix_top_tensorProd_top (k m : ℕ) (hk : 2 ≤ k) (hm : 2 ≤ m) :
    (((⊤ : SimpleGraph (Fin k)).tensorProd (⊤ : SimpleGraph (Fin m))).lapMatrix ℝ).charpoly =
      Polynomial.X *
        (Polynomial.X - Polynomial.C (((m : ℝ) - 1) * ((k : ℝ) - 1) - 1)) ^
          ((m - 1) * (k - 1)) *
        (Polynomial.X - Polynomial.C ((m : ℝ) * ((k : ℝ) - 1))) ^ (m - 1) *
        (Polynomial.X - Polynomial.C ((k : ℝ) * ((m : ℝ) - 1))) ^ (k - 1) := by
  have hk1 : 1 ≤ k := by omega
  have hm1 : 1 ≤ m := by omega
  rw [charpoly_lapMatrix_tensorProd_top (⊤ : SimpleGraph (Fin k)) hm1]
  let bK := (topConstSpec k hk1).1
  let i0 : Fin k := ⟨0, hk1⟩
  let lamL : Fin k → ℝ := fun j ↦ if j = i0 then 0 else (k : ℝ) * ((m : ℝ) - 1)
  have hcharL :
      (((m : ℝ) - 1) • (⊤ : SimpleGraph (Fin k)).lapMatrix ℝ).charpoly =
        Polynomial.X * (Polynomial.X - Polynomial.C ((k : ℝ) * ((m : ℝ) - 1))) ^ (k - 1) := by
    have heigL : ∀ j : Fin k,
        (((m : ℝ) - 1) • (⊤ : SimpleGraph (Fin k)).lapMatrix ℝ) *ᵥ ⇑(bK j) =
          lamL j • ⇑(bK j) := fun j ↦ by
      rw [Matrix.smul_mulVec, lapMatrix_top]
      have hsub :
          ((Fintype.card (Fin k) : Matrix (Fin k) (Fin k) ℝ) - Matrix.of 1) *ᵥ ⇑(bK j) =
            (k : ℝ) • ⇑(bK j) - (Matrix.of fun _ _ : Fin k ↦ (1 : ℝ)) *ᵥ ⇑(bK j) := by
        ext x
        simp only [mulVec, dotProduct, Matrix.sub_apply, Matrix.natCast_apply, Fintype.card_fin,
          of_apply, Pi.one_apply, Nat.cast_ite, Nat.cast_zero]
        simp [sub_mul, Finset.sum_sub_distrib, mulVec, dotProduct]
      rw [hsub]
      by_cases hj : j = i0
      · subst hj; rw [allOnes_mulVec_topConstBasis_zero hk1, sub_self, smul_zero]; simp [lamL]
      · rw [allOnes_mulVec_topConstBasis_of_ne hk1 hj, sub_zero, smul_smul]
        simp [lamL, hj, mul_comm]
    rw [charpoly_eq_prod_of_orthonormalBasis _ bK lamL heigL]
    simpa only [Fintype.card_fin] using
      prod_erase_eq i0 (fun j ↦ Polynomial.X - Polynomial.C (lamL j)) Polynomial.X
        (Polynomial.X - Polynomial.C ((k : ℝ) * ((m : ℝ) - 1)))
        (by simp [lamL]) fun j hj ↦ by simp [lamL, hj]
  have hmcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm1, Nat.cast_one]
  rw [hcharL, charpoly_genSignlessLapMatrix_top hk1 (m - 1), hmcast]
  have hadd : ((m : ℝ) - 1 + 1) * ((k : ℝ) - 1) = (m : ℝ) * ((k : ℝ) - 1) := by ring
  rw [hadd, mul_pow, ← pow_mul, mul_comm (k - 1) (m - 1)]
  ring

/-- Algebraic connectivity of `K_{n - 1} × K_m` for `3 ≤ n` and `2 ≤ m` equals
`(n - 2)(m - 1) - 1`. -/
theorem algebraicConnectivity_top_tensorProd_top {n m : ℕ} (hn : 3 ≤ n) (hm : 2 ≤ m) :
    ((⊤ : SimpleGraph (Fin (n - 1))).tensorProd (⊤ : SimpleGraph (Fin m))).algebraicConnectivity =
      ((n : ℝ) - 2) * ((m : ℝ) - 1) - 1 := by
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ Fintype.card (Fin (n - 1)) := by simp; omega
  have hnt : Nontrivial (Fin (n - 1)) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rw [algebraicConnectivity_tensorProd_top _ hm, algebraicConnectivity_top,
    minGenSignlessLapEigenvalue_top hn2 (m - 1)]
  simp only [Fintype.card_fin]
  have hncast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn1, Nat.cast_one]
  have hmcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  rw [hncast, hmcast]
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hle : ((m : ℝ) - 1) * ((n : ℝ) - 1 - 1) - 1 ≤ ((m : ℝ) - 1) * ((n : ℝ) - 1) := by
    nlinarith
  rw [min_eq_right hle]
  ring

end CompleteGraphExample

/-! ### 3. Weyl Lower Bound and Cut-Vertex Algebraic Connectivity Bounds -/

section WeylAndCutVertexBounds

/-- Horn–Johnson Weyl lower bound (Theorem 4.3.1): for `2 ≤ m` on any nonempty finite graph `G`,
`q_min^1(G) + (m - 2) * δ(G) ≤ q_min^{m-1}(G)`. -/
theorem minSignlessLapEigenvalue_add_minDegree_le_minGenSignlessLapEigenvalue
    {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {m : ℕ} (hm : 2 ≤ m) :
    G.minSignlessLapEigenvalue + ((m - 2 : ℕ) : ℝ) * (G.minDegree : ℝ) ≤
      minGenSignlessLapEigenvalue G (m - 1) := by
  classical
  have hm1 : 1 ≤ m - 1 := by omega
  let A : Matrix V V ℝ := G.signlessLapMatrix ℝ
  let B : Matrix V V ℝ := ((m - 2 : ℕ) : ℝ) • G.degMatrix ℝ
  have hA : A.IsHermitian := G.isHermitian_signlessLapMatrix ℝ
  have hB : B.IsHermitian := (G.isHermitian_degMatrix ℝ).smul (IsSelfAdjoint.all _)
  have hAB : (A + B).IsHermitian := hA.add hB
  have hweyl := hA.add_eigenvaluesInc_zero_le hB hAB Fintype.card_pos
  have hQ_eq : A + B = genSignlessLapMatrix G (m - 1) ℝ := by
    rw [genSignlessLapMatrix_eq_signlessLapMatrix_add G hm1 ℝ, show m - 1 - 1 = m - 2 by omega]
  have hA_eq : hA.eigenvaluesInc ⟨0, Fintype.card_pos⟩ = G.minSignlessLapEigenvalue := by
    rw [minSignlessLapEigenvalue_def]
    simp only [Fintype.card_pos, ↓reduceDIte, Matrix.IsHermitian.eigenvaluesInc_def]
    congr 1
  have hAB_eq : hAB.eigenvaluesInc ⟨0, Fintype.card_pos⟩ =
      minGenSignlessLapEigenvalue G (m - 1) := by
    rw [minGenSignlessLapEigenvalue_def]
    simp only [Fintype.card_pos, ↓reduceDIte]
    exact congrFun
      (Matrix.IsHermitian.eigenvaluesInc_congr hQ_eq hAB
        (isHermitian_genSignlessLapMatrix G (m - 1) ℝ))
      ⟨0, Fintype.card_pos⟩
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let i0 : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  let v0 : V → ℝ := ⇑(hB.eigenvectorBasis (e i0.rev))
  have hv0_norm : v0 ⬝ᵥ v0 = 1 := by
    have hn := hB.eigenvectorBasis.orthonormal.1 (e i0.rev)
    have hsq : ‖hB.eigenvectorBasis (e i0.rev)‖ ^ 2 = v0 ⬝ᵥ v0 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun v _ ↦ by simp [v0, sq]
    nlinarith
  have hB_ge : ((m - 2 : ℕ) : ℝ) * (G.minDegree : ℝ) ≤ hB.eigenvaluesInc i0 := by
    have hv0_eig : B *ᵥ v0 = hB.eigenvaluesInc i0 • v0 := by
      rw [Matrix.IsHermitian.eigenvaluesInc_def, ← hB.eigenvalues_apply_equivOfCardEq i0.rev]
      exact hB.mulVec_eigenvectorBasis (e i0.rev)
    have hdot_eq : v0 ⬝ᵥ (B *ᵥ v0) = hB.eigenvaluesInc i0 := by
      rw [hv0_eig, dotProduct_smul, smul_eq_mul, hv0_norm, mul_one]
    rw [← hdot_eq]
    simp only [B, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_mulVec_degMatrix]
    calc
      ((m - 2 : ℕ) : ℝ) * (G.minDegree : ℝ)
          = ((m - 2 : ℕ) : ℝ) * ∑ v : V, (G.minDegree : ℝ) * (v0 v * v0 v) := by
            rw [← Finset.mul_sum]; change _ = _ * (_ * (v0 ⬝ᵥ v0)); rw [hv0_norm, mul_one]
      _ ≤ ((m - 2 : ℕ) : ℝ) * ∑ v : V, (G.degree v : ℝ) * v0 v * v0 v := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ ↦ ?_) (by positivity)
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (G.minDegree_le_degree v))
              (mul_self_nonneg (v0 v))
  rw [hA_eq, hAB_eq] at hweyl
  linarith

/-- Any finite graph on at least `3` vertices admitting a cut vertex satisfies
`G.algebraicConnectivity ≤ 1`. -/
theorem algebraicConnectivity_le_one_of_isCutVertex {V : Type*} [Fintype V] (G : SimpleGraph V)
    {v : V} (hv : G.IsCutVertex v) (hcard : 3 ≤ Fintype.card V) :
    G.algebraicConnectivity ≤ 1 := by
  classical
  have hdisc : ¬ (G.induce (({v} : Finset V)ᶜ : Set V)).Connected := by
    intro hconn
    obtain ⟨u, w, huv, hwv, -, hall⟩ :=
      SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support.mp hv
    obtain ⟨q⟩ := hconn ⟨u, by simp [huv]⟩ ⟨w, by simp [hwv]⟩
    let f : G.induce (({v} : Finset V)ᶜ : Set V) →g G := (Embedding.induce (G := G) _).toHom
    have hvp : v ∈ (q.map f).support := hall (q.map f)
    rw [Walk.support_map f q, List.mem_map] at hvp
    obtain ⟨y, -, hy⟩ := hvp
    have hy' : y.1 = v := hy
    have hy_mem := y.2
    simp [hy'] at hy_mem
  simpa using algebraicConnectivity_le_card_of_not_connected_induce_compl G {v}
    (by simpa using hcard) hdisc

/-- Upper bound `a(G × K_m) ≤ (m - 1) * a(G)` for `2 ≤ m`. -/
theorem algebraicConnectivity_tensorProd_top_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    {m : ℕ} (hm : 2 ≤ m) :
    (G.tensorProd (⊤ : SimpleGraph (Fin m))).algebraicConnectivity ≤
      ((m : ℝ) - 1) * G.algebraicConnectivity := by
  rw [algebraicConnectivity_tensorProd_top G hm]
  exact min_le_left _ _

/-- Upper bound `a(β_m(G)) ≤ (m - 1) * a(L(G))` for `2 ≤ m`. -/
theorem algebraicConnectivity_betaProd_le_mul {V : Type*} (G : SimpleGraph V)
    [Fintype G.edgeSet] {m : ℕ} (hm : 2 ≤ m) :
    (betaProd m G).algebraicConnectivity ≤ ((m : ℝ) - 1) * G.lineGraph.algebraicConnectivity :=
  algebraicConnectivity_tensorProd_top_le G.lineGraph hm

/-- If `L(G)` has a cut vertex and at least `3` vertices (edges of `G`), then
`a(β_m(G)) ≤ m - 1` for `2 ≤ m`. -/
theorem algebraicConnectivity_betaProd_le_of_isCutVertex {V : Type*} (G : SimpleGraph V)
    [Fintype G.edgeSet] {m : ℕ} (hm : 2 ≤ m) {e : G.edgeSet} (he : G.lineGraph.IsCutVertex e)
    (hcard : 3 ≤ Fintype.card G.edgeSet) :
    (betaProd m G).algebraicConnectivity ≤ (m : ℝ) - 1 := by
  have hle1 : G.lineGraph.algebraicConnectivity ≤ 1 :=
    algebraicConnectivity_le_one_of_isCutVertex G.lineGraph he hcard
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hle2 := algebraicConnectivity_betaProd_le_mul G hm
  nlinarith

/-- Positivity of `a(G × K_m)` for `2 ≤ m` on a nontrivial finite vertex set via Weichsel's
connectedness criterion: `0 < a(G × K_m)` iff `G` is connected and either `3 ≤ m` or `G` is
non-bipartite. -/
theorem algebraicConnectivity_tensorProd_top_pos_iff {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) {m : ℕ} (hm : 2 ≤ m) :
    0 < (G.tensorProd (⊤ : SimpleGraph (Fin m))).algebraicConnectivity ↔
      G.Connected ∧ (3 ≤ m ∨ ¬ G.IsBipartite) := by
  have hm_nt : Nontrivial (Fin m) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
  have hKm_conn : (⊤ : SimpleGraph (Fin m)).Connected := SimpleGraph.connected_top
  rw [algebraicConnectivity_pos_iff_connected]
  constructor
  · intro hconn
    have hG_conn : G.Connected := by
      refine ⟨fun u v ↦ ?_⟩
      obtain ⟨w⟩ := hconn (u, ⟨0, by omega⟩) (v, ⟨0, by omega⟩)
      let fstHom : G.tensorProd (⊤ : SimpleGraph (Fin m)) →g G :=
        ⟨Prod.fst, fun {_ _} h ↦ h.1⟩
      exact ⟨w.map fstHom⟩
    refine ⟨hG_conn, ?_⟩
    rcases (SimpleGraph.connected_tensorProd_iff hG_conn hKm_conn).mp hconn with hnb | hKm_nb
    · exact Or.inr hnb
    · left
      by_contra hm3
      have hm2 : m = 2 := by omega
      subst hm2
      exact hKm_nb ⟨⟨id, fun h ↦ h⟩⟩
  · rintro ⟨hG_conn, h3 | hnb⟩
    · exact (Iso.tensorProdComm.connected_iff).mp
        (SimpleGraph.connected_top_tensorProd (by simp; omega) hG_conn)
    · exact (SimpleGraph.connected_tensorProd_iff hG_conn hKm_conn).mpr (Or.inl hnb)

end WeylAndCutVertexBounds

end Papers.arxiv_2308_06040
