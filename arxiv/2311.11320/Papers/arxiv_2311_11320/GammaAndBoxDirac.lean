module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Yumoto, Tatsuhiro Misumi, "Equivalence
   of lattice operators and graph matrices", arXiv:2311.11320 (v3),
   https://arxiv.org/abs/2311.11320v3, DOI: https://doi.org/10.1093/ptep/ptae009. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_11320.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Box-Product Digraph Lifts, Gamma Representations, and Tensor-Unitary Dirac Diagonalization

Cartesian box-product digraph orientations, directional Kronecker matrix lifts, Clifford and
Euclidean gamma-matrix representations, the Fourier-Dirac momentum symbol, and tensor-product
unitary block-diagonalization and kernel dimension formulas for the $D$-dimensional naive lattice
Dirac operator in Jun Yumoto and Tatsuhiro Misumi, *"Equivalence of lattice operators and graph
matrices"* (`arXiv:2311.11320v3`), under standard Lean axioms.

## Main declarations

- `isOrientationOf_digraphPiBoxProd`, `isOrientationOf_digraphBoxProd`, `piDirectionalLift_mulVec`,
  `piDirectionalLift_mul_self`, `piDirectionalLift_mul_comm`, `sum_piDirectionalLift_adjMatrix`,
  `sum_piDirectionalLift_lapMatrix`, `IsCliffordGammaFamily.rank_eq_gammaRank`,
  `euclideanGamma1D`, `pauliGamma2D`, `nonHermitianClifford2D`, `jordanWignerGamma`,
  `IsCliffordGammaFamily.fourierDiracSymbol_mul_self`,
  `IsCliffordGammaFamily.fourierDiracSymbol_mulVec_eq_zero_iff`,
  `IsCliffordGammaFamily.naiveDiracMatrix_mul_self`,
  `IsCliffordGammaFamily.naiveDiracMatrix_mulVec_eq_zero_iff`, `piTensorMatrix`,
  `spinorTensorUnitary`, `conjTranspose_spinorTensorUnitary_mul_naiveDiracMatrix_mul`,
  `finrank_ker_naiveDiracMatrix_of_unitary_diag`,
  `card_mul_gammaRank_sub_rank_naiveDiracMatrix_of_unitary_diag`.

## Source correspondence

- `draft_lesson.tex`: Section 3.2.3, Eqs. (`\ref{eq:D-dim_graph}`),
  (`\ref{eq:D_matrix}`), (37)–(44) (lines 876–1102) and Appendix A.2, Eqs. (A5)–(A8).

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2311_11320
open Finset Function Matrix
open scoped Matrix Kronecker

/-! ### 1. Cartesian Box Products of Digraphs -/

theorem isLoopless_digraphPiBoxProd {ι : Type*} {V : ι → Type*} {D : ∀ i, Digraph (V i)}
    (h : ∀ i, (D i).IsLoopless) : (digraphPiBoxProd D).IsLoopless := by
  rw [Digraph.isLoopless_iff]; intro x hx
  obtain ⟨i, hadj, _⟩ := digraphPiBoxProd_adj.mp hx; exact (h i).not_adj_self (x i) hadj
theorem isOriented_digraphPiBoxProd {ι : Type*} {V : ι → Type*} {D : ∀ i, Digraph (V i)}
    (h : ∀ i, (D i).IsOriented) : (digraphPiBoxProd D).IsOriented := by
  rw [Digraph.isOriented_iff]; intro x y h₁ h₂
  obtain ⟨i, hadj₁, _⟩ := digraphPiBoxProd_adj.mp h₁
  obtain ⟨j, hadj₂, heq₂⟩ := digraphPiBoxProd_adj.mp h₂
  by_cases hij : i = j
  · subst hij; exact (h i).not_adj_symm hadj₁ hadj₂
  · exact (h i).isLoopless.ne_of_adj hadj₁ (heq₂ i hij).symm
/-- If each $D_i$ orients $G_i$, then $\Box_i D_i$ orients $\Box_i G_i$. -/
theorem isOrientationOf_digraphPiBoxProd {ι : Type*} {V : ι → Type*} {D : ∀ i, Digraph (V i)}
    {G : ∀ i, SimpleGraph (V i)} (h : ∀ i, (D i).IsOrientationOf (G i)) :
    (digraphPiBoxProd D).IsOrientationOf (SimpleGraph.piBoxProd G) := by
  rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse,
    ← Digraph.isOriented_iff_inf_reverse_eq_bot]
  refine ⟨isOriented_digraphPiBoxProd fun i ↦ (h i).isOriented, ?_⟩
  ext x y; simp only [Digraph.sup_adj, Digraph.reverse_adj, SimpleGraph.toDigraph_adj,
    digraphPiBoxProd_adj, SimpleGraph.piBoxProd_adj]
  refine ⟨?_, fun ⟨i, hadj, heq⟩ ↦ ((h i).adj_or_adj_of_adj hadj).elim
    (fun hxy ↦ Or.inl ⟨i, hxy, heq⟩) fun hyx ↦ Or.inr ⟨i, hyx, fun j hj ↦ (heq j hj).symm⟩⟩
  rintro (⟨i, hadj, heq⟩ | ⟨i, hadj, heq⟩)
  · exact ⟨i, (h i).adj_of_adj hadj, heq⟩
  · exact ⟨i, ((h i).adj_of_adj hadj).symm, fun j hj ↦ (heq j hj).symm⟩
theorem isLoopless_digraphBoxProd {V W : Type*} {D₁ : Digraph V} {D₂ : Digraph W}
    (h₁ : D₁.IsLoopless) (h₂ : D₂.IsLoopless) : (digraphBoxProd D₁ D₂).IsLoopless := by
  rw [Digraph.isLoopless_iff]; rintro ⟨u, v⟩ h
  exact (digraphBoxProd_adj.mp h).elim (fun ⟨hadj, _⟩ ↦ h₁.not_adj_self u hadj)
    fun ⟨_, hadj⟩ ↦ h₂.not_adj_self v hadj
theorem isOriented_digraphBoxProd {V W : Type*} {D₁ : Digraph V} {D₂ : Digraph W}
    (h₁ : D₁.IsOriented) (h₂ : D₂.IsOriented) : (digraphBoxProd D₁ D₂).IsOriented := by
  rw [Digraph.isOriented_iff]; intro x y h₁' h₂'
  rcases digraphBoxProd_adj.mp h₁' with ⟨hadj₁, _⟩ | ⟨heq₁, hadj₁⟩ <;>
    rcases digraphBoxProd_adj.mp h₂' with ⟨hadj₂, _⟩ | ⟨heq₂, hadj₂⟩
  · exact h₁.not_adj_symm hadj₁ hadj₂
  · exact h₁.isLoopless.ne_of_adj hadj₁ heq₂.symm
  · exact h₁.isLoopless.ne_of_adj hadj₂ heq₁.symm
  · exact h₂.not_adj_symm hadj₁ hadj₂
/-- If $D_1, D_2$ orient $G_1, G_2$, then $D_1 \Box D_2$ orients $G_1 \Box G_2$. -/
theorem isOrientationOf_digraphBoxProd {V W : Type*} {D₁ : Digraph V} {D₂ : Digraph W}
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (h₁ : D₁.IsOrientationOf G₁) (h₂ : D₂.IsOrientationOf G₂) :
    (digraphBoxProd D₁ D₂).IsOrientationOf (G₁.boxProd G₂) := by
  rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse,
    ← Digraph.isOriented_iff_inf_reverse_eq_bot]
  refine ⟨isOriented_digraphBoxProd h₁.isOriented h₂.isOriented, ?_⟩
  ext x y; simp only [Digraph.sup_adj, Digraph.reverse_adj, SimpleGraph.toDigraph_adj,
    digraphBoxProd_adj, SimpleGraph.boxProd_adj]
  refine ⟨?_, ?_⟩
  · rintro ((⟨h, heq⟩ | ⟨heq, h⟩) | (⟨h, heq⟩ | ⟨heq, h⟩))
    · exact Or.inl ⟨h₁.adj_of_adj h, heq⟩
    · exact Or.inr ⟨h₂.adj_of_adj h, heq⟩
    · exact Or.inl ⟨(h₁.adj_of_adj h).symm, heq.symm⟩
    · exact Or.inr ⟨(h₂.adj_of_adj h).symm, heq.symm⟩
  · rintro (⟨hadj, heq⟩ | ⟨hadj, heq⟩)
    · exact (h₁.adj_or_adj_of_adj hadj).elim (fun hxy ↦ Or.inl (Or.inl ⟨hxy, heq⟩))
        fun hyx ↦ Or.inr (Or.inl ⟨hyx, heq.symm⟩)
    · exact (h₂.adj_or_adj_of_adj hadj).elim (fun hxy ↦ Or.inl (Or.inr ⟨heq, hxy⟩))
        fun hyx ↦ Or.inr (Or.inr ⟨heq.symm, hyx⟩)

/-! ### 2. Directional Kronecker Lifts and Adjacency / Laplacian Sums -/

section PiDirectionalLift
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*} [∀ j, DecidableEq (V j)]

@[simp] theorem piDirectionalLift_zero {R : Type*} [Zero R] (i : ι) :
    piDirectionalLift i (0 : Matrix (V i) (V i) R) = 0 := by ext x y; simp
@[simp] theorem piDirectionalLift_one {R : Type*} [Zero R] [One R] (i : ι) :
    piDirectionalLift i (1 : Matrix (V i) (V i) R) = 1 := by
  ext x y; simp only [piDirectionalLift_apply, Matrix.one_apply, ← ite_and]
  exact if_congr ⟨fun ⟨h₁, h₂⟩ ↦ funext fun j ↦ if hji : j = i then hji ▸ h₂ else h₁ j hji,
    fun hxy ↦ ⟨fun j _ ↦ congrFun hxy j, congrFun hxy i⟩⟩ rfl rfl
theorem piDirectionalLift_add {R : Type*} [AddZeroClass R] (i : ι) (M N : Matrix (V i) (V i) R) :
    piDirectionalLift i (M + N) = piDirectionalLift i M + piDirectionalLift i N := by
  ext x y; simp only [piDirectionalLift_apply, Matrix.add_apply]; split_ifs <;> simp
theorem piDirectionalLift_neg {R : Type*} [SubtractionMonoid R] (i : ι)
    (M : Matrix (V i) (V i) R) : piDirectionalLift i (-M) = -piDirectionalLift i M := by
  ext x y; simp only [piDirectionalLift_apply, Matrix.neg_apply]; split_ifs <;> simp
theorem piDirectionalLift_sub {R : Type*} [SubtractionMonoid R] (i : ι)
    (M N : Matrix (V i) (V i) R) :
    piDirectionalLift i (M - N) = piDirectionalLift i M - piDirectionalLift i N := by
  ext x y; simp only [piDirectionalLift_apply, Matrix.sub_apply]; split_ifs <;> simp
theorem piDirectionalLift_smul {α R : Type*} [Zero R] [SMulZeroClass α R] (i : ι) (c : α)
    (M : Matrix (V i) (V i) R) : piDirectionalLift i (c • M) = c • piDirectionalLift i M := by
  ext x y; simp only [piDirectionalLift_apply, Matrix.smul_apply]; split_ifs <;> simp
@[simp] theorem transpose_piDirectionalLift {R : Type*} [Zero R] (i : ι)
    (M : Matrix (V i) (V i) R) : (piDirectionalLift i M)ᵀ = piDirectionalLift i Mᵀ := by
  ext x y; simp only [Matrix.transpose_apply, piDirectionalLift_apply]
  exact if_congr ⟨fun h j hj ↦ (h j hj).symm, fun h j hj ↦ (h j hj).symm⟩ rfl rfl
@[simp] theorem conjTranspose_piDirectionalLift {R : Type*} [AddMonoid R] [StarAddMonoid R]
    (i : ι) (M : Matrix (V i) (V i) R) : (piDirectionalLift i M)ᴴ = piDirectionalLift i Mᴴ := by
  ext x y; simp only [Matrix.conjTranspose_apply, piDirectionalLift_apply]
  rw [if_congr ⟨fun h j hj ↦ (h j hj).symm, fun h j hj ↦ (h j hj).symm⟩ rfl rfl]; split_ifs <;> simp

/-- Sum of directional lifts of adjacency matrices of loopless digraphs. -/
theorem sum_piDirectionalLift_adjMatrix {D : ∀ i, Digraph (V i)}
    (hD : ∀ i, (D i).IsLoopless) (R : Type*) [AddCommMonoidWithOne R] :
    (∑ i : ι, piDirectionalLift i ((D i).adjMatrix R)) = (digraphPiBoxProd D).adjMatrix R := by
  classical
  ext x y; simp only [Matrix.sum_apply, piDirectionalLift_apply, Digraph.adjMatrix_apply,
    digraphPiBoxProd_adj, ← ite_and]
  split_ifs with hadj
  · rcases hadj with ⟨i₀, hi₀_adj, hi₀_eq⟩; rw [sum_eq_single i₀]
    · exact ite_eq_left_iff.mpr fun h ↦ (h ⟨hi₀_eq, hi₀_adj⟩).elim
    · exact fun i _ hii₀ ↦ ite_eq_right_iff.mpr fun ⟨h₁, _⟩ ↦
        ((hD i₀).ne_of_adj hi₀_adj (h₁ i₀ hii₀.symm)).elim
    · exact fun hi₀ ↦ (hi₀ (mem_univ i₀)).elim
  · exact sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun ⟨h₁, h₂⟩ ↦ (hadj ⟨i, h₂, h₁⟩).elim
theorem sum_piDirectionalLift_antiSymmAdjMatrix {D : ∀ i, Digraph (V i)}
    (hD : ∀ i, (D i).IsLoopless) (R : Type*) [Ring R] :
    (∑ i : ι, piDirectionalLift i (antiSymmAdjMatrix (D i) R)) =
      antiSymmAdjMatrix (digraphPiBoxProd D) R := by
  simp_rw [antiSymmAdjMatrix_def, piDirectionalLift_sub, ← transpose_piDirectionalLift,
    sum_sub_distrib, ← Matrix.transpose_sum, sum_piDirectionalLift_adjMatrix hD R]

variable [∀ j, Fintype (V j)]
private lemma sum_slice_eq_sum_filter {α : Type*} [AddCommMonoid α] (i : ι) (x : ∀ j, V j)
    (f : (∀ j, V j) → α) : (∑ y_i : V i, f (update x i y_i)) =
      ∑ y ∈ univ.filter (fun y : ∀ j, V j ↦ ∀ j, j ≠ i → x j = y j), f y := by
  have hupd : ∀ y ∈ univ.filter (fun y : ∀ j, V j ↦ ∀ j, j ≠ i → x j = y j),
      update x i (y i) = y := fun y hy ↦ funext fun j ↦
    if hj : j = i then hj ▸ update_self i (y i) x else by
      rw [update_of_ne hj, (mem_filter.mp hy).2 j hj]
  exact (sum_bij' (fun y _ ↦ y i) (fun y_i _ ↦ update x i y_i) (fun _ _ ↦ mem_univ _)
    (fun y_i _ ↦ mem_filter.mpr ⟨mem_univ _, fun j hj ↦ (update_of_ne hj y_i x).symm⟩) hupd
    (fun y_i _ ↦ update_self i y_i x) fun y hy ↦ by rw [hupd y hy]).symm
theorem piDirectionalLift_mulVec {R : Type*} [Semiring R] (i : ι)
    (M : Matrix (V i) (V i) R) (v : (∀ j, V j) → R) (x : ∀ j, V j) :
    (piDirectionalLift i M *ᵥ v) x = (M *ᵥ fun y_i ↦ v (update x i y_i)) (x i) := by
  simp only [Matrix.mulVec, dotProduct, piDirectionalLift_apply, ite_mul, zero_mul, ← sum_filter]
  rw [← sum_slice_eq_sum_filter i x fun y ↦ M (x i) (y i) * v y]; simp only [update_self]
theorem piDirectionalLift_mul_self {R : Type*} [Semiring R] (i : ι) (M N : Matrix (V i) (V i) R) :
    piDirectionalLift i M * piDirectionalLift i N = piDirectionalLift i (M * N) := by
  ext x z; change (piDirectionalLift i M *ᵥ fun y ↦ piDirectionalLift i N y z) x = _
  rw [piDirectionalLift_mulVec]
  simp only [Matrix.mulVec, dotProduct, piDirectionalLift_apply, Matrix.mul_apply]
  have hcond : ∀ y_i : V i, (∀ j, j ≠ i → update x i y_i j = z j) ↔ (∀ j, j ≠ i → x j = z j) :=
    fun y_i ↦ forall_congr' fun j ↦ imp_congr_right fun hj ↦ by rw [update_of_ne hj]
  simp only [hcond]; split_ifs <;> simp
theorem piDirectionalLift_mul_of_ne {R : Type*} [Semiring R] {i j : ι} (h : i ≠ j)
    (M : Matrix (V i) (V i) R) (N : Matrix (V j) (V j) R) (x z : ∀ k, V k) :
    (piDirectionalLift i M * piDirectionalLift j N) x z =
      if ∀ k, k ≠ i → k ≠ j → x k = z k then M (x i) (z i) * N (x j) (z j) else 0 := by
  change (piDirectionalLift i M *ᵥ fun y ↦ piDirectionalLift j N y z) x = _
  rw [piDirectionalLift_mulVec]; simp only [Matrix.mulVec, dotProduct, piDirectionalLift_apply]
  split_ifs with hxz
  · rw [sum_eq_single (z i)]
    · split_ifs with hcond
      · rw [update_of_ne h.symm]
      · exact (hcond fun k hkj ↦ if hki : k = i then by subst hki; simp
          else by rw [update_of_ne hki]; exact hxz k hki hkj).elim
    · intro y_i _ hyi; split_ifs with hcond <;>
        [exact (hyi (by simpa using hcond i h)).elim; exact mul_zero _]
    · exact fun hzi ↦ (hzi (mem_univ (z i))).elim
  · refine sum_eq_zero fun y_i _ ↦ ?_; split_ifs with hcond
    · exact (hxz fun k hki hkj ↦ by simpa [update_of_ne hki] using hcond k hkj).elim
    · exact mul_zero _
theorem piDirectionalLift_mul_comm {R : Type*} [CommSemiring R] {i j : ι} (h : i ≠ j)
    (M : Matrix (V i) (V i) R) (N : Matrix (V j) (V j) R) :
    piDirectionalLift i M * piDirectionalLift j N =
      piDirectionalLift j N * piDirectionalLift i M := by
  ext x z; rw [piDirectionalLift_mul_of_ne h, piDirectionalLift_mul_of_ne h.symm]
  rw [if_congr ⟨fun h' k hki hkj ↦ h' k hkj hki, fun h' k hkj hki ↦ h' k hki hkj⟩ rfl rfl]
  split_ifs <;> simp [mul_comm]
private lemma sum_neighborFinset_eq_sum_ite {W R : Type*} [Fintype W] [AddCommMonoid R]
    (H : SimpleGraph W) [DecidableRel H.Adj] (w : W) (f : W → R) :
    ∑ u ∈ H.neighborFinset w, f u = ∑ u : W, if H.Adj w u then f u else 0 := by
  rw [← sum_filter]; exact sum_congr (by ext u; simp [SimpleGraph.mem_neighborFinset]) fun _ _ ↦ rfl

/-- Sum of directional lifts of factor Laplacian matrices equals the box-product Laplacian. -/
theorem sum_piDirectionalLift_lapMatrix {R : Type*} [Ring R]
    (G : ∀ i, SimpleGraph (V i)) [∀ i, DecidableRel (G i).Adj] :
    (∑ i : ι, piDirectionalLift i ((G i).lapMatrix R)) =
      (SimpleGraph.piBoxProd G).lapMatrix R := by
  refine Matrix.ext_of_mulVec_single fun z ↦ funext fun x ↦ ?_
  set v : (∀ i, V i) → R := Pi.single z 1
  rw [Matrix.sum_mulVec, Finset.sum_apply, SimpleGraph.lapMatrix_mulVec_apply',
    sum_neighborFinset_eq_sum_ite (SimpleGraph.piBoxProd G)]
  have hslice : ∀ i : ι, (piDirectionalLift i ((G i).lapMatrix R) *ᵥ v) x =
      ∑ y, if (∀ j, j ≠ i → x j = y j) ∧ (G i).Adj (x i) (y i) then v x - v y else 0 := fun i ↦ by
    rw [piDirectionalLift_mulVec, SimpleGraph.lapMatrix_mulVec_apply', update_eq_self,
      sum_neighborFinset_eq_sum_ite (G i)]; simp_rw [ite_and]
    rw [← sum_filter (p := fun y : ∀ j, V j ↦ ∀ j, j ≠ i → x j = y j),
      ← sum_slice_eq_sum_filter i x fun y ↦ if (G i).Adj (x i) (y i) then v x - v y else 0]
    simp only [update_self]
  simp_rw [hslice]; rw [sum_comm]; refine sum_congr rfl fun y _ ↦ ?_
  by_cases hadj : (SimpleGraph.piBoxProd G).Adj x y
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hadj).elim]
    rcases SimpleGraph.piBoxProd_adj.mp hadj with ⟨i₀, hi₀_adj, hi₀_eq⟩; rw [sum_eq_single i₀]
    · exact ite_eq_left_iff.mpr fun h ↦ (h ⟨hi₀_eq, hi₀_adj⟩).elim
    · exact fun i _ hii₀ ↦ ite_eq_right_iff.mpr fun ⟨h₁, _⟩ ↦
        ((G i₀).ne_of_adj hi₀_adj (h₁ i₀ hii₀.symm)).elim
    · exact fun hi₀ ↦ (hi₀ (mem_univ i₀)).elim
  · rw [ite_eq_right_iff.mpr fun h ↦ (hadj h).elim]
    exact sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun ⟨h₁, h₂⟩ ↦
      (hadj (SimpleGraph.piBoxProd_adj.mpr ⟨i, h₂, h₁⟩)).elim

end PiDirectionalLift

/-! ### 3. Clifford and Euclidean Gamma Matrix Algebra, Rank, and Concrete Representations -/

section CliffordAndEuclideanGamma
variable {ι S : Type*} [Fintype S] [DecidableEq S] {γ : ι → Matrix S S ℂ}

theorem IsCliffordGammaFamily.mul_self (hγ : IsCliffordGammaFamily γ) (μ : ι) :
    γ μ * γ μ = 1 := by
  have h := hγ.anticomm μ μ; simp only [↓reduceIte, ← two_smul ℂ (γ μ * γ μ)] at h
  simpa [inv_smul_smul₀ (two_ne_zero : (2 : ℂ) ≠ 0)] using congrArg ((2 : ℂ)⁻¹ • ·) h
theorem IsEuclideanGammaFamily.conjTranspose_mul_self (hγ : IsEuclideanGammaFamily γ) (μ : ι) :
    (γ μ)ᴴ * γ μ = 1 := by rw [hγ.hermitian μ, hγ.toIsCliffordGammaFamily.mul_self μ]
theorem IsCliffordGammaFamily.anticomm_of_ne (hγ : IsCliffordGammaFamily γ) {μ ν : ι}
    (h : μ ≠ ν) : γ μ * γ ν + γ ν * γ μ = 0 := by simpa [h] using hγ.anticomm μ ν
theorem IsCliffordGammaFamily.mul_eq_neg_mul_of_ne (hγ : IsCliffordGammaFamily γ) {μ ν : ι}
    (h : μ ≠ ν) : γ μ * γ ν = -(γ ν * γ μ) :=
  eq_neg_of_add_eq_zero_left (hγ.anticomm_of_ne h)
theorem IsCliffordGammaFamily.det_ne_zero (hγ : IsCliffordGammaFamily γ) (μ : ι) :
    (γ μ).det ≠ 0 :=
  left_ne_zero_of_mul_eq_one (by rw [← Matrix.det_mul, hγ.mul_self μ, Matrix.det_one])
/-- Every gamma matrix in a Clifford gamma family has full matrix rank equal to `gammaRank γ`. -/
theorem IsCliffordGammaFamily.rank_eq_gammaRank (hγ : IsCliffordGammaFamily γ) (μ : ι) :
    (γ μ).rank = gammaRank γ := by
  rw [gammaRank_eq_card]; exact Matrix.rank_of_det_ne_zero (hγ.det_ne_zero μ)
/-- The 1D Euclidean gamma-matrix family `γ 0 = 1` on `Fin 1`. -/
def euclideanGamma1D : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 1
theorem euclideanGamma1D_def :
    euclideanGamma1D = fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℂ) := by rfl
@[simp, grind =] theorem euclideanGamma1D_apply (μ : Fin 1) : euclideanGamma1D μ = 1 := by rfl
theorem isEuclideanGammaFamily_euclideanGamma1D : IsEuclideanGammaFamily euclideanGamma1D where
  hermitian _ := Matrix.conjTranspose_one
  anticomm μ ν := by simp [Subsingleton.elim μ ν, two_smul]
theorem isCliffordGammaFamily_euclideanGamma1D : IsCliffordGammaFamily euclideanGamma1D :=
  isEuclideanGammaFamily_euclideanGamma1D.toIsCliffordGammaFamily
theorem gammaRank_euclideanGamma1D : gammaRank euclideanGamma1D = 1 := by simp
/-- The 2D Euclidean Pauli gamma-matrix family $(\sigma_1, \sigma_3)$ on `Fin 2`. -/
def pauliGamma2D : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => ![![0, 1], ![1, 0]]
  | 1 => ![![1, 0], ![0, -1]]
theorem pauliGamma2D_def : pauliGamma2D = fun μ : Fin 2 ↦
    if μ = 0 then ![![(0 : ℂ), 1], ![1, 0]] else ![![1, 0], ![0, -1]] := by
  ext μ i j; fin_cases μ <;> rfl
@[simp, grind =] theorem pauliGamma2D_zero : pauliGamma2D 0 = ![![(0 : ℂ), 1], ![1, 0]] := by rfl
@[simp, grind =] theorem pauliGamma2D_one : pauliGamma2D 1 = ![![(1 : ℂ), 0], ![0, -1]] := by rfl
theorem isEuclideanGammaFamily_pauliGamma2D : IsEuclideanGammaFamily pauliGamma2D where
  hermitian μ := by
    ext i j; rw [Matrix.conjTranspose_apply]; fin_cases μ <;> fin_cases i <;> fin_cases j <;> simp
  anticomm μ ν := by
    ext i j
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases μ <;> fin_cases ν <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
theorem isCliffordGammaFamily_pauliGamma2D : IsCliffordGammaFamily pauliGamma2D :=
  isEuclideanGammaFamily_pauliGamma2D.toIsCliffordGammaFamily
theorem gammaRank_pauliGamma2D : gammaRank pauliGamma2D = 2 := by simp
/-- A non-Hermitian 2D Clifford gamma-matrix family on `Fin 2`, witnessing that
`IsCliffordGammaFamily` strictly generalizes `IsEuclideanGammaFamily`. -/
noncomputable def nonHermitianClifford2D : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => ![![0, 2], ![1 / 2, 0]]
  | 1 => ![![1, 0], ![0, -1]]
@[simp, grind =] theorem nonHermitianClifford2D_zero :
    nonHermitianClifford2D 0 = ![![(0 : ℂ), 2], ![1 / 2, 0]] := by rfl
@[simp, grind =] theorem nonHermitianClifford2D_one :
    nonHermitianClifford2D 1 = ![![(1 : ℂ), 0], ![0, -1]] := by rfl
theorem isCliffordGammaFamily_nonHermitianClifford2D :
    IsCliffordGammaFamily nonHermitianClifford2D where
  anticomm μ ν := by
    ext i j
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases μ <;> fin_cases ν <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
theorem not_isEuclideanGammaFamily_nonHermitianClifford2D :
    ¬ IsEuclideanGammaFamily nonHermitianClifford2D := fun h ↦ by
  have h01 := congrFun (congrFun (h.hermitian 0) 0) 1
  rw [Matrix.conjTranspose_apply] at h01
  simp only [nonHermitianClifford2D_zero, Matrix.cons_val_one, Matrix.cons_val_zero] at h01
  norm_num at h01
/-- The $D$-dimensional Jordan–Wigner Euclidean gamma-matrix family on `Fin D → Bool`. -/
def jordanWignerGamma (D : ℕ) (μ : Fin D) : Matrix (Fin D → Bool) (Fin D → Bool) ℂ :=
  Matrix.of fun x y ↦
    if y = update x μ (!x μ) then ∏ ν ∈ univ.filter (· < μ), (if x ν then (-1 : ℂ) else 1) else 0
theorem jordanWignerGamma_def (D : ℕ) (μ : Fin D) :
    jordanWignerGamma D μ = Matrix.of fun x y ↦ if y = update x μ (!x μ) then
      ∏ ν ∈ univ.filter (· < μ), (if x ν then (-1 : ℂ) else 1) else 0 := by rfl
@[simp, grind =] theorem jordanWignerGamma_apply (D : ℕ) (μ : Fin D) (x y : Fin D → Bool) :
    jordanWignerGamma D μ x y = if y = update x μ (!x μ) then
      ∏ ν ∈ univ.filter (· < μ), (if x ν then (-1 : ℂ) else 1) else 0 := by rfl
theorem gammaRank_jordanWignerGamma (D : ℕ) : gammaRank (jordanWignerGamma D) = 2 ^ D := by simp
private def jwFlip {D : ℕ} (μ : Fin D) (x : Fin D → Bool) : Fin D → Bool := update x μ (!x μ)
private def jwSign {D : ℕ} (μ : Fin D) (x : Fin D → Bool) : ℂ :=
  ∏ ν ∈ univ.filter (· < μ), (if x ν then (-1 : ℂ) else 1)
private lemma jwFlip_involutive {D : ℕ} (μ : Fin D) (x : Fin D → Bool) :
    jwFlip μ (jwFlip μ x) = x := by
  ext ν; by_cases h : ν = μ <;> [subst h; skip] <;> simp [jwFlip, *]
private lemma jwSign_jwFlip_of_le {D : ℕ} {μ ν : Fin D} (h : μ ≤ ν) (x : Fin D → Bool) :
    jwSign μ (jwFlip ν x) = jwSign μ x :=
  prod_congr rfl fun ρ hρ ↦ by simp [jwFlip, ne_of_lt (lt_of_lt_of_le (mem_filter.mp hρ).2 h)]
private lemma jwSign_jwFlip_of_lt {D : ℕ} {μ ν : Fin D} (h : ν < μ) (x : Fin D → Bool) :
    jwSign μ (jwFlip ν x) = -jwSign μ x := by
  dsimp [jwSign]; have hmem : ν ∈ univ.filter (· < μ) := mem_filter.mpr ⟨mem_univ _, h⟩
  rw [← mul_prod_erase _ _ hmem, ← mul_prod_erase _ _ hmem]
  have hhead : (if jwFlip ν x ν then (-1 : ℂ) else 1) = -(if x ν then (-1 : ℂ) else 1) := by
    simp only [jwFlip, update_self]; cases x ν <;> norm_num
  have htail : ∏ ρ ∈ (univ.filter (· < μ)).erase ν, (if jwFlip ν x ρ then (-1 : ℂ) else 1) =
      ∏ ρ ∈ (univ.filter (· < μ)).erase ν, (if x ρ then (-1 : ℂ) else 1) :=
    prod_congr rfl fun ρ hρ ↦ by simp [jwFlip, (mem_erase.mp hρ).1]
  rw [hhead, htail, neg_mul]
private lemma jordanWignerGamma_mul_apply (D : ℕ) (μ ν : Fin D) (x z : Fin D → Bool) :
    (jordanWignerGamma D μ * jordanWignerGamma D ν) x z =
      if z = jwFlip ν (jwFlip μ x) then jwSign μ x * jwSign ν (jwFlip μ x) else 0 := by
  rw [Matrix.mul_apply]; simp only [jordanWignerGamma_apply]
  change ∑ y, (if y = jwFlip μ x then jwSign μ x else 0) *
    (if z = jwFlip ν y then jwSign ν y else 0) = _
  rw [sum_eq_single (jwFlip μ x)] <;> [simp; (intro y _ hy; simp [hy]);
    exact fun h ↦ (h (mem_univ _)).elim]

/-- For every $D \in \mathbb{N}$, `jordanWignerGamma D` is a Euclidean gamma-matrix family. -/
theorem isEuclideanGammaFamily_jordanWignerGamma (D : ℕ) :
    IsEuclideanGammaFamily (jordanWignerGamma D) where
  hermitian μ := by
    ext x y; rw [Matrix.conjTranspose_apply]
    change star (if x = jwFlip μ y then jwSign μ y else 0) =
      if y = jwFlip μ x then jwSign μ x else 0
    have hiff : (x = jwFlip μ y) ↔ (y = jwFlip μ x) :=
      ⟨fun h ↦ by rw [h, jwFlip_involutive], fun h ↦ by rw [h, jwFlip_involutive]⟩
    rw [if_congr hiff rfl rfl]; split_ifs with h
    · have hstar : star (jwSign μ y) = jwSign μ y := by
        simp only [jwSign, Complex.star_def, map_prod]
        exact prod_congr rfl fun ν _ ↦ by cases y ν <;> simp
      rw [hstar, h, jwSign_jwFlip_of_le le_rfl]
    · exact star_zero _
  anticomm μ ν := by
    by_cases hμν : μ = ν
    · subst hμν; simp only [↓reduceIte]; ext x z
      have hsq : jwSign μ x * jwSign μ x = 1 := by
        dsimp [jwSign]; rw [← prod_mul_distrib]
        exact prod_eq_one fun ρ _ ↦ by cases x ρ <;> norm_num
      rw [Matrix.add_apply, jordanWignerGamma_mul_apply, jwFlip_involutive,
        jwSign_jwFlip_of_le le_rfl, hsq, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases hzx : z = x <;> [subst hzx; skip] <;> simp [Ne.symm, *]; norm_num
    · simp only [hμν, ↓reduceIte]; ext x z
      have hcomm : jwFlip μ (jwFlip ν x) = jwFlip ν (jwFlip μ x) := by
        dsimp [jwFlip]; rw [update_of_ne hμν, update_of_ne (Ne.symm hμν)]
        exact update_comm (Ne.symm hμν) (!x ν) (!x μ) x
      rw [Matrix.add_apply, jordanWignerGamma_mul_apply, jordanWignerGamma_mul_apply,
        Matrix.zero_apply, hcomm]
      split_ifs with hz
      · rcases lt_or_gt_of_ne hμν with hlt | hgt
        · rw [jwSign_jwFlip_of_lt hlt, jwSign_jwFlip_of_le (le_of_lt hlt)]; ring
        · rw [jwSign_jwFlip_of_le (le_of_lt hgt), jwSign_jwFlip_of_lt hgt]; ring
      · ring
theorem isCliffordGammaFamily_jordanWignerGamma (D : ℕ) :
    IsCliffordGammaFamily (jordanWignerGamma D) :=
  (isEuclideanGammaFamily_jordanWignerGamma D).toIsCliffordGammaFamily

end CliffordAndEuclideanGamma

/-! ### 4. Fourier-Dirac Momentum Symbol -/

private lemma two_smul_sum_sum_eq {ι M : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid M]
    [Module ℂ M] (f : ι → ι → M) (d : ι → M)
    (h : ∀ μ ν, f μ ν + f ν μ = if μ = ν then (2 : ℂ) • d μ else 0) :
    (2 : ℂ) • ∑ μ : ι, ∑ ν : ι, f μ ν = (2 : ℂ) • ∑ μ : ι, d μ := by
  rw [two_smul]; conv_lhs => enter [2]; rw [sum_comm]
  rw [← sum_add_distrib, smul_sum]; refine sum_congr rfl fun μ _ ↦ ?_
  rw [← sum_add_distrib, show (∑ ν : ι, (f μ ν + f ν μ)) =
    ∑ ν : ι, if μ = ν then (2 : ℂ) • d μ else 0 from sum_congr rfl fun ν _ ↦ h μ ν]; simp

section FourierDirac
variable {ι S : Type*} [Fintype ι] [Fintype S] [DecidableEq S] {γ : ι → Matrix S S ℂ}

/-- Clifford square identity $\hat{\mathcal{D}}(k)^2 =
-\left(4 \sum_\mu k_\mu^2\right) \mathbf{1}_S$. -/
theorem IsCliffordGammaFamily.fourierDiracSymbol_mul_self
    (hγ : IsCliffordGammaFamily γ) (k : ι → ℝ) :
    fourierDiracSymbol γ k * fourierDiracSymbol γ k =
      ((-4 * ∑ μ : ι, (k μ) ^ 2 : ℝ) : ℂ) • (1 : Matrix S S ℂ) := by
  classical
  set A : Matrix S S ℂ := ∑ μ : ι, (k μ : ℂ) • γ μ
  have hprod : fourierDiracSymbol γ k * fourierDiracSymbol γ k = (-4 : ℂ) • (A * A) := by
    rw [fourierDiracSymbol_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1; linear_combination 4 * Complex.I_mul_I
  have hexp : A * A = ∑ μ : ι, ∑ ν : ι, ((k μ * k ν : ℝ) : ℂ) • (γ μ * γ ν) := by
    dsimp [A]; rw [Matrix.sum_mul]; refine sum_congr rfl fun μ _ ↦ ?_
    rw [Matrix.mul_sum]; refine sum_congr rfl fun ν _ ↦ ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have h2A : (2 : ℂ) • (A * A) = (2 : ℂ) • ∑ μ : ι, (((k μ) ^ 2 : ℝ) : ℂ) • (1 : Matrix S S ℂ) := by
    rw [hexp]; refine two_smul_sum_sum_eq _ _ fun μ ν ↦ ?_
    rw [mul_comm (k ν), ← smul_add, hγ.anticomm μ ν]; split_ifs with hμν
    · subst hμν; rw [smul_smul, smul_smul]; congr 1; push_cast; ring
    · exact smul_zero _
  rw [hprod, show (-4 : ℂ) • (A * A) = (-2 : ℂ) • ((2 : ℂ) • (A * A)) by
    rw [smul_smul]; norm_num, h2A, ← Finset.sum_smul, smul_smul, smul_smul]
  congr 1; push_cast; ring

theorem IsEuclideanGammaFamily.conjTranspose_fourierDiracSymbol
    (hγ : IsEuclideanGammaFamily γ) (k : ι → ℝ) :
    (fourierDiracSymbol γ k)ᴴ = -fourierDiracSymbol γ k := by
  rw [fourierDiracSymbol_def, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  have hsum : (∑ μ : ι, ((k μ : ℂ) • γ μ)ᴴ) = ∑ μ : ι, (k μ : ℂ) • γ μ :=
    sum_congr rfl fun μ _ ↦ by
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hγ.hermitian μ]
  rw [show star (2 * Complex.I) = -(2 * Complex.I) by simp, hsum, neg_smul]

/-- Gram identity $\hat{\mathcal{D}}(k)^\dagger \hat{\mathcal{D}}(k) =
\left(4 \sum_\mu k_\mu^2\right) \mathbf{1}_S$. -/
theorem IsEuclideanGammaFamily.conjTranspose_fourierDiracSymbol_mul_self
    (hγ : IsEuclideanGammaFamily γ) (k : ι → ℝ) :
    (fourierDiracSymbol γ k)ᴴ * fourierDiracSymbol γ k =
      ((4 * ∑ μ : ι, (k μ) ^ 2 : ℝ) : ℂ) • (1 : Matrix S S ℂ) := by
  rw [hγ.conjTranspose_fourierDiracSymbol, Matrix.neg_mul,
    hγ.toIsCliffordGammaFamily.fourierDiracSymbol_mul_self, ← neg_smul]
  congr 1; push_cast; ring

theorem IsCliffordGammaFamily.fourierDiracSymbol_eq_zero_iff [Nonempty S]
    (hγ : IsCliffordGammaFamily γ) (k : ι → ℝ) :
    fourierDiracSymbol γ k = 0 ↔ ∀ μ : ι, k μ = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hk ↦ by rw [fourierDiracSymbol_def]; simp [hk]⟩
  have hsq := hγ.fourierDiracSymbol_mul_self k
  rw [h0, Matrix.mul_zero] at hsq; obtain ⟨s₀⟩ := ‹Nonempty S›
  have hentry := (congrFun (congrFun hsq s₀) s₀).symm
  simp only [Matrix.zero_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    Complex.ofReal_eq_zero] at hentry
  exact fun μ ↦ sq_eq_zero_iff.mp <|
    (sum_eq_zero_iff_of_nonneg fun ν _ ↦ sq_nonneg (k ν)).mp (by linarith) μ (mem_univ μ)

/-- Kernel characterization: $\hat{\mathcal{D}}(k) v = 0$ iff $(\forall \mu, k_\mu = 0)$ or
$v = 0$. -/
theorem IsCliffordGammaFamily.fourierDiracSymbol_mulVec_eq_zero_iff
    (hγ : IsCliffordGammaFamily γ) (k : ι → ℝ) (v : S → ℂ) :
    fourierDiracSymbol γ k *ᵥ v = 0 ↔ (∀ μ : ι, k μ = 0) ∨ v = 0 := by
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · by_cases hk : ∀ μ : ι, k μ = 0
    · exact Or.inl hk
    · push Not at hk; obtain ⟨μ₀, hμ₀⟩ := hk
      have hpos : 0 < ∑ μ : ι, (k μ) ^ 2 :=
        sum_pos' (fun μ _ ↦ sq_nonneg _) ⟨μ₀, mem_univ μ₀, sq_pos_of_ne_zero hμ₀⟩
      have hsq : (((-4 * ∑ μ : ι, (k μ) ^ 2 : ℝ) : ℂ) • (1 : Matrix S S ℂ)) *ᵥ v = 0 := by
        rw [← hγ.fourierDiracSymbol_mul_self k, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
      rw [Matrix.smul_mulVec, Matrix.one_mulVec] at hsq
      exact Or.inr ((smul_eq_zero.mp hsq).resolve_left (Complex.ofReal_ne_zero.mpr (by linarith)))
  · rintro (hk | rfl)
    · rw [fourierDiracSymbol_def]; simp [hk]
    · exact Matrix.mulVec_zero _

end FourierDirac

/-! ### 5. Naive Lattice Dirac Matrix and Tensor-Product Unitary Diagonalization -/

section NaiveDiracProperties
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*} [∀ i, DecidableEq (V i)]

theorem IsEuclideanGammaFamily.conjTranspose_naiveDiracMatrix (D : ∀ i, Digraph (V i))
    {S : Type*} [Fintype S] [DecidableEq S] {γ : ι → Matrix S S ℂ}
    (hγ : IsEuclideanGammaFamily γ) : (naiveDiracMatrix D γ)ᴴ = -naiveDiracMatrix D γ := by
  rw [naiveDiracMatrix_def, Matrix.conjTranspose_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun μ _ ↦ ?_
  rw [Matrix.conjTranspose_kronecker, conjTranspose_piDirectionalLift,
    conjTranspose_antiSymmAdjMatrix, hγ.hermitian μ, piDirectionalLift_neg]
  ext ⟨x, s⟩ ⟨y, t⟩; simp [Matrix.kroneckerMap_apply]

variable [∀ i, Fintype (V i)]
/-- Gram identity $\mathcal{D}(G)^\dagger \mathcal{D}(G) =
\sum_\mu (A_{\mathrm{as}}^\dagger A_{\mathrm{as}})_\mu \otimes \mathbf{1}_S$. -/
theorem IsEuclideanGammaFamily.conjTranspose_naiveDiracMatrix_mul_self (D : ∀ i, Digraph (V i))
    {S : Type*} [Fintype S] [DecidableEq S] {γ : ι → Matrix S S ℂ}
    (hγ : IsEuclideanGammaFamily γ) :
    (naiveDiracMatrix D γ)ᴴ * naiveDiracMatrix D γ =
      ∑ μ : ι, piDirectionalLift μ ((antiSymmAdjMatrix (D μ) ℂ)ᴴ * antiSymmAdjMatrix (D μ) ℂ) ⊗ₖ
        (1 : Matrix S S ℂ) := by
  let A := fun μ ↦ piDirectionalLift μ (antiSymmAdjMatrix (D μ) ℂ)
  have hA_comm : ∀ μ ν, (A μ)ᴴ * A ν = (A ν)ᴴ * A μ := fun μ ν ↦
    if hμν : μ = ν then hμν ▸ rfl else by
      simp only [A, conjTranspose_piDirectionalLift, conjTranspose_antiSymmAdjMatrix,
        piDirectionalLift_neg, Matrix.neg_mul, piDirectionalLift_mul_comm hμν]
  have hexp : (naiveDiracMatrix D γ)ᴴ * naiveDiracMatrix D γ =
      ∑ μ : ι, ∑ ν : ι, ((A μ)ᴴ * A ν) ⊗ₖ (γ μ * γ ν) := by
    rw [naiveDiracMatrix_def, Matrix.conjTranspose_sum, Matrix.sum_mul]
    refine sum_congr rfl fun μ _ ↦ ?_; rw [Matrix.mul_sum]; exact sum_congr rfl fun ν _ ↦ by
      rw [Matrix.conjTranspose_kronecker, hγ.hermitian μ, Matrix.mul_kronecker_mul]
  have h2 : (2 : ℂ) • ((naiveDiracMatrix D γ)ᴴ * naiveDiracMatrix D γ) =
      (2 : ℂ) • ∑ μ : ι,
        piDirectionalLift μ ((antiSymmAdjMatrix (D μ) ℂ)ᴴ * antiSymmAdjMatrix (D μ) ℂ) ⊗ₖ
          (1 : Matrix S S ℂ) := by
    rw [hexp]; refine two_smul_sum_sum_eq _ _ fun μ ν ↦ ?_
    rw [hA_comm ν μ, ← Matrix.kronecker_add, hγ.anticomm μ ν]; split_ifs with hμν
    · subst hμν; dsimp [A]
      rw [Matrix.kronecker_smul, conjTranspose_piDirectionalLift, piDirectionalLift_mul_self]
    · simp
  simpa [inv_smul_smul₀ (two_ne_zero : (2 : ℂ) ≠ 0)] using congrArg ((2 : ℂ)⁻¹ • ·) h2

private lemma kronecker_one_mulVec {α S R : Type*} [Fintype α] [Fintype S] [DecidableEq S]
    [NonAssocSemiring R] (M : Matrix α α R) (ψ : α × S → R) (p : α × S) :
    ((M ⊗ₖ (1 : Matrix S S R)) *ᵥ ψ) p = (M *ᵥ fun y ↦ ψ (y, p.2)) p.1 := by
  rcases p with ⟨x, s⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [Fintype.sum_prod_type]; refine sum_congr rfl fun y _ ↦ ?_
  rw [sum_eq_single s] <;> [simp; (intro t _ hts; simp [hts.symm]);
    exact fun hs ↦ (hs (mem_univ s)).elim]
private lemma star_dotProduct_conjTranspose_mul_self_mulVec {α : Type*} [Fintype α]
    (M : Matrix α α ℂ) (ψ : α → ℂ) :
    star ψ ⬝ᵥ ((Mᴴ * M) *ᵥ ψ) = ((∑ a : α, Complex.normSq ((M *ᵥ ψ) a) : ℝ) : ℂ) := by
  have h1 : star ψ ⬝ᵥ ((Mᴴ * M) *ᵥ ψ) = star (M *ᵥ ψ) ⬝ᵥ (M *ᵥ ψ) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]; congr 1; ext a
    simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
  rw [h1]; simp only [dotProduct, Pi.star_apply, RCLike.star_def]; push_cast
  exact sum_congr rfl fun a _ ↦ by apply Complex.ext <;> simp [Complex.normSq_apply]; ring

/-- Clifford square identity $\mathcal{D}(G)^2 =
-\sum_\mu (A_{\mathrm{as}}^\dagger A_{\mathrm{as}})_\mu \otimes \mathbf{1}_S$. -/
theorem IsCliffordGammaFamily.naiveDiracMatrix_mul_self (D : ∀ i, Digraph (V i))
    {S : Type*} [Fintype S] [DecidableEq S] {γ : ι → Matrix S S ℂ}
    (hγ : IsCliffordGammaFamily γ) :
    naiveDiracMatrix D γ * naiveDiracMatrix D γ =
      -∑ μ : ι, piDirectionalLift μ ((antiSymmAdjMatrix (D μ) ℂ)ᴴ * antiSymmAdjMatrix (D μ) ℂ) ⊗ₖ
        (1 : Matrix S S ℂ) := by
  let A := fun μ ↦ piDirectionalLift μ (antiSymmAdjMatrix (D μ) ℂ)
  have hA_sq : ∀ μ, A μ * A μ = -((A μ)ᴴ * A μ) := fun μ ↦ by
    simp only [A, conjTranspose_piDirectionalLift, conjTranspose_antiSymmAdjMatrix,
      piDirectionalLift_neg, Matrix.neg_mul, neg_neg]
  have hexp : naiveDiracMatrix D γ * naiveDiracMatrix D γ =
      ∑ μ : ι, ∑ ν : ι, (A μ * A ν) ⊗ₖ (γ μ * γ ν) := by
    rw [naiveDiracMatrix_def, Matrix.sum_mul]
    refine sum_congr rfl fun μ _ ↦ ?_; rw [Matrix.mul_sum]; exact sum_congr rfl fun ν _ ↦ by
      rw [Matrix.mul_kronecker_mul]
  have h2 : (2 : ℂ) • (naiveDiracMatrix D γ * naiveDiracMatrix D γ) =
      (2 : ℂ) • (-∑ μ : ι,
        piDirectionalLift μ ((antiSymmAdjMatrix (D μ) ℂ)ᴴ * antiSymmAdjMatrix (D μ) ℂ) ⊗ₖ
          (1 : Matrix S S ℂ)) := by
    rw [hexp, ← sum_neg_distrib]
    refine two_smul_sum_sum_eq _ _ fun μ ν ↦ ?_
    by_cases hμν : μ = ν
    · subst hμν
      rw [← Matrix.kronecker_add, hγ.mul_self μ, ← two_smul ℂ (1 : Matrix S S ℂ),
        Matrix.kronecker_smul, hA_sq]
      dsimp [A]; rw [conjTranspose_piDirectionalLift, piDirectionalLift_mul_self]
      ext ⟨x, s⟩ ⟨y, t⟩; simp [Matrix.kroneckerMap_apply]
    · rw [piDirectionalLift_mul_comm hμν, ← Matrix.kronecker_add, hγ.anticomm_of_ne hμν,
        Matrix.kronecker_zero, ite_eq_right_iff.mpr fun h ↦ (hμν h).elim]
  simpa [inv_smul_smul₀ (two_ne_zero : (2 : ℂ) ≠ 0)] using congrArg ((2 : ℂ)⁻¹ • ·) h2

/-- 1D slice kernel characterization for `naiveDiracMatrix D γ`. -/
theorem IsCliffordGammaFamily.naiveDiracMatrix_mulVec_eq_zero_iff (D : ∀ i, Digraph (V i))
    {S : Type*} [Fintype S] [DecidableEq S] {γ : ι → Matrix S S ℂ}
    (hγ : IsCliffordGammaFamily γ) (ψ : (∀ i, V i) × S → ℂ) :
    naiveDiracMatrix D γ *ᵥ ψ = 0 ↔ ∀ (s : S) (μ : ι) (x : ∀ i, V i),
      (antiSymmAdjMatrix (D μ) ℂ *ᵥ fun y_μ ↦ ψ (update x μ y_μ, s)) (x μ) = 0 := by
  let L := fun μ ↦ piDirectionalLift μ (antiSymmAdjMatrix (D μ) ℂ) ⊗ₖ (1 : Matrix S S ℂ)
  have hL_gram : ∀ μ : ι, (L μ)ᴴ * L μ =
      piDirectionalLift μ ((antiSymmAdjMatrix (D μ) ℂ)ᴴ * antiSymmAdjMatrix (D μ) ℂ) ⊗ₖ
        (1 : Matrix S S ℂ) := fun μ ↦ by
    dsimp [L]; rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      Matrix.conjTranspose_one, Matrix.mul_one, conjTranspose_piDirectionalLift,
      piDirectionalLift_mul_self]
  constructor
  · intro h0 s μ x
    have hquad0 : star ψ ⬝ᵥ ((-(naiveDiracMatrix D γ * naiveDiracMatrix D γ)) *ᵥ ψ) = 0 := by
      rw [Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero, neg_zero,
        dotProduct_zero]
    rw [hγ.naiveDiracMatrix_mul_self D, neg_neg] at hquad0; simp_rw [← hL_gram] at hquad0
    rw [Matrix.sum_mulVec, dotProduct_sum] at hquad0
    simp_rw [star_dotProduct_conjTranspose_mul_self_mulVec] at hquad0
    rw [← Complex.ofReal_sum, Complex.ofReal_eq_zero] at hquad0
    have hμ0 := (sum_eq_zero_iff_of_nonneg fun ν _ ↦
      sum_nonneg fun p _ ↦ Complex.normSq_nonneg _).mp hquad0 μ (mem_univ μ)
    have hp0 := (sum_eq_zero_iff_of_nonneg fun p _ ↦
      Complex.normSq_nonneg _).mp hμ0 (x, s) (mem_univ (x, s))
    simpa [L, kronecker_one_mulVec, piDirectionalLift_mulVec] using Complex.normSq_eq_zero.mp hp0
  · intro hslice; ext ⟨x, s⟩
    rw [Pi.zero_apply, naiveDiracMatrix_def, Matrix.sum_mulVec, Finset.sum_apply]
    refine sum_eq_zero fun μ _ ↦ ?_
    have hkr : ((piDirectionalLift μ (antiSymmAdjMatrix (D μ) ℂ) ⊗ₖ γ μ) *ᵥ ψ) (x, s) =
        ∑ t : S, γ μ s t *
          (piDirectionalLift μ (antiSymmAdjMatrix (D μ) ℂ) *ᵥ fun y ↦ ψ (y, t)) x := by
      simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply]
      rw [Fintype.sum_prod_type, sum_comm]
      exact sum_congr rfl fun t _ ↦ by rw [mul_sum]; exact sum_congr rfl fun y _ ↦ by ring
    rw [hkr]; exact sum_eq_zero fun t _ ↦ by rw [piDirectionalLift_mulVec, hslice t μ x, mul_zero]
private lemma finrank_ker_toLin'_eq_card_sub_rank {W : Type*} [Fintype W] [DecidableEq W]
    (M : Matrix W W ℂ) : Module.finrank ℂ (Matrix.toLin' M).ker = Fintype.card W - M.rank := by
  have hrank : M.rank = Module.finrank ℂ (LinearMap.range (Matrix.toLin' M)) := by
    rw [Matrix.rank_eq_finrank_range_toLin M (Pi.basisFun ℂ W) (Pi.basisFun ℂ W),
      Matrix.toLin_eq_toLin']
  have hnull := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' M)
  rw [Module.finrank_fintype_fun_eq_card, ← hrank] at hnull; omega
theorem card_mul_gammaRank_sub_rank_naiveDiracMatrix (D : ∀ i, Digraph (V i))
    {S : Type*} [Fintype S] [DecidableEq S] (γ : ι → Matrix S S ℂ) :
    Fintype.card (∀ μ, V μ) * gammaRank γ - (naiveDiracMatrix D γ).rank =
      Module.finrank ℂ (Matrix.toLin' (naiveDiracMatrix D γ)).ker := by
  rw [finrank_ker_toLin'_eq_card_sub_rank, Fintype.card_prod, gammaRank_eq_card]

end NaiveDiracProperties

section PiTensorMatrix
/-- The indexed tensor-product matrix $\mathcal{U} = \bigotimes_\mu U_\mu$ on `∀ μ, V μ`. -/
noncomputable def piTensorMatrix {ι : Type*} [Fintype ι] {V : ι → Type*}
    (U : ∀ μ, Matrix (V μ) (V μ) ℂ) : Matrix (∀ μ, V μ) (∀ μ, V μ) ℂ :=
  Matrix.of fun x m ↦ ∏ μ : ι, U μ (x μ) (m μ)
theorem piTensorMatrix_def {ι : Type*} [Fintype ι] {V : ι → Type*}
    (U : ∀ μ, Matrix (V μ) (V μ) ℂ) :
    piTensorMatrix U = Matrix.of fun x m ↦ ∏ μ : ι, U μ (x μ) (m μ) := by rfl
@[simp, grind =] theorem piTensorMatrix_apply {ι : Type*} [Fintype ι] {V : ι → Type*}
    (U : ∀ μ, Matrix (V μ) (V μ) ℂ) (x m : ∀ μ, V μ) :
    piTensorMatrix U x m = ∏ μ : ι, U μ (x μ) (m μ) := by rfl
@[simp] theorem conjTranspose_piTensorMatrix {ι : Type*} [Fintype ι] {V : ι → Type*}
    (U : ∀ μ, Matrix (V μ) (V μ) ℂ) : (piTensorMatrix U)ᴴ = piTensorMatrix (fun μ ↦ (U μ)ᴴ) := by
  ext m x; simp [Matrix.conjTranspose_apply, piTensorMatrix_apply, star_prod]
@[simp] theorem piTensorMatrix_one {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ μ, DecidableEq (V μ)] :
    piTensorMatrix (fun μ : ι ↦ (1 : Matrix (V μ) (V μ) ℂ)) = 1 := by
  ext x y; simp [piTensorMatrix_apply, Matrix.one_apply, prod_boole, funext_iff]
theorem piTensorMatrix_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*}
    [∀ μ, Fintype (V μ)] (A B : ∀ μ, Matrix (V μ) (V μ) ℂ) :
    piTensorMatrix A * piTensorMatrix B = piTensorMatrix (fun μ ↦ A μ * B μ) := by
  ext x z; simp only [Matrix.mul_apply, piTensorMatrix_apply, ← prod_mul_distrib]
  exact (Fintype.prod_sum fun μ y_μ ↦ A μ (x μ) y_μ * B μ y_μ (z μ)).symm
private lemma piDirectionalLift_eq_piTensorMatrix_update {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [∀ μ, DecidableEq (V μ)] (μ : ι) (M : Matrix (V μ) (V μ) ℂ) :
    piDirectionalLift μ M = piTensorMatrix (update (fun ν ↦ (1 : Matrix (V ν) (V ν) ℂ)) μ M) := by
  ext x y; rw [piDirectionalLift_apply, piTensorMatrix_apply,
    ← mul_prod_erase univ _ (mem_univ μ), update_self]
  have hcongr : (∏ ν ∈ univ.erase μ,
      update (fun ν ↦ (1 : Matrix (V ν) (V ν) ℂ)) μ M ν (x ν) (y ν)) =
      ∏ ν ∈ univ.erase μ, if x ν = y ν then (1 : ℂ) else 0 :=
    prod_congr rfl fun ν hν ↦ by rw [update_of_ne (mem_erase.mp hν).1, Matrix.one_apply]
  rw [hcongr, prod_boole]; split_ifs <;> simp_all
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*}
  [∀ μ, Fintype (V μ)] [∀ μ, DecidableEq (V μ)]
theorem conjTranspose_piTensorMatrix_mul_self {U : ∀ μ, Matrix (V μ) (V μ) ℂ}
    (hU : ∀ μ, (U μ)ᴴ * U μ = 1) : (piTensorMatrix U)ᴴ * piTensorMatrix U = 1 := by
  rw [conjTranspose_piTensorMatrix, piTensorMatrix_mul]; simp_rw [hU]; exact piTensorMatrix_one
theorem piTensorMatrix_mul_conjTranspose_self {U : ∀ μ, Matrix (V μ) (V μ) ℂ}
    (hU : ∀ μ, (U μ)ᴴ * U μ = 1) : piTensorMatrix U * (piTensorMatrix U)ᴴ = 1 :=
  mul_eq_one_comm.mp (conjTranspose_piTensorMatrix_mul_self hU)
/-- Conjugating `piDirectionalLift μ M` by `piTensorMatrix U` conjugates only the `μ`-th factor. -/
theorem conjTranspose_piTensorMatrix_mul_piDirectionalLift_mul {U : ∀ ν, Matrix (V ν) (V ν) ℂ}
    (hU : ∀ ν, (U ν)ᴴ * U ν = 1) (μ : ι) (M : Matrix (V μ) (V μ) ℂ) :
    (piTensorMatrix U)ᴴ * piDirectionalLift μ M * piTensorMatrix U =
      piDirectionalLift μ ((U μ)ᴴ * M * U μ) := by
  rw [piDirectionalLift_eq_piTensorMatrix_update μ M,
    piDirectionalLift_eq_piTensorMatrix_update μ ((U μ)ᴴ * M * U μ),
    conjTranspose_piTensorMatrix, piTensorMatrix_mul, piTensorMatrix_mul]
  congr 1; ext ν; by_cases hν : ν = μ
  · subst hν; simp
  · simp [update_of_ne hν, hU ν]
/-- The spinor-extended tensor-product matrix $\mathcal{U} \otimes \mathbf{1}_S$. -/
noncomputable def spinorTensorUnitary {κ : Type*} [Fintype κ] {W : κ → Type*}
    (U : ∀ μ, Matrix (W μ) (W μ) ℂ) (S : Type*) [DecidableEq S] :
    Matrix ((∀ μ, W μ) × S) ((∀ μ, W μ) × S) ℂ := piTensorMatrix U ⊗ₖ (1 : Matrix S S ℂ)
theorem spinorTensorUnitary_def {κ : Type*} [Fintype κ] {W : κ → Type*}
    (U : ∀ μ, Matrix (W μ) (W μ) ℂ) (S : Type*) [DecidableEq S] :
    spinorTensorUnitary U S = piTensorMatrix U ⊗ₖ (1 : Matrix S S ℂ) := by rfl
@[simp, grind =] theorem spinorTensorUnitary_apply {κ : Type*} [Fintype κ] {W : κ → Type*}
    (U : ∀ μ, Matrix (W μ) (W μ) ℂ) (S : Type*) [DecidableEq S] (p q : (∀ μ, W μ) × S) :
    spinorTensorUnitary U S p q = piTensorMatrix U p.1 q.1 * (if p.2 = q.2 then 1 else 0) := by
  simp [spinorTensorUnitary_def, Matrix.kroneckerMap_apply, Matrix.one_apply]
theorem conjTranspose_spinorTensorUnitary_mul_self {U : ∀ μ, Matrix (V μ) (V μ) ℂ}
    (hU : ∀ μ, (U μ)ᴴ * U μ = 1) (S : Type*) [Fintype S] [DecidableEq S] :
    (spinorTensorUnitary U S)ᴴ * spinorTensorUnitary U S = 1 := by
  rw [spinorTensorUnitary_def, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    conjTranspose_piTensorMatrix_mul_self hU, Matrix.conjTranspose_one, Matrix.mul_one,
    Matrix.one_kronecker_one]
theorem spinorTensorUnitary_mul_conjTranspose_self {U : ∀ μ, Matrix (V μ) (V μ) ℂ}
    (hU : ∀ μ, (U μ)ᴴ * U μ = 1) (S : Type*) [Fintype S] [DecidableEq S] :
    spinorTensorUnitary U S * (spinorTensorUnitary U S)ᴴ = 1 :=
  mul_eq_one_comm.mp (conjTranspose_spinorTensorUnitary_mul_self hU S)
theorem conjTranspose_spinorTensorUnitary_mul_naiveDiracMatrix_mul_eq_sum
    (D : ∀ i, Digraph (V i)) {U : ∀ μ, Matrix (V μ) (V μ) ℂ} (hU_unit : ∀ μ, (U μ)ᴴ * U μ = 1)
    {S : Type*} [Fintype S] [DecidableEq S] (γ : ι → Matrix S S ℂ) :
    (spinorTensorUnitary U S)ᴴ * naiveDiracMatrix D γ * spinorTensorUnitary U S =
      ∑ μ : ι, piDirectionalLift μ ((U μ)ᴴ * antiSymmAdjMatrix (D μ) ℂ * U μ) ⊗ₖ γ μ := by
  rw [spinorTensorUnitary_def, naiveDiracMatrix_def, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, Matrix.mul_sum, Matrix.sum_mul]
  refine sum_congr rfl fun μ _ ↦ ?_
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    conjTranspose_piTensorMatrix_mul_piDirectionalLift_mul hU_unit]
/-- Momentum-space block-diagonalization of `naiveDiracMatrix D γ` into blocks
$\delta_{m, n} \hat{\mathcal{D}}(k(m))$. -/
theorem conjTranspose_spinorTensorUnitary_mul_naiveDiracMatrix_mul (D : ∀ i, Digraph (V i))
    {U : ∀ μ, Matrix (V μ) (V μ) ℂ} {k : ∀ μ, V μ → ℝ} (hU_unit : ∀ μ, (U μ)ᴴ * U μ = 1)
    (hU_diag : ∀ μ, (U μ)ᴴ * antiSymmAdjMatrix (D μ) ℂ * U μ =
      Matrix.diagonal (fun m_μ ↦ (2 * Complex.I) * (k μ m_μ : ℂ)))
    {S : Type*} [Fintype S] [DecidableEq S] (γ : ι → Matrix S S ℂ) (m n : ∀ μ, V μ) (s t : S) :
    ((spinorTensorUnitary U S)ᴴ * naiveDiracMatrix D γ * spinorTensorUnitary U S) (m, s) (n, t) =
      if m = n then fourierDiracSymbol γ (fun μ ↦ k μ (m μ)) s t else 0 := by
  rw [conjTranspose_spinorTensorUnitary_mul_naiveDiracMatrix_mul_eq_sum D hU_unit γ,
    Matrix.sum_apply]
  simp_rw [hU_diag, Matrix.kroneckerMap_apply, piDirectionalLift_apply, Matrix.diagonal_apply]
  by_cases hmn : m = n
  · subst hmn; simp [fourierDiracSymbol_apply, mul_sum, mul_assoc]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hmn h).elim]; refine sum_eq_zero fun μ _ ↦ ?_
    have hnot : ¬ ((∀ j, j ≠ μ → m j = n j) ∧ m μ = n μ) := fun ⟨h₁, h₂⟩ ↦
      hmn (funext fun j ↦ if hj : j = μ then hj ▸ h₂ else h₁ j hj)
    split_ifs with h₁ h₂ <;> [exact (hnot ⟨h₁, h₂⟩).elim; exact zero_mul _; exact zero_mul _]

/-- Exact kernel dimension formula for `naiveDiracMatrix D γ` under factorwise unitary
diagonalization of the anti-symmetrized adjacency matrices. -/
theorem finrank_ker_naiveDiracMatrix_of_unitary_diag (D : ∀ i, Digraph (V i))
    {U : ∀ μ, Matrix (V μ) (V μ) ℂ} {k : ∀ μ, V μ → ℝ}
    [∀ μ, DecidablePred (fun m_μ : V μ ↦ k μ m_μ = 0)] {S : Type*} [Fintype S] [DecidableEq S]
    {γ : ι → Matrix S S ℂ} (hγ : IsCliffordGammaFamily γ) (hU_unit : ∀ μ, (U μ)ᴴ * U μ = 1)
    (hU_diag : ∀ μ, (U μ)ᴴ * antiSymmAdjMatrix (D μ) ℂ * U μ =
      Matrix.diagonal (fun m_μ ↦ (2 * Complex.I) * (k μ m_μ : ℂ))) :
    Module.finrank ℂ (Matrix.toLin' (naiveDiracMatrix D γ)).ker =
      gammaRank γ * ∏ μ : ι, (univ.filter (fun m_μ : V μ ↦ k μ m_μ = 0)).card := by
  let U_spin := spinorTensorUnitary U S
  let B := U_spinᴴ * naiveDiracMatrix D γ * U_spin
  have hdet₁ : IsUnit (U_spinᴴ).det := IsUnit.of_mul_eq_one U_spin.det <| by
    rw [← Matrix.det_mul, conjTranspose_spinorTensorUnitary_mul_self hU_unit S, Matrix.det_one]
  have hdet₂ : IsUnit U_spin.det := IsUnit.of_mul_eq_one (U_spinᴴ).det <| by
    rw [← Matrix.det_mul, spinorTensorUnitary_mul_conjTranspose_self hU_unit S, Matrix.det_one]
  have hker_eq : Module.finrank ℂ (Matrix.toLin' (naiveDiracMatrix D γ)).ker =
      Module.finrank ℂ (Matrix.toLin' B).ker := by
    rw [finrank_ker_toLin'_eq_card_sub_rank, finrank_ker_toLin'_eq_card_sub_rank]; dsimp [B]
    rw [Matrix.rank_mul_eq_left_of_isUnit_det U_spin _ hdet₂,
      Matrix.rank_mul_eq_right_of_isUnit_det U_spinᴴ _ hdet₁]
  have hB_mulVec : ∀ (φ : (∀ μ, V μ) × S → ℂ) (m : ∀ μ, V μ) (s : S),
      (B *ᵥ φ) (m, s) = (fourierDiracSymbol γ (fun μ ↦ k μ (m μ)) *ᵥ fun t ↦ φ (m, t)) s := by
    intro φ m s; simp only [B, U_spin, Matrix.mulVec, dotProduct]
    rw [Fintype.sum_prod_type, sum_eq_single m]
    · exact sum_congr rfl fun t _ ↦ by
        simp [conjTranspose_spinorTensorUnitary_mul_naiveDiracMatrix_mul D hU_unit hU_diag γ m m]
    · exact fun n _ hnm ↦ sum_eq_zero fun t _ ↦ by
        rw [conjTranspose_spinorTensorUnitary_mul_naiveDiracMatrix_mul D hU_unit hU_diag γ m n s t,
          ite_eq_right_iff.mpr fun h ↦ (hnm h.symm).elim, zero_mul]
    · exact fun hm ↦ (hm (mem_univ m)).elim
  let Z : Finset (∀ μ, V μ) := Fintype.piFinset fun μ ↦ univ.filter (fun m_μ : V μ ↦ k μ m_μ = 0)
  have hB_iff : ∀ φ : (∀ μ, V μ) × S → ℂ,
      B *ᵥ φ = 0 ↔ ∀ m : ∀ μ, V μ, m ∉ Z → ∀ s : S, φ (m, s) = 0 := fun φ ↦ by
    refine ⟨fun h0 m hm s ↦ ?_, fun hφ ↦ funext fun ⟨m, s⟩ ↦ ?_⟩
    · have hslice0 : fourierDiracSymbol γ (fun μ ↦ k μ (m μ)) *ᵥ (fun t ↦ φ (m, t)) = 0 :=
        funext fun t ↦ by rw [Pi.zero_apply, ← hB_mulVec φ m t, h0, Pi.zero_apply]
      rcases (hγ.fourierDiracSymbol_mulVec_eq_zero_iff _ _).mp hslice0 with hk0 | hv0
      · exact (hm (by simpa [Z, Fintype.mem_piFinset] using hk0)).elim
      · exact congrFun hv0 s
    · rw [Pi.zero_apply, hB_mulVec]; by_cases hm : m ∈ Z
      · exact congrFun ((hγ.fourierDiracSymbol_mulVec_eq_zero_iff _ _).mpr
          (Or.inl (by simpa [Z, Fintype.mem_piFinset] using hm))) s
      · rw [show (fun t ↦ φ (m, t)) = 0 from funext (hφ m hm), Matrix.mulVec_zero, Pi.zero_apply]
  let eZ : (Matrix.toLin' B).ker ≃ₗ[ℂ] (Z × S → ℂ) :=
    { toFun := fun φ p ↦ φ.1 (p.1.1, p.2), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      invFun := fun c ↦ ⟨fun p ↦ if hp : p.1 ∈ Z then c (⟨p.1, hp⟩, p.2) else 0, by
        rw [LinearMap.mem_ker, Matrix.toLin'_apply, hB_iff]; intro m hm s; simp [hm]⟩
      left_inv := fun φ ↦ Subtype.ext <| funext fun ⟨m, s⟩ ↦ by
        dsimp only; split_ifs with hm <;> [rfl; exact ((hB_iff φ.1).mp φ.2 m hm s).symm]
      right_inv := fun c ↦ funext fun ⟨⟨m, hm⟩, s⟩ ↦ by simp [hm] }
  rw [hker_eq, eZ.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
    Fintype.card_coe, mul_comm, gammaRank_eq_card]
  exact congrArg (Fintype.card S * ·) (Fintype.card_piFinset _)

/-- Exact rank defect formula `|V| * gammaRank γ - (naiveDiracMatrix D γ).rank` under factorwise
unitary diagonalization of the anti-symmetrized adjacency matrices. -/
theorem card_mul_gammaRank_sub_rank_naiveDiracMatrix_of_unitary_diag (D : ∀ i, Digraph (V i))
    {U : ∀ μ, Matrix (V μ) (V μ) ℂ} {k : ∀ μ, V μ → ℝ}
    [∀ μ, DecidablePred (fun m_μ : V μ ↦ k μ m_μ = 0)] {S : Type*} [Fintype S] [DecidableEq S]
    {γ : ι → Matrix S S ℂ} (hγ : IsCliffordGammaFamily γ) (hU_unit : ∀ μ, (U μ)ᴴ * U μ = 1)
    (hU_diag : ∀ μ, (U μ)ᴴ * antiSymmAdjMatrix (D μ) ℂ * U μ =
      Matrix.diagonal (fun m_μ ↦ (2 * Complex.I) * (k μ m_μ : ℂ))) :
    Fintype.card (∀ μ, V μ) * gammaRank γ - (naiveDiracMatrix D γ).rank =
      gammaRank γ * ∏ μ : ι, (univ.filter (fun m_μ : V μ ↦ k μ m_μ = 0)).card := by
  rw [card_mul_gammaRank_sub_rank_naiveDiracMatrix,
    finrank_ker_naiveDiracMatrix_of_unitary_diag D hγ hU_unit hU_diag]

end PiTensorMatrix
end Papers.arxiv_2311_11320
end
