module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Najiya V K, Chithra A, Naveen Palanivel, "A
   study on $A_\alpha$-spectrum and $A_\alpha$-energy of unitary addition Cayley graphs",
   arXiv:2304.02905, https://arxiv.org/abs/2304.02905. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Energetic
public import PaperLib.Combinatorics.SpectralGraph.ConvexAdjRadius
public import PaperLib.Combinatorics.SpectralGraph.ConvexLaplacian
public import PaperLib.Combinatorics.WeightedSpectrum.MatrixEnergy
public import PaperLib.NumberTheory.PseudoCographsPolar.UnitaryCayley
import PaperLib.Combinatorics.SpectralGraph.ConvexLaplacianSpec
import PaperLib.Combinatorics.WeightedSpectrum.Equitable

/-!
# Core Definitions for Unitary Addition Cayley Graphs and $A_\alpha$-Energy

Defines the unitary addition Cayley graph `unitaryAdditionCayleyGraph n` on `ZMod n`, the
$A_\alpha$-energy `alphaEnergy G α`, and the classes `IsAlphaBorderenergetic` and
`IsAlphaHyperenergetic`, together with basic evaluation, regularity, complete-graph, and
isomorphism invariance APIs, plus concrete adjacency checks on $G_9$.

## Main declarations

- `Papers.arxiv_2304_02905.unitaryAdditionCayleyGraph`: the simple graph on `ZMod n` with
  `Adj x y ↔ x ≠ y ∧ IsUnit (x + y)`.
- `Papers.arxiv_2304_02905.alphaEnergy`: $\varepsilon_\alpha(G) =
  \sum_i |\lambda_i(A_\alpha(G)) - 2\alpha m / n|$.
- `Papers.arxiv_2304_02905.IsAlphaBorderenergetic`,
  `Papers.arxiv_2304_02905.IsAlphaBorderenergeticAt`: $A_\alpha$-borderenergetic predicates.
- `Papers.arxiv_2304_02905.IsAlphaHyperenergetic`,
  `Papers.arxiv_2304_02905.IsStrictAlphaHyperenergetic`: $A_\alpha$-hyperenergetic predicates.
- `Papers.arxiv_2304_02905.uacg_nine_adj_witnesses`: explicit verification of $G_9$ edges.

## Source correspondence

Corresponds to `UACG.tex` (`arXiv:2304.02905`):
Section 1 ($\varepsilon_\alpha(G)$), Section 2 Definition 2.2, Figure 1, and
Section 5 definitions of $A_\alpha$-borderenergetic and $A_\alpha$-hyperenergetic graphs.

## Formalization Notes

None in this module (Section 5 prose mentions "exceeding" while the displayed formula writes `\ge`;
both `IsAlphaHyperenergetic` and `IsStrictAlphaHyperenergetic` are provided).
-/

public section

open scoped BigOperators Matrix Polynomial

namespace Papers.arxiv_2304_02905

/-! ### 1. Unitary Addition Cayley Graph $G_n$ -/

/-- The unitary addition Cayley graph `G_n` on `ZMod n`: distinct residues `x` and `y` are
adjacent if and only if `x + y` is a unit in `ZMod n`. -/
@[expose] def unitaryAdditionCayleyGraph (n : ℕ) : SimpleGraph (ZMod n) where
  Adj x y := x ≠ y ∧ IsUnit (x + y)
  symm := ⟨fun _ _ ⟨hne, hu⟩ ↦ ⟨hne.symm, by rwa [add_comm]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional expansion of adjacency in `unitaryAdditionCayleyGraph`. -/
theorem unitaryAdditionCayleyGraph_def (n : ℕ) (x y : ZMod n) :
    (unitaryAdditionCayleyGraph n).Adj x y = (x ≠ y ∧ IsUnit (x + y)) := rfl

/-- Logical characterization of adjacency in `unitaryAdditionCayleyGraph`. -/
@[simp, grind =]
theorem unitaryAdditionCayleyGraph_adj {n : ℕ} {x y : ZMod n} :
    (unitaryAdditionCayleyGraph n).Adj x y ↔ x ≠ y ∧ IsUnit (x + y) := Iff.rfl

/-- Decidable adjacency instance for `unitaryAdditionCayleyGraph n`. -/
instance instDecidableRelUnitaryAdditionCayleyGraphAdj :
    ∀ (n : ℕ), DecidableRel (unitaryAdditionCayleyGraph n).Adj
  | 0, x, y =>
    let _ : Decidable (IsUnit (x + y)) :=
      decidable_of_iff (x + y = 1 ∨ x + y = -1) Int.isUnit_iff.symm
    inferInstanceAs <| Decidable (x ≠ y ∧ IsUnit (x + y))
  | k + 1, x, y =>
    let _ : Decidable (IsUnit (x + y)) :=
      decidable_of_iff ((x + y).val.Coprime (k + 1))
        (by rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val])
    inferInstanceAs <| Decidable (x ≠ y ∧ IsUnit (x + y))

/-- At `n = 1`, `unitaryAdditionCayleyGraph 1` on `ZMod 1` is edgeless (`⊥`). -/
@[simp]
theorem unitaryAdditionCayleyGraph_one : unitaryAdditionCayleyGraph 1 = ⊥ := by
  ext x y; simp [Subsingleton.elim x y]

/-- Explicit adjacency and non-adjacency sanity checks matching Figure 1 (`G_9`). -/
theorem uacg_nine_adj_witnesses :
    (unitaryAdditionCayleyGraph 9).Adj 0 1 ∧
      (unitaryAdditionCayleyGraph 9).Adj 0 2 ∧
      ¬ (unitaryAdditionCayleyGraph 9).Adj 0 3 ∧
      (unitaryAdditionCayleyGraph 9).Adj 1 4 ∧
      ¬ (unitaryAdditionCayleyGraph 9).Adj 1 1 ∧
      ¬ (unitaryAdditionCayleyGraph 9).Adj 1 2 ∧
      ¬ (unitaryAdditionCayleyGraph 9).Adj 1 8 ∧
      (unitaryAdditionCayleyGraph 9).Adj 3 4 := by
  simp only [unitaryAdditionCayleyGraph_adj]
  decide

/-! ### 2. $A_\alpha$-Energy of Finite Simple Graphs -/

section AlphaEnergy

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The $A_\alpha$-energy of a finite simple graph `G`:
$\varepsilon_\alpha(G) = \sum_{i=1}^n |\lambda_i(A_\alpha(G)) - 2\alpha m / n|$,
where $n = |V|$ and $m = |E(G)|$. -/
@[expose] noncomputable def alphaEnergy (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) : ℝ :=
  ∑ i : Fin (Fintype.card V),
    |G.sortedConvexAdjEigenvalue α i -
      2 * α * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)|

/-- Definitional expansion of `alphaEnergy`. -/
theorem alphaEnergy_def (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    alphaEnergy G α = ∑ i : Fin (Fintype.card V),
      |G.sortedConvexAdjEigenvalue α i -
        2 * α * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)| := rfl

/-- `alphaEnergy` is always nonnegative. -/
theorem alphaEnergy_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    0 ≤ alphaEnergy G α :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- `alphaEnergy` is independent of the choice of `DecidableRel G.Adj`. -/
theorem alphaEnergy_congr (G : SimpleGraph V) (d₁ d₂ : DecidableRel G.Adj) (α : ℝ) :
    @alphaEnergy V _ _ G d₁ α = @alphaEnergy V _ _ G d₂ α := by
  congr!

/-- At `α = 0`, `alphaEnergy G 0` equals the adjacency energy `G.energy`. -/
@[simp]
theorem alphaEnergy_zero_eq_energy (G : SimpleGraph V) [DecidableRel G.Adj] :
    alphaEnergy G 0 = G.energy := by
  rw [alphaEnergy_def, G.energy_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmat : G.convexAdjMatrix (0 : ℝ) = G.adjMatrix ℝ := G.convexAdjMatrix_zero
  have hroots : ((G.convexAdjMatrix (0 : ℝ)).charpoly).roots =
      ((G.adjMatrix ℝ).charpoly).roots := by rw [hmat]
  have hlist :
      List.ofFn (G.sortedConvexAdjEigenvalue 0) = List.ofFn G.adjEigenvalues := by
    rw [G.sortedConvexAdjEigenvalue_def, G.adjEigenvalues_def,
      ← (G.isHermitian_convexAdjMatrix 0).sort_roots_charpoly_eq_eigenvalues₀,
      ← G.isHermitian_adjMatrix_real.sort_roots_charpoly_eq_eigenvalues₀, hroots]
  have heig : G.sortedConvexAdjEigenvalue 0 i = G.adjEigenvalues i := by
    have hget := congrArg (fun l : List ℝ ↦ l[i.val]?) hlist
    simpa [List.getElem?_ofFn, i.isLt] using hget
  simp [heig]

/-- Expressing `alphaEnergy G α` as a sum over the multiset `G.convexAdjSpectrum α`. -/
theorem alphaEnergy_eq_sum_convexAdjSpectrum (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    alphaEnergy G α =
      ((G.convexAdjSpectrum α).map fun μ ↦
        |μ - 2 * α * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)|).sum := by
  have hspec : G.convexAdjSpectrum α =
      Multiset.map (G.sortedConvexAdjEigenvalue α) Finset.univ.val := by
    rw [G.convexAdjSpectrum_def, G.convexAdjCharpoly_def, G.sortedConvexAdjEigenvalue_def]
    simpa [RCLike.ofReal_real_eq_id] using
      (G.isHermitian_convexAdjMatrix α).roots_charpoly_eq_eigenvalues₀
  rw [alphaEnergy_def, hspec, Multiset.map_map]
  rfl

private lemma charpoly_sub_smul_one_roots {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (hM : M.IsHermitian) (c : ℝ) :
    (M - c • (1 : Matrix n n ℝ)).charpoly.roots =
      M.charpoly.roots.map (fun μ ↦ μ - c) := by
  let U := hM.eigenvectorUnitary
  have hMspec := hM.spectral_theorem
  have hdiag : M - c • (1 : Matrix n n ℝ) =
      Unitary.conjStarAlgAut ℝ _ U (Matrix.diagonal fun i ↦ hM.eigenvalues i - c) := by
    have h1 : (1 : Matrix n n ℝ) = Unitary.conjStarAlgAut ℝ _ U (1 : Matrix n n ℝ) := by simp
    conv_lhs => rw [hMspec, h1, ← map_smul, ← map_sub]
    congr 1; ext i j; by_cases hij : i = j <;> simp [hij]
  have hcp : (M - c • (1 : Matrix n n ℝ)).charpoly =
      ∏ i : n, (Polynomial.X - Polynomial.C (hM.eigenvalues i - c)) := by
    rw [hdiag, Unitary.conjStarAlgAut_apply, Matrix.charpoly_mul_comm, ← mul_assoc]
    simp [Matrix.charpoly_diagonal]
  have hroots : M.charpoly.roots = Multiset.map hM.eigenvalues Finset.univ.val := by
    simpa [RCLike.ofReal_real_eq_id] using hM.roots_charpoly_eq_eigenvalues
  rw [hcp, hroots, Multiset.map_map]
  have hprod : (∏ i : n, (Polynomial.X - Polynomial.C (hM.eigenvalues i - c))) =
      ((Finset.univ.val.map fun i : n ↦ hM.eigenvalues i - c).map fun r ↦
        Polynomial.X - Polynomial.C r).prod := by
    rw [Multiset.map_map]; rfl
  rw [hprod, Polynomial.roots_multiset_prod_X_sub_C]
  rfl

/-- Expressing `alphaEnergy G α` as the `Matrix.charpolyEnergy` of the shifted $A_\alpha$-matrix
$A_\alpha(G) - \frac{2\alpha m}{n} I$. -/
theorem alphaEnergy_eq_charpolyEnergy_sub (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    alphaEnergy G α = (G.convexAdjMatrix α -
      (2 * α * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)) •
        (1 : Matrix V V ℝ)).charpolyEnergy := by
  rw [alphaEnergy_eq_sum_convexAdjSpectrum, G.convexAdjSpectrum_def, G.convexAdjCharpoly_def,
    Matrix.charpolyEnergy_def, charpoly_sub_smul_one_roots _ (G.isHermitian_convexAdjMatrix α),
    Multiset.map_map]
  rfl

/-- Graph isomorphisms preserve `alphaEnergy`. -/
theorem iso_alphaEnergy_eq {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (α : ℝ) : alphaEnergy G α = alphaEnergy H α := by
  rw [alphaEnergy_eq_sum_convexAdjSpectrum, alphaEnergy_eq_sum_convexAdjSpectrum,
    e.convexAdjSpectrum_eq α, Fintype.card_congr e.toEquiv, e.card_edgeFinset_eq]

private lemma sortedConvexAdjEigenvalue_of_isRegularOfDegree {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) (α : ℝ) :
    G.convexAdjSpectrum α =
      ((G.adjMatrix ℝ).charpoly.roots).map (fun μ ↦ α * (r : ℝ) + (1 - α) * μ) := by
  have hmat : G.convexAdjMatrix α =
      (α * (r : ℝ)) • (1 : Matrix V V ℝ) + (1 - α) • G.adjMatrix ℝ := by
    rw [G.convexAdjMatrix_def, hreg.degMatrix_eq ℝ]
    congr 1; ext u v; by_cases huv : u = v <;> simp [huv, Matrix.natCast_apply]
  have hA := G.isHermitian_adjMatrix_real
  let U := hA.eigenvectorUnitary
  have hdiag : G.convexAdjMatrix α =
      Unitary.conjStarAlgAut ℝ _ U
        (Matrix.diagonal fun i ↦ α * (r : ℝ) + (1 - α) * hA.eigenvalues i) := by
    have h1 : (1 : Matrix V V ℝ) = Unitary.conjStarAlgAut ℝ _ U (1 : Matrix V V ℝ) := by simp
    rw [hmat]; conv_lhs => rw [hA.spectral_theorem, h1, ← map_smul, ← map_smul, ← map_add]
    congr 1; ext i j; by_cases hij : i = j <;> simp [hij]
  have hcp : G.convexAdjCharpoly α =
      ∏ i : V, (Polynomial.X - Polynomial.C (α * (r : ℝ) + (1 - α) * hA.eigenvalues i)) := by
    rw [G.convexAdjCharpoly_def, hdiag, Unitary.conjStarAlgAut_apply, Matrix.charpoly_mul_comm,
      ← mul_assoc]
    simp [Matrix.charpoly_diagonal]
  have hroots : ((G.adjMatrix ℝ).charpoly).roots = Multiset.map hA.eigenvalues Finset.univ.val := by
    simpa [RCLike.ofReal_real_eq_id] using hA.roots_charpoly_eq_eigenvalues
  rw [G.convexAdjSpectrum_def, hcp, hroots, Multiset.map_map]
  have hprod : (∏ i : V, (Polynomial.X - Polynomial.C (α * (r : ℝ) + (1 - α) * hA.eigenvalues i))) =
      ((Finset.univ.val.map fun i : V ↦ α * (r : ℝ) + (1 - α) * hA.eigenvalues i).map fun s ↦
        Polynomial.X - Polynomial.C s).prod := by
    rw [Multiset.map_map]; rfl
  rw [hprod, Polynomial.roots_multiset_prod_X_sub_C]
  rfl

/-- For an `r`-regular graph `G`, the $A_\alpha$-spectrum is
$\alpha r + (1 - \alpha)\lambda_i(A(G))$ (with multiplicity). -/
theorem isRegularOfDegree_convexAdjSpectrum_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} (hreg : G.IsRegularOfDegree r) (α : ℝ) :
    G.convexAdjSpectrum α =
      ((G.adjMatrix ℝ).charpoly.roots).map (fun μ ↦ α * (r : ℝ) + (1 - α) * μ) :=
  sortedConvexAdjEigenvalue_of_isRegularOfDegree hreg α

/-- For an `r`-regular graph `G` and `α ≤ 1`,
$\varepsilon_\alpha(G) = (1 - \alpha)\varepsilon(G)$. -/
theorem isRegularOfDegree_alphaEnergy_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} (hreg : G.IsRegularOfDegree r) {α : ℝ} (hα : α ≤ 1) :
    alphaEnergy G α = (1 - α) * G.energy := by
  rw [alphaEnergy_eq_sum_convexAdjSpectrum, isRegularOfDegree_convexAdjSpectrum_eq hreg α,
    G.energy_eq_charpolyEnergy, Matrix.charpolyEnergy_def]
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · have htwo : 2 * (G.edgeFinset.card : ℝ) = (Fintype.card V : ℝ) * (r : ℝ) := by
      have hsum := G.sum_degrees_eq_twice_card_edges
      have hr : ∑ _ : V, (r : ℝ) = (Fintype.card V : ℝ) * (r : ℝ) := by simp
      have hdeg : ∑ v : V, (G.degree v : ℝ) = (Fintype.card V : ℝ) * (r : ℝ) := by
        rw [← hr]; exact Finset.sum_congr rfl fun v _ ↦ by rw [hreg.degree_eq v]
      have hsumR : ∑ v : V, (G.degree v : ℝ) = 2 * (G.edgeFinset.card : ℝ) := by
        exact_mod_cast hsum
      linarith
    have hpos : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hshift : 2 * α * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) = α * (r : ℝ) := by
      calc 2 * α * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)
          = α * (2 * (G.edgeFinset.card : ℝ)) / (Fintype.card V : ℝ) := by ring
        _ = α * ((Fintype.card V : ℝ) * (r : ℝ)) / (Fintype.card V : ℝ) := by rw [htwo]
        _ = α * (r : ℝ) := by field_simp [hpos]
    rw [hshift, Multiset.map_map, Function.comp_def]
    have habs : ((G.adjMatrix ℝ).charpoly.roots.map fun x ↦
          |α * (r : ℝ) + (1 - α) * x - α * (r : ℝ)|) =
        ((G.adjMatrix ℝ).charpoly.roots.map fun x ↦ (1 - α) * |x|) := by
      refine Multiset.map_congr rfl fun x _ ↦ ?_
      rw [show α * (r : ℝ) + (1 - α) * x - α * (r : ℝ) = (1 - α) * x by ring,
        abs_mul, abs_of_nonneg (sub_nonneg.mpr hα)]
    rw [habs, Multiset.sum_map_mul_left]

/-- For a nonempty vertex type `V` and `α ≤ 1`, the $A_\alpha$-energy of the complete graph
$K_V$ is `2 * (1 - α) * (|V| - 1)`. -/
theorem alphaEnergy_top [Nonempty V] {α : ℝ} (hα : α ≤ 1) :
    alphaEnergy (⊤ : SimpleGraph V) α = 2 * (1 - α) * ((Fintype.card V : ℝ) - 1) := by
  have hreg : (⊤ : SimpleGraph V).IsRegularOfDegree (Fintype.card V - 1) :=
    SimpleGraph.IsRegularOfDegree.top
  rw [isRegularOfDegree_alphaEnergy_eq hreg hα, SimpleGraph.energy_top_of_nonempty]
  ring

/-- On `ZMod n` with `NeZero n` and `α ≤ 1`,
`alphaEnergy (⊤ : SimpleGraph (ZMod n)) α = 2 * (1 - α) * (n - 1)`. -/
theorem alphaEnergy_top_zmod (n : ℕ) [NeZero n] {α : ℝ} (hα : α ≤ 1) :
    alphaEnergy (⊤ : SimpleGraph (ZMod n)) α = 2 * (1 - α) * ((n : ℝ) - 1) := by
  rw [alphaEnergy_top hα, ZMod.card]

/-- For an `r`-regular graph `G` with `α ≤ 1`, the $i$-th sorted $A_\alpha$-eigenvalue equals
`α * r + (1 - α) * G.adjEigenvalues i`. -/
theorem isRegularOfDegree_sortedConvexAdjEigenvalue_eq {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) {α : ℝ} (hα : α ≤ 1)
    (i : Fin (Fintype.card V)) :
    G.sortedConvexAdjEigenvalue α i = α * (r : ℝ) + (1 - α) * G.adjEigenvalues i := by
  let f : Fin (Fintype.card V) → ℝ := fun j ↦ α * (r : ℝ) + (1 - α) * G.adjEigenvalues j
  have hf : Antitone f := fun a b hab ↦ by
    have := G.adjEigenvalues_antitone hab
    dsimp only [f]
    nlinarith [sub_nonneg.mpr hα]
  have hspec : G.convexAdjSpectrum α = Multiset.map f Finset.univ.val := by
    rw [isRegularOfDegree_convexAdjSpectrum_eq hreg α, G.roots_charpoly_adjMatrix_real,
      Multiset.map_map]
    rfl
  have hsort := (G.isHermitian_convexAdjMatrix α).sort_roots_charpoly_eq_eigenvalues₀
  rw [← G.convexAdjCharpoly_def, ← G.convexAdjSpectrum_def, hspec, Fin.univ_val_map,
    Multiset.map_coe, List.map_ofFn, show (RCLike.re : ℝ → ℝ) ∘ f = f from rfl,
    Multiset.coe_sort, List.mergeSort_of_pairwise (by
      simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]; exact hf.sortedGE_ofFn)] at hsort
  have heq : G.sortedConvexAdjEigenvalue α = f := by
    rw [G.sortedConvexAdjEigenvalue_def]; exact List.ofFn_injective hsort.symm
  exact congrFun heq i

end AlphaEnergy

/-! ### 3. $A_\alpha$-Borderenergetic and $A_\alpha$-Hyperenergetic Graphs -/

section AlphaEnergeticClasses

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A finite simple graph `G` on `n ≥ 1` vertices is $A_\alpha$-borderenergetic at parameter `α`
if `α ∈ [0, 1)` and `alphaEnergy G α = alphaEnergy (⊤ : SimpleGraph V) α`. -/
@[expose] def IsAlphaBorderenergeticAt (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) : Prop :=
  1 ≤ Fintype.card V ∧ α ∈ Set.Ico (0 : ℝ) 1 ∧
    alphaEnergy G α = alphaEnergy (⊤ : SimpleGraph V) α

/-- Definitional expansion of `IsAlphaBorderenergeticAt`. -/
theorem isAlphaBorderenergeticAt_def (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    IsAlphaBorderenergeticAt G α = (1 ≤ Fintype.card V ∧ α ∈ Set.Ico (0 : ℝ) 1 ∧
      alphaEnergy G α = alphaEnergy (⊤ : SimpleGraph V) α) := rfl

/-- Logical equivalence for `IsAlphaBorderenergeticAt`. -/
@[simp, grind =]
theorem isAlphaBorderenergeticAt_iff (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    IsAlphaBorderenergeticAt G α ↔ 1 ≤ Fintype.card V ∧ α ∈ Set.Ico (0 : ℝ) 1 ∧
      alphaEnergy G α = alphaEnergy (⊤ : SimpleGraph V) α := Iff.rfl

/-- A finite simple graph `G` on `n ≥ 1` vertices is $A_\alpha$-borderenergetic if there exists
`α ∈ [0, 1)` such that `alphaEnergy G α = alphaEnergy (⊤ : SimpleGraph V) α`. -/
@[expose] def IsAlphaBorderenergetic (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  1 ≤ Fintype.card V ∧ ∃ α ∈ Set.Ico (0 : ℝ) 1,
    alphaEnergy G α = alphaEnergy (⊤ : SimpleGraph V) α

/-- Definitional expansion of `IsAlphaBorderenergetic`. -/
theorem isAlphaBorderenergetic_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsAlphaBorderenergetic G = (1 ≤ Fintype.card V ∧ ∃ α ∈ Set.Ico (0 : ℝ) 1,
      alphaEnergy G α = alphaEnergy (⊤ : SimpleGraph V) α) := rfl

/-- Logical equivalence for `IsAlphaBorderenergetic`. -/
@[simp, grind =]
theorem isAlphaBorderenergetic_iff (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsAlphaBorderenergetic G ↔ 1 ≤ Fintype.card V ∧ ∃ α ∈ Set.Ico (0 : ℝ) 1,
      alphaEnergy G α = alphaEnergy (⊤ : SimpleGraph V) α := Iff.rfl

/-- `IsAlphaBorderenergetic G` holds iff `IsAlphaBorderenergeticAt G α` holds for some `α`. -/
theorem isAlphaBorderenergetic_iff_exists_at (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsAlphaBorderenergetic G ↔ ∃ α, IsAlphaBorderenergeticAt G α := by
  simp only [isAlphaBorderenergetic_iff, isAlphaBorderenergeticAt_iff]
  exact ⟨fun ⟨h1, α, hα, heq⟩ ↦ ⟨α, h1, hα, heq⟩, fun ⟨α, h1, hα, heq⟩ ↦ ⟨h1, α, hα, heq⟩⟩

/-- A finite simple graph `G` on `n ≥ 1` vertices is $A_\alpha$-hyperenergetic at parameter `α`
if `α ∈ [0, 1)` and `alphaEnergy (⊤ : SimpleGraph V) α ≤ alphaEnergy G α` (matching the
displayed formula of Section 5). -/
@[expose] def IsAlphaHyperenergeticAt (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) : Prop :=
  1 ≤ Fintype.card V ∧ α ∈ Set.Ico (0 : ℝ) 1 ∧
    alphaEnergy (⊤ : SimpleGraph V) α ≤ alphaEnergy G α

/-- Definitional expansion of `IsAlphaHyperenergeticAt`. -/
theorem isAlphaHyperenergeticAt_def (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    IsAlphaHyperenergeticAt G α = (1 ≤ Fintype.card V ∧ α ∈ Set.Ico (0 : ℝ) 1 ∧
      alphaEnergy (⊤ : SimpleGraph V) α ≤ alphaEnergy G α) := rfl

/-- Logical equivalence for `IsAlphaHyperenergeticAt`. -/
@[simp, grind =]
theorem isAlphaHyperenergeticAt_iff (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    IsAlphaHyperenergeticAt G α ↔ 1 ≤ Fintype.card V ∧ α ∈ Set.Ico (0 : ℝ) 1 ∧
      alphaEnergy (⊤ : SimpleGraph V) α ≤ alphaEnergy G α := Iff.rfl

/-- A finite simple graph `G` on `n ≥ 1` vertices is $A_\alpha$-hyperenergetic if there exists
`α ∈ [0, 1)` such that `alphaEnergy (⊤ : SimpleGraph V) α ≤ alphaEnergy G α` (matching the
displayed inequality in Section 5). -/
@[expose] def IsAlphaHyperenergetic (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  1 ≤ Fintype.card V ∧ ∃ α ∈ Set.Ico (0 : ℝ) 1,
    alphaEnergy (⊤ : SimpleGraph V) α ≤ alphaEnergy G α

/-- Definitional expansion of `IsAlphaHyperenergetic`. -/
theorem isAlphaHyperenergetic_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsAlphaHyperenergetic G = (1 ≤ Fintype.card V ∧ ∃ α ∈ Set.Ico (0 : ℝ) 1,
      alphaEnergy (⊤ : SimpleGraph V) α ≤ alphaEnergy G α) := rfl

/-- Logical equivalence for `IsAlphaHyperenergetic`. -/
@[simp, grind =]
theorem isAlphaHyperenergetic_iff (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsAlphaHyperenergetic G ↔ 1 ≤ Fintype.card V ∧ ∃ α ∈ Set.Ico (0 : ℝ) 1,
      alphaEnergy (⊤ : SimpleGraph V) α ≤ alphaEnergy G α := Iff.rfl

/-- Strict $A_\alpha$-hyperenergeticity (`alphaEnergy (⊤ : SimpleGraph V) α < alphaEnergy G α`
for some `α ∈ [0, 1)`, matching the prose "exceeding" in Section 5). -/
@[expose] def IsStrictAlphaHyperenergetic (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  1 ≤ Fintype.card V ∧ ∃ α ∈ Set.Ico (0 : ℝ) 1,
    alphaEnergy (⊤ : SimpleGraph V) α < alphaEnergy G α

/-- Definitional expansion of `IsStrictAlphaHyperenergetic`. -/
theorem isStrictAlphaHyperenergetic_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsStrictAlphaHyperenergetic G = (1 ≤ Fintype.card V ∧ ∃ α ∈ Set.Ico (0 : ℝ) 1,
      alphaEnergy (⊤ : SimpleGraph V) α < alphaEnergy G α) := rfl

/-- Logical equivalence for `IsStrictAlphaHyperenergetic`. -/
@[simp, grind =]
theorem isStrictAlphaHyperenergetic_iff (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsStrictAlphaHyperenergetic G ↔ 1 ≤ Fintype.card V ∧ ∃ α ∈ Set.Ico (0 : ℝ) 1,
      alphaEnergy (⊤ : SimpleGraph V) α < alphaEnergy G α := Iff.rfl

/-- Strict $A_\alpha$-hyperenergeticity implies `IsAlphaHyperenergetic`. -/
theorem isStrictAlphaHyperenergetic_isAlphaHyperenergetic {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : IsStrictAlphaHyperenergetic G) : IsAlphaHyperenergetic G :=
  let ⟨h1, α, hα, hlt⟩ := h
  ⟨h1, α, hα, hlt.le⟩

/-- `IsAlphaBorderenergeticAt G α` implies `IsAlphaBorderenergetic G`. -/
theorem isAlphaBorderenergeticAt_isAlphaBorderenergetic {G : SimpleGraph V}
    [DecidableRel G.Adj] {α : ℝ} (h : IsAlphaBorderenergeticAt G α) :
    IsAlphaBorderenergetic G :=
  ⟨h.1, α, h.2.1, h.2.2⟩

/-- `IsAlphaHyperenergeticAt G α` implies `IsAlphaHyperenergetic G`. -/
theorem isAlphaHyperenergeticAt_isAlphaHyperenergetic {G : SimpleGraph V}
    [DecidableRel G.Adj] {α : ℝ} (h : IsAlphaHyperenergeticAt G α) :
    IsAlphaHyperenergetic G :=
  ⟨h.1, α, h.2.1, h.2.2⟩

/-- Graph isomorphisms preserve and reflect `IsAlphaBorderenergeticAt`. -/
theorem iso_isAlphaBorderenergeticAt_iff {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (α : ℝ) :
    IsAlphaBorderenergeticAt G α ↔ IsAlphaBorderenergeticAt H α := by
  have htop : Nonempty ((⊤ : SimpleGraph V) ≃g (⊤ : SimpleGraph W)) :=
    ⟨⟨e.toEquiv, by simp⟩⟩
  obtain ⟨et⟩ := htop
  simp only [isAlphaBorderenergeticAt_iff, Fintype.card_congr e.toEquiv,
    iso_alphaEnergy_eq e α, iso_alphaEnergy_eq et α]

/-- Graph isomorphisms preserve and reflect `IsAlphaBorderenergetic`. -/
theorem iso_isAlphaBorderenergetic_iff {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) :
    IsAlphaBorderenergetic G ↔ IsAlphaBorderenergetic H := by
  simp only [isAlphaBorderenergetic_iff_exists_at, iso_isAlphaBorderenergeticAt_iff e]

/-- Graph isomorphisms preserve and reflect `IsAlphaHyperenergeticAt`. -/
theorem iso_isAlphaHyperenergeticAt_iff {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (α : ℝ) :
    IsAlphaHyperenergeticAt G α ↔ IsAlphaHyperenergeticAt H α := by
  have htop : Nonempty ((⊤ : SimpleGraph V) ≃g (⊤ : SimpleGraph W)) :=
    ⟨⟨e.toEquiv, by simp⟩⟩
  obtain ⟨et⟩ := htop
  simp only [isAlphaHyperenergeticAt_iff, Fintype.card_congr e.toEquiv,
    iso_alphaEnergy_eq e α, iso_alphaEnergy_eq et α]

/-- Graph isomorphisms preserve and reflect `IsAlphaHyperenergetic`. -/
theorem iso_isAlphaHyperenergetic_iff {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) :
    IsAlphaHyperenergetic G ↔ IsAlphaHyperenergetic H := by
  have htop : Nonempty ((⊤ : SimpleGraph V) ≃g (⊤ : SimpleGraph W)) :=
    ⟨⟨e.toEquiv, by simp⟩⟩
  obtain ⟨et⟩ := htop
  simp only [isAlphaHyperenergetic_iff, Fintype.card_congr e.toEquiv]
  refine and_congr_right fun _ ↦ exists_congr fun α ↦ and_congr_right fun _ ↦ ?_
  rw [iso_alphaEnergy_eq e α, iso_alphaEnergy_eq et α]

end AlphaEnergeticClasses

end Papers.arxiv_2304_02905
