module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Catherine Babecki, Stefan Steinerberger,
   Rekha R. Thomas, "Spectrahedral Geometry of Graph Sparsifiers", arXiv:2306.06204v1,
   https://arxiv.org/abs/2306.06204v1, DOI: https://doi.org/10.1137/23m1610069. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2306_06204.StructureTheorem

/-!
# Spanning-Tree Sparsifiers of Complete and Wheel Graphs and the General Principle

This module formalizes spanning-tree spectral sparsifiers of complete graphs and wheel graphs,
together with the general spanning-tree sparsification principle in `Papers.«arxiv-2306.06204»`
under standard Lean axioms:

1. **Complete graph spanning-tree sparsifiers**: For any finite vertex set `V` of cardinality `n`
   and center `r : V`, `(⊤, unitEdgeWeight ⊤)` admits a Laplacian eigenbasis ending at
   `completeHubVec r n` characterizing `isospectralLaplacianSet ⊤ (unitEdgeWeight ⊤) lam phi
   (n - 1)` (`3 ≤ n`), under which `(starGraph r, n * unitEdgeWeight (starGraph r))` is
   `$k$-isospectral` for every `k < n` (`2 ≤ n`) and a spanning-tree `$k$-sparsifier` (`3 ≤ n`).
2. **Wheel graph spanning-tree $3$-sparsifiers**: Block decomposition of
   `(wheelGraph n).lapMatrix ℝ` into `(starGraph none).lapMatrix ℝ` plus the rim `cycleGraph n`
   Laplacian, complete Fourier-cone eigenbasis `(wheelEigenval n, wheelEigenvec n)`, spanning-tree
   $3$-sparsifier `(starGraph none, wheelStarWeight n)` (`3 ≤ n`), and eigenbasis independence
   (`4 ≤ n`).
3. **General spanning-tree principle**: Extending the first `k` eigenvectors of a spanning tree
   `T ≤ G` that are constant across all non-tree edges of `G` yields `$k$-isospectrality`
   unconditionally and a `$k$-sparsifier` whenever `¬G.IsTree` (`T < G`), with a tree boundary
   counterexample on `Fin 3`.

## Source correspondence

`main.tex`:
- `\label{thm: Kn spanning tree}` (`main.tex:793–795`, `1541–1571`):
  `isospectralLaplacianSet_top_pred`, `exists_isLaplacianEigenbasis_top_starGraph_isKIsospectral`,
  `exists_isLaplacianEigenbasis_top_starGraph_isKSparsifier`.
- `\label{thm:wheel}` and `\label{tab:Wheel spectra}` (`main.tex:816–842`, `1576–1668`):
  `wheelStarWeight`, `wheelGraph_lapMatrix_eq_starGraph_add_rim`,
  `isLaplacianEigenbasis_wheelGraph`, `exists_isLaplacianEigenbasis_wheelGraph_isKSparsifier`,
  `isKSparsifier_wheelGraph_of_four_le`.
- `\label{thm:examples}` (`main.tex:850–854`, `1670–1678`):
  `exists_isLaplacianEigenbasis_and_isKIsospectralSubgraph_of_isTree`,
  `exists_isLaplacianEigenbasis_and_isKSparsifier_of_isTree`.
-/

@[expose] public section

namespace Papers.arxiv_2306_06204

open Matrix SimpleGraph
open scoped BigOperators Matrix

/-! ### Complete Graph Spanning-Tree Sparsifiers -/

section CompleteGraph

/-- `starGraph r` on a finite vertex type `V` is a strict subgraph of `⊤` iff
`3 ≤ Fintype.card V`. -/
theorem starGraph_lt_top_iff {V : Type*} [Fintype V] (r : V) :
    starGraph r < (⊤ : SimpleGraph V) ↔ 3 ≤ Fintype.card V := by
  classical
  rw [lt_top_iff_ne_top]
  refine ⟨fun hne ↦ ?_, fun h3 htop ↦ ?_⟩
  · by_contra! hlt
    apply hne; ext u v; simp only [starGraph_adj, top_adj]
    refine ⟨fun h ↦ h.1, fun huv ↦ ⟨huv, ?_⟩⟩
    by_contra! hnr
    have hcard : ({r, u, v} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair huv]; simp [hnr.1.symm, hnr.2.symm]
    have := Finset.card_le_univ ({r, u, v} : Finset V); omega
  · have hcard : 1 < (Finset.univ.erase r).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]; omega
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hcard
    have hadj : (starGraph r).Adj u v := by rw [htop]; exact huv
    exact (starGraph_adj.mp hadj).2.elim (Finset.ne_of_mem_erase hu) (Finset.ne_of_mem_erase hv)

/-- Normalized hub-contrast vector taking value `(n - 1) / √(n (n - 1))` at `r` and
`-1 / √(n (n - 1))` off `r`. -/
noncomputable def completeHubVec {V : Type*} [DecidableEq V] (r : V) (n : ℕ) : V → ℝ :=
  fun v ↦ (if v = r then (n : ℝ) - 1 else -1) / Real.sqrt ((n : ℝ) * ((n : ℝ) - 1))

/-- Definitional expansion of `completeHubVec`. -/
theorem completeHubVec_def {V : Type*} [DecidableEq V] (r : V) (n : ℕ) :
    completeHubVec r n =
      fun v ↦ (if v = r then (n : ℝ) - 1 else -1) / Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) := rfl

@[simp, grind =] theorem completeHubVec_apply {V : Type*} [DecidableEq V]
    (r : V) (n : ℕ) (v : V) :
    completeHubVec r n v =
      (if v = r then (n : ℝ) - 1 else -1) / Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) := rfl

private lemma completeHubVec_norm_and_sum {V : Type*} [Fintype V] [DecidableEq V]
    {n : ℕ} (hn : Fintype.card V = n) (hn2 : 2 ≤ n) (r : V) :
    completeHubVec r n ⬝ᵥ completeHubVec r n = 1 ∧ ∑ v : V, completeHubVec r n v = 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn2; nlinarith
  have hsq := Real.mul_self_sqrt hn_pos.le
  have hcard_er : ((Finset.univ.erase r).card : ℝ) = (n : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, hn,
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  refine ⟨?_, ?_⟩
  · rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
    have hterm : ∀ x ∈ Finset.univ.erase r, completeHubVec r n x * completeHubVec r n x =
        1 / ((n : ℝ) * ((n : ℝ) - 1)) := fun x hx ↦ by
      simp only [completeHubVec_apply, Finset.ne_of_mem_erase hx, ↓reduceIte,
        div_mul_div_comm, hsq]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hcard_er, mul_one_div]
    simp only [completeHubVec_apply, ↓reduceIte, div_mul_div_comm, hsq]
    rw [← add_div, show ((n : ℝ) - 1) * ((n : ℝ) - 1) + ((n : ℝ) - 1) =
      (n : ℝ) * ((n : ℝ) - 1) by ring]
    exact div_self hn_pos.ne'
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
    have hterm : ∀ x ∈ Finset.univ.erase r, completeHubVec r n x =
        -1 / Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) := fun x hx ↦ by
      simp only [completeHubVec_apply, Finset.ne_of_mem_erase hx, ↓reduceIte]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hcard_er]
    simp only [completeHubVec_apply, ↓reduceIte]; ring

private lemma top_weightedLapMatrix_eq {V : Type*} [Fintype V] [DecidableEq V]
    {n : ℕ} (hn : Fintype.card V = n) :
    (⊤ : SimpleGraph V).weightedLapMatrix (unitEdgeWeight ⊤) =
      (n : ℝ) • (1 : Matrix V V ℝ) - Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
  rw [weightedLapMatrix_unitEdgeWeight, lapMatrix_top, hn]
  ext u v; by_cases huv : u = v <;> simp [huv, Matrix.natCast_apply]

/-- For `2 ≤ n` (`Fintype.card V = n`) and center `r : V`, `(⊤, unitEdgeWeight ⊤)` admits a
Laplacian eigenbasis `(lam, phi)` with nonzero eigenvalues `n` and `phi ⟨n - 1, _⟩ =
completeHubVec r n`. -/
theorem exists_isLaplacianEigenbasis_top_of_center {V : Type*} [Fintype V] [DecidableEq V]
    {n : ℕ} (hn : Fintype.card V = n) (hn2 : 2 ≤ n) (r : V) :
    ∃ (lam : Fin n → ℝ) (phi : Fin n → V → ℝ),
      IsLaplacianEigenbasis (⊤ : SimpleGraph V) (unitEdgeWeight ⊤) lam phi ∧
      (∀ i : Fin n, 1 ≤ i.1 → lam i = (n : ℝ)) ∧
      phi ⟨n - 1, by omega⟩ = completeHubVec r n := by
  have h0 : 0 < n := by omega
  let v₀ : V → ℝ := fun _ ↦ 1 / Real.sqrt (n : ℝ)
  let vn : V → ℝ := completeHubVec r n
  obtain ⟨hvn_norm, hvn_sum⟩ : vn ⬝ᵥ vn = 1 ∧ ∑ v : V, vn v = 0 :=
    completeHubVec_norm_and_sum hn hn2 r
  have hv₀_norm : v₀ ⬝ᵥ v₀ = 1 := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr h0
    simp only [v₀, dotProduct, Finset.sum_const, Finset.card_univ, hn, nsmul_eq_mul]
    rw [one_div_mul_one_div, Real.mul_self_sqrt hn_pos.le, mul_one_div_cancel hn_pos.ne']
  have hv₀_vn : v₀ ⬝ᵥ vn = 0 := by
    change ∑ x : V, (1 / Real.sqrt (n : ℝ)) * vn x = 0; rw [← Finset.mul_sum, hvn_sum, mul_zero]
  have hmul : ∀ u x : V → ℝ, vecMulVec u u *ᵥ x = (u ⬝ᵥ x) • u := fun u x ↦ by
    ext w; simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  let M : Matrix V V ℝ := 1 - vecMulVec v₀ v₀ + vecMulVec vn vn
  have hM_quad : ∀ x : V → ℝ,
      x ⬝ᵥ (M *ᵥ x) = (x - (v₀ ⬝ᵥ x) • v₀) ⬝ᵥ (x - (v₀ ⬝ᵥ x) • v₀) + (vn ⬝ᵥ x) ^ 2 := fun x ↦ by
    simp only [M, add_mulVec, sub_mulVec, one_mulVec, hmul, dotProduct_add, dotProduct_sub,
      sub_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul, hv₀_norm,
      dotProduct_comm x v₀, dotProduct_comm x vn]; ring
  have hMPSD : M.PosSemidef :=
    PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr (by
      ext u v; simp only [M, transpose_apply, Matrix.add_apply, Matrix.sub_apply,
        Matrix.one_apply, vecMulVec_apply, eq_comm]; ring)) fun x ↦ by
      rw [star_trivial, hM_quad x]
      exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _) (sq_nonneg _)
  have hMv₀ : M *ᵥ v₀ = 0 := by
    simp [M, add_mulVec, sub_mulVec, hmul, hv₀_norm, dotProduct_comm vn v₀, hv₀_vn]
  obtain ⟨μ, ψ, hM, _, hψ0⟩ := exists_isOrderedEigenbasis_of_mulVec_eq_zero hMPSD hn h0
    hv₀_norm hMv₀
  let ilast : Fin n := ⟨n - 1, by omega⟩
  have hproj_norm : ∀ i : Fin n,
      (ψ i - (v₀ ⬝ᵥ ψ i) • v₀) ⬝ᵥ (ψ i - (v₀ ⬝ᵥ ψ i) • v₀) = 1 - (v₀ ⬝ᵥ ψ i) ^ 2 ∧
      (vn ⬝ᵥ ψ i) ^ 2 ≤ 1 ∧ ψ i ⬝ᵥ (M *ᵥ ψ i) = μ i := fun i ↦ by
    have hnn : 0 ≤ (ψ i - (vn ⬝ᵥ ψ i) • vn) ⬝ᵥ (ψ i - (vn ⬝ᵥ ψ i) • vn) :=
      Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, smul_dotProduct,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      hM.dotProduct_phi_self i, hvn_norm, dotProduct_comm (ψ i) vn] at hnn
    refine ⟨?_, by nlinarith, ?_⟩
    · rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, smul_dotProduct,
        dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        hM.dotProduct_phi_self i, hv₀_norm, dotProduct_comm (ψ i) v₀]; ring
    · rw [hM.mulVec_phi i, dotProduct_smul, hM.dotProduct_phi_self i, smul_eq_mul, mul_one]
  have hμ_le : ∀ i : Fin n, μ i ≤ 2 := fun i ↦ by
    obtain ⟨h1, h2, h3⟩ := hproj_norm i; linarith [hM_quad (ψ i), sq_nonneg (v₀ ⬝ᵥ ψ i)]
  have hμ_last : μ ilast = 2 := by
    have hvn_M : vn ⬝ᵥ (M *ᵥ vn) = 2 := by
      rw [hM_quad vn, hv₀_vn, zero_smul, sub_zero, hvn_norm]; ring
    rw [hM.quadForm_eq_sum vn] at hvn_M
    have hparseval : ∑ i : Fin n, (ψ i ⬝ᵥ vn) ^ 2 = 1 := by
      simpa [sq] using (hM.dotProduct_eq_sum_dotProduct_phi vn vn).symm.trans hvn_norm
    have hge : ∑ i : Fin n, μ i * (ψ i ⬝ᵥ vn) ^ 2 ≤ μ ilast * ∑ i : Fin n, (ψ i ⬝ᵥ vn) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (hM.monotone_lam (Fin.mk_le_mk.mpr (by omega))) (sq_nonneg _)
    rw [hparseval, mul_one] at hge; exact le_antisymm (hμ_le ilast) (by linarith)
  let s : ℝ := vn ⬝ᵥ ψ ilast
  have hs_sq : s ^ 2 = 1 := by
    obtain ⟨h1, h2, h3⟩ := hproj_norm ilast
    linarith [hM_quad (ψ ilast), hμ_last, sq_nonneg (v₀ ⬝ᵥ ψ ilast),
      show s ^ 2 = (vn ⬝ᵥ ψ ilast) ^ 2 from rfl]
  have hψ_last : s • ψ ilast = vn := by
    have h0_diff : (ψ ilast - s • vn) ⬝ᵥ (ψ ilast - s • vn) = 0 := by
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, smul_dotProduct,
        dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        hM.dotProduct_phi_self ilast, hvn_norm, dotProduct_comm (ψ ilast) vn]
      change 1 - s * s - (s * s - s * (s * 1)) = 0; linarith [hs_sq]
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ mul_self_nonneg _).mp h0_diff
    ext w; have hw := sub_eq_zero.mp (mul_self_eq_zero.mp (hall w (Finset.mem_univ w)))
    simp only [Pi.smul_apply, smul_eq_mul] at hw ⊢
    rw [hw, ← mul_assoc, ← sq, hs_sq, one_mul]
  let lam : Fin n → ℝ := fun i ↦ if i.1 = 0 then 0 else (n : ℝ)
  let phi : Fin n → V → ℝ := fun i ↦ if i = ilast then vn else ψ i
  have hilast_ne0 : ilast ≠ ⟨0, h0⟩ := fun h ↦ by simp [ilast, Fin.ext_iff] at h; omega
  have hphi0 : phi ⟨0, h0⟩ = v₀ := by simp [phi, hilast_ne0.symm, hψ0]
  have horth : ∀ i j : Fin n, phi i ⬝ᵥ phi j = if i = j then 1 else 0 := fun i j ↦ by
    by_cases hi : i = ilast <;> by_cases hj : j = ilast
    · subst hi hj; simp only [phi, ↓reduceIte, hvn_norm]
    · subst hi; simp only [phi, ↓reduceIte, hj, Ne.symm hj, ← hψ_last, smul_dotProduct,
        hM.dotProduct_phi_of_ne (Ne.symm hj), smul_zero]
    · subst hj; simp only [phi, ↓reduceIte, hi, ← hψ_last, dotProduct_smul,
        hM.dotProduct_phi_of_ne hi, smul_zero]
    · simp only [phi, hi, hj, ↓reduceIte, hM.dotProduct_phi i j]
  refine ⟨lam, phi, ⟨⟨hn, horth, fun i ↦ ?_, fun i j hij ↦ ?_⟩, fun _ ↦
    ⟨by simp [lam], hphi0⟩⟩, fun i hi ↦ by simp [lam, show i.1 ≠ 0 by omega],
    by simp [phi, vn, ilast]⟩
  · by_cases hi0 : i.1 = 0
    · have hi_eq : i = ⟨0, h0⟩ := Fin.ext hi0
      have hv0_one : v₀ = (1 / Real.sqrt (n : ℝ)) • 1 := by ext; simp [v₀]
      rw [hi_eq, hphi0, hv0_one, mulVec_smul,
        (isPosEdgeWeight_unitEdgeWeight ⊤).weightedLapMatrix_mulVec_one]
      simp [lam]
    · rw [top_weightedLapMatrix_eq hn]
      have hi_ne : (⟨0, h0⟩ : Fin n) ≠ i := fun h ↦ hi0 (congrArg Fin.val h.symm)
      have horth0 := horth ⟨0, h0⟩ i
      simp only [hi_ne, ↓reduceIte, hphi0, dotProduct] at horth0
      change ∑ v : V, (1 / Real.sqrt (n : ℝ)) * phi i v = 0 at horth0
      rw [← Finset.mul_sum] at horth0
      have hsum0 : ∑ v : V, phi i v = 0 := (mul_eq_zero.mp horth0).resolve_left
        (one_div_ne_zero (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr h0)))
      simp only [lam, hi0, ↓reduceIte]
      rw [sub_mulVec, smul_mulVec, one_mulVec]
      ext w; simp [mulVec, dotProduct, hsum0]
  · simp only [lam]; split_ifs with hi hj
    · exact le_rfl
    · exact Nat.cast_nonneg n
    · exfalso; have := Fin.le_iff_val_le_val.mp hij; omega
    · exact le_rfl

/-- Segment characterization of `isospectralLaplacianSet ⊤ (unitEdgeWeight ⊤) lam phi (n - 1)` for
`3 ≤ n` when `phi ⟨n - 1, _⟩ = completeHubVec r n`. -/
theorem isospectralLaplacianSet_top_pred {V : Type*} [Fintype V] [DecidableEq V]
    {n : ℕ} (hn : Fintype.card V = n) (hn3 : 3 ≤ n) (r : V)
    {lam : Fin n → ℝ} {phi : Fin n → V → ℝ}
    (hBasis : IsLaplacianEigenbasis (⊤ : SimpleGraph V) (unitEdgeWeight ⊤) lam phi)
    (hphi_last : phi ⟨n - 1, by omega⟩ = completeHubVec r n) :
    isospectralLaplacianSet (⊤ : SimpleGraph V) (unitEdgeWeight ⊤) lam phi (n - 1) =
      {L | ∃ y : ℝ, 0 ≤ y ∧ y ≤ (n : ℝ) * ((n : ℝ) - 1) ∧
        L = (n : ℝ) • (1 : Matrix V V ℝ) - Matrix.of (fun _ _ ↦ (1 : ℝ)) +
          y • vecMulVec (phi ⟨n - 1, by omega⟩) (phi ⟨n - 1, by omega⟩)} := by
  obtain ⟨lam₀, _, hBasis₀, hlam₀, _⟩ := exists_isLaplacianEigenbasis_top_of_center hn
    (by omega) r
  have hlam_eq : lam = lam₀ := hBasis.isOrderedEigenbasis.lam_eq hBasis₀.isOrderedEigenbasis
  have hlam_n : ∀ i : Fin n, 1 ≤ i.1 → lam i = (n : ℝ) := fun i hi ↦ hlam_eq ▸ hlam₀ i hi
  have hF : isospectralFixedMatrix lam phi (n - 1) (by omega) (by omega) =
      (n : ℝ) • (1 : Matrix V V ℝ) - Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
    rw [isospectralFixedMatrix_eq_of_lam_const hBasis (by omega) (by omega)
      (fun i hi _ ↦ (hlam_n i hi).trans (hlam_n ⟨1, by omega⟩ le_rfl).symm),
      hlam_n ⟨1, by omega⟩ le_rfl, smul_sub, smul_smul,
      mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega)), one_smul]
  have hn3R : (3 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn3
  have hn_pos : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
  have hsq := Real.mul_self_sqrt hn_pos.le
  rw [isospectralLaplacianSet_eq_pencilSet hBasis (by omega) (by omega)]
  let r0 : Fin (n - (n - 1)) := ⟨0, by omega⟩
  have hsum1 : ∀ f : Fin (n - (n - 1)) → ℝ, ∑ x, f x = f r0 := fun f ↦
    Finset.sum_eq_single r0 (fun x _ hx ↦ absurd (Fin.ext (by have := x.2; simp [r0]; omega)) hx)
      (fun h ↦ absurd (Finset.mem_univ _) h)
  have hHigh : ∀ Y : Matrix (Fin (n - (n - 1))) (Fin (n - (n - 1))) ℝ,
      highEigenMatrix phi (n - 1) * Y * (highEigenMatrix phi (n - 1))ᵀ =
        Y r0 r0 • vecMulVec (phi ⟨n - 1, by omega⟩) (phi ⟨n - 1, by omega⟩) := fun Y ↦ by
    ext s t; rw [Matrix.mul_apply, hsum1, Matrix.mul_apply, hsum1]
    simp only [highEigenMatrix_apply, transpose_apply, Matrix.smul_apply, vecMulVec_apply,
      smul_eq_mul, show (⟨n - 1 + r0.1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ from
        Fin.ext (by simp [r0])]; ring
  ext L; simp only [Set.mem_ofPred_eq]; constructor
  · rintro ⟨Y, hY, rfl, hneg, _⟩
    let y := Y r0 r0
    have hy0 : 0 ≤ y := by
      have hq := hY.dotProduct_mulVec_nonneg (fun _ ↦ (1 : ℝ))
      rw [star_trivial, dotProduct, hsum1, mulVec, dotProduct, hsum1] at hq; linarith
    have hcard : 1 < (Finset.univ.erase r).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, hn]; omega
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hcard
    have hlu := hneg u v (by simp [huv])
    rw [isospectralPencilEval_def, hF, hHigh Y] at hlu ⊢
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne huv,
      Matrix.of_apply, vecMulVec_apply, hphi_last, completeHubVec_apply,
      Finset.ne_of_mem_erase hu, Finset.ne_of_mem_erase hv, ↓reduceIte, smul_eq_mul, mul_zero,
      zero_sub, div_mul_div_comm, hsq] at hlu
    have hdiv : y / ((n : ℝ) * ((n : ℝ) - 1)) ≤ 1 := by
      have heq : Y r0 r0 * (-1 * -1 / ((n : ℝ) * ((n : ℝ) - 1))) =
          y / ((n : ℝ) * ((n : ℝ) - 1)) := by dsimp only [y]; ring
      linarith
    exact ⟨y, hy0, (div_le_one hn_pos).mp hdiv, rfl⟩
  · rintro ⟨y, hy0, hyn, rfl⟩
    let Y : Matrix (Fin (n - (n - 1))) (Fin (n - (n - 1))) ℝ := Matrix.of fun _ _ ↦ y
    have hY : Y.PosSemidef :=
      PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr (by ext; simp [Y]))
        fun x ↦ by
          rw [star_trivial, dotProduct, hsum1, mulVec, dotProduct, hsum1]
          simp only [Y, Matrix.of_apply]
          exact (by ring_nf : y * (x r0 * x r0) = x r0 * (y * x r0)) ▸
            mul_nonneg hy0 (mul_self_nonneg _)
    refine ⟨Y, hY, by rw [isospectralPencilEval_def, hF, hHigh Y]; rfl, fun s t hadj ↦ ?_,
      fun _ _ hne hna ↦ False.elim (hna (by simp [hne]))⟩
    have hst : s ≠ t := hadj.ne
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hst,
      Matrix.of_apply, vecMulVec_apply, hphi_last, completeHubVec_apply, smul_eq_mul, mul_zero,
      zero_sub]
    by_cases hsr : s = r
    · subst hsr; simp only [↓reduceIte, Ne.symm hst, div_mul_div_comm, hsq]
      have hnp : y * (((n : ℝ) - 1) * -1 / ((n : ℝ) * ((n : ℝ) - 1))) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hy0
          (div_nonpos_of_nonpos_of_nonneg (by linarith) hn_pos.le)
      linarith
    · by_cases htr : t = r
      · subst htr; simp only [hst, ↓reduceIte, div_mul_div_comm, hsq]
        have hnp : y * (-1 * ((n : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1))) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hy0
            (div_nonpos_of_nonpos_of_nonneg (by linarith) hn_pos.le)
        linarith
      · simp only [hsr, htr, ↓reduceIte, div_mul_div_comm, hsq]
        have hle1 : y * (-1 * -1 / ((n : ℝ) * ((n : ℝ) - 1))) ≤ 1 := by
          rw [show (-1 : ℝ) * -1 = 1 by ring, mul_one_div]; exact (div_le_one hn_pos).mpr hyn
        linarith

/-- Matrix identity expressing `(starGraph r).weightedLapMatrix (n * unitEdgeWeight _)` as the
endpoint `y = n * (n - 1)` of the `(n - 1)`-isospectral pencil of `⊤`. -/
theorem weightedLapMatrix_starGraph_eq_top_add_outer {V : Type*} [Fintype V] [DecidableEq V]
    {n : ℕ} (hn : Fintype.card V = n) (hn2 : 2 ≤ n) (r : V) :
    (starGraph r).weightedLapMatrix (fun u v ↦ (n : ℝ) * unitEdgeWeight (starGraph r) u v) =
      (n : ℝ) • (1 : Matrix V V ℝ) - Matrix.of (fun _ _ ↦ (1 : ℝ)) +
        ((n : ℝ) * ((n : ℝ) - 1)) • vecMulVec (completeHubVec r n) (completeHubVec r n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn2; nlinarith
  have hsq := Real.mul_self_sqrt hn_pos.le
  rw [weightedLapMatrix_smul, weightedLapMatrix_unitEdgeWeight]
  ext u v
  by_cases huv : u = v
  · subst huv
    rw [Matrix.smul_apply, lapMatrix, Matrix.sub_apply, degMatrix, diagonal_apply_eq,
      adjMatrix_apply, show (if (starGraph r).Adj u u then (1 : ℝ) else 0) = 0 by simp, sub_zero]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      Matrix.of_apply, vecMulVec_apply, completeHubVec_apply, smul_eq_mul, mul_one]
    by_cases hur : u = r
    · subst hur; simp only [degree_starGraph_center, hn, Nat.cast_sub (by omega : 1 ≤ n),
        Nat.cast_one, ↓reduceIte, div_mul_div_comm, hsq, mul_div_cancel₀ _ hn_pos.ne']; ring
    · simp only [degree_starGraph_of_ne_center hur, Nat.cast_one, hur, ↓reduceIte,
        div_mul_div_comm, hsq, mul_div_cancel₀ _ hn_pos.ne']; ring
  · rw [Matrix.smul_apply, lapMatrix, Matrix.sub_apply, degMatrix, diagonal_apply_ne _ huv,
      zero_sub, adjMatrix_apply]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne huv,
      Matrix.of_apply, vecMulVec_apply, completeHubVec_apply, smul_eq_mul, mul_zero, zero_sub]
    by_cases hur : u = r
    · subst hur; simp only [(by simp [huv] : (starGraph u).Adj u v), ↓reduceIte, Ne.symm huv,
        div_mul_div_comm, hsq, mul_div_cancel₀ _ hn_pos.ne']; ring
    · by_cases hvr : v = r
      · subst hvr; simp only [(by simp [huv] : (starGraph v).Adj u v), huv, ↓reduceIte,
          div_mul_div_comm, hsq, mul_div_cancel₀ _ hn_pos.ne']; ring
      · simp only [(by simp [hur, hvr] : ¬(starGraph r).Adj u v), hur, hvr, ↓reduceIte,
          div_mul_div_comm, hsq, mul_div_cancel₀ _ hn_pos.ne']; ring

/-- For `2 ≤ n` (`Fintype.card V = n`) and center `r : V`, `starGraph r` is a spanning tree and
there exists a Laplacian eigenbasis `(lam, phi)` of `(⊤, unitEdgeWeight ⊤)` ending at
`completeHubVec r n` under which `(starGraph r, n * unitEdgeWeight (starGraph r))` is
`$k$-isospectral` for every `k < n` and a `$k$-sparsifier` whenever `2 ≤ k` and `k < n`. -/
theorem exists_isLaplacianEigenbasis_top_starGraph_isKIsospectral
    {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ} (hn : Fintype.card V = n) (hn2 : 2 ≤ n)
    (r : V) :
    (starGraph r).IsTree ∧ ∃ (lam : Fin n → ℝ) (phi : Fin n → V → ℝ),
      IsLaplacianEigenbasis (⊤ : SimpleGraph V) (unitEdgeWeight ⊤) lam phi ∧
      phi ⟨n - 1, by omega⟩ = completeHubVec r n ∧
      (∀ k < n, IsKIsospectralSubgraph (⊤ : SimpleGraph V) (unitEdgeWeight ⊤) lam phi k
        (starGraph r) (fun u v ↦ (n : ℝ) * unitEdgeWeight (starGraph r) u v)) ∧
      (∀ k, 2 ≤ k → k < n → IsKSparsifier (⊤ : SimpleGraph V) (unitEdgeWeight ⊤) lam phi k
        (starGraph r) (fun u v ↦ (n : ℝ) * unitEdgeWeight (starGraph r) u v)) := by
  obtain ⟨lam, phi, hBasis, hlam, hphi_last⟩ := exists_isLaplacianEigenbasis_top_of_center hn hn2 r
  have hw_star : IsPosEdgeWeight (starGraph r)
      (fun u v ↦ (n : ℝ) * unitEdgeWeight (starGraph r) u v) :=
    (isPosEdgeWeight_unitEdgeWeight (starGraph r)).smul (Nat.cast_pos.mpr (by omega))
  let ilast : Fin n := ⟨n - 1, by omega⟩
  let lam' : Fin n → ℝ := fun i ↦ if i.1 = 0 then 0 else if i = ilast then (n : ℝ) ^ 2 else n
  have hBasis' : IsOrderedEigenbasis
      ((starGraph r).weightedLapMatrix (fun u v ↦ (n : ℝ) * unitEdgeWeight (starGraph r) u v))
      lam' phi := by
    refine ⟨hn, hBasis.isOrderedEigenbasis.dotProduct_phi, fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · rw [weightedLapMatrix_starGraph_eq_top_add_outer hn hn2 r, ← top_weightedLapMatrix_eq hn,
        ← hphi_last, add_mulVec, hBasis.isOrderedEigenbasis.mulVec_phi i, smul_mulVec]
      have hvec : vecMulVec (phi ilast) (phi ilast) *ᵥ phi i =
          (phi ilast ⬝ᵥ phi i) • phi ilast := by
        ext w; simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
          Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hvec, hBasis.isOrderedEigenbasis.dotProduct_phi ilast i]
      by_cases hi0 : i.1 = 0
      · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
        have hne : ilast ≠ i := fun h ↦ by rw [hi_eq] at h; simp [ilast, Fin.ext_iff] at h; omega
        simp only [hne, ↓reduceIte, zero_smul, smul_zero, add_zero, lam', hi0]
        rw [hi_eq, hBasis.lam_zero (by omega), zero_smul]
      · by_cases hil : i = ilast
        · subst hil; simp only [lam', show ilast.1 ≠ 0 by simp [ilast]; omega, ↓reduceIte,
            hlam ilast (by simp [ilast]; omega), one_smul, ← add_smul]; congr 1; ring
        · simp [lam', hi0, hil, Ne.symm hil, hlam i (by omega)]
    · have hle_val : i.1 ≤ j.1 := Fin.le_iff_val_le_val.mp hij
      have hn_le_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (by omega); nlinarith
      dsimp only [lam']
      split_ifs <;> first
        | exact le_rfl
        | positivity
        | exact hn_le_sq
        | (exfalso; simp_all only [ilast, Fin.ext_iff]; omega)
  have hIso_pred : IsKIsospectralSubgraph (⊤ : SimpleGraph V) (unitEdgeWeight ⊤) lam phi (n - 1)
      (starGraph r) (fun u v ↦ (n : ℝ) * unitEdgeWeight (starGraph r) u v) := by
    refine ⟨le_top, hw_star, lam', phi, hBasis', fun i hi ↦ ⟨?_, rfl⟩⟩
    by_cases hi0 : i.1 = 0
    · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi_eq]; simp [lam', hBasis.lam_zero (by omega)]
    · have hil : i ≠ ilast := fun h ↦ by rw [h] at hi; simp [ilast] at hi
      simp [lam', hi0, hil, hlam i (by omega)]
  have hIso : ∀ k < n, IsKIsospectralSubgraph (⊤ : SimpleGraph V) (unitEdgeWeight ⊤) lam phi k
      (starGraph r) (fun u v ↦ (n : ℝ) * unitEdgeWeight (starGraph r) u v) :=
    fun k hk ↦ hIso_pred.anti_k (by omega)
  exact ⟨isTree_starGraph r, lam, phi, hBasis, hphi_last, hIso,
    fun k _ hkn ↦ ⟨(starGraph_lt_top_iff r).mpr (by rw [hn]; omega), hIso k hkn⟩⟩

/-- **Complete graph spanning-tree sparsifier theorem**: for `3 ≤ n` (`Fintype.card V = n`) and
center `r : V`, `(starGraph r, n * unitEdgeWeight (starGraph r))` is a spanning tree and a
`$k$-sparsifier` of `(⊤, unitEdgeWeight ⊤)` for every `k < n` under a common Laplacian
eigenbasis `(lam, phi)`. -/
theorem exists_isLaplacianEigenbasis_top_starGraph_isKSparsifier
    {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ} (hn : Fintype.card V = n) (hn3 : 3 ≤ n)
    (r : V) :
    (starGraph r).IsTree ∧ ∃ (lam : Fin n → ℝ) (phi : Fin n → V → ℝ),
      IsLaplacianEigenbasis (⊤ : SimpleGraph V) (unitEdgeWeight ⊤) lam phi ∧
      phi ⟨n - 1, by omega⟩ = completeHubVec r n ∧
      ∀ k < n, IsKSparsifier (⊤ : SimpleGraph V) (unitEdgeWeight ⊤) lam phi k
        (starGraph r) (fun u v ↦ (n : ℝ) * unitEdgeWeight (starGraph r) u v) := by
  obtain ⟨hTree, lam, phi, hBasis, hphi, hIso, _⟩ :=
    exists_isLaplacianEigenbasis_top_starGraph_isKIsospectral hn (by omega) r
  exact ⟨hTree, lam, phi, hBasis, hphi,
    fun k hk ↦ ⟨(starGraph_lt_top_iff r).mpr (hn ▸ hn3), hIso k hk⟩⟩

end CompleteGraph

/-! ### Wheel Graph Spectral Decomposition and Spanning-Tree $3$-Sparsifiers -/

section WheelGraph

/-- Uniform star weight `3 - 2 cos(2π / n)` on `starGraph (none : Option (Fin n))` realizing the
spanning-tree $3$-sparsifier of `wheelGraph n`. -/
noncomputable def wheelStarWeight (n : ℕ) : Option (Fin n) → Option (Fin n) → ℝ :=
  fun u v ↦ (3 - 2 * Real.cos (2 * Real.pi / (n : ℝ))) *
    unitEdgeWeight (starGraph (none : Option (Fin n))) u v

/-- Definitional expansion of `wheelStarWeight`. -/
theorem wheelStarWeight_def (n : ℕ) :
    wheelStarWeight n = fun u v ↦ (3 - 2 * Real.cos (2 * Real.pi / (n : ℝ))) *
      unitEdgeWeight (starGraph (none : Option (Fin n))) u v := rfl

@[simp, grind =] theorem wheelStarWeight_apply (n : ℕ) (u v : Option (Fin n)) :
    wheelStarWeight n u v = (3 - 2 * Real.cos (2 * Real.pi / (n : ℝ))) *
      unitEdgeWeight (starGraph (none : Option (Fin n))) u v := rfl

/-- `wheelStarWeight n` is a positive edge-weight function on `starGraph none`. -/
theorem isPosEdgeWeight_wheelStarWeight (n : ℕ) :
    IsPosEdgeWeight (starGraph (none : Option (Fin n))) (wheelStarWeight n) :=
  (isPosEdgeWeight_unitEdgeWeight _).smul (by linarith [Real.cos_le_one (2 * Real.pi / (n : ℝ))])

/-- `starGraph none` is a spanning subgraph of `wheelGraph n`. -/
theorem starGraph_none_le_wheelGraph (n : ℕ) :
    starGraph (none : Option (Fin n)) ≤ wheelGraph n :=
  starGraph_le_iff.mpr fun x hx ↦ by cases x with
    | none => exact absurd rfl hx
    | some i => exact wheelGraph_adj_none_some n i

/-- For `2 ≤ n`, `starGraph none` is a strict subgraph of `wheelGraph n`. -/
theorem starGraph_none_lt_wheelGraph {n : ℕ} (hn : 2 ≤ n) :
    starGraph (none : Option (Fin n)) < wheelGraph n := by
  refine lt_of_le_of_ne (starGraph_none_le_wheelGraph n) fun heq ↦ ?_
  have hadj : (wheelGraph n).Adj (some ⟨0, by omega⟩) (some ⟨1, by omega⟩) := by
    rw [wheelGraph_adj_some_some, cycleGraph_adj']; right
    rcases n with _ | _ | m <;> [omega; omega; simp]
  rw [← heq, starGraph_adj] at hadj; simp at hadj

/-- Block decomposition of `(wheelGraph n).lapMatrix ℝ` as `(starGraph none).lapMatrix ℝ` plus the
lifted rim `cycleGraph n` Laplacian. -/
theorem wheelGraph_lapMatrix_eq_starGraph_add_rim (n : ℕ) :
    (wheelGraph n).lapMatrix ℝ = (starGraph (none : Option (Fin n))).lapMatrix ℝ +
      Matrix.of (fun x y : Option (Fin n) ↦ match x, y with
        | some i, some j => (cycleGraph n).lapMatrix ℝ i j
        | _, _ => 0) := by
  ext x y
  by_cases hxy : x = y
  · subst hxy
    cases x with
    | none =>
      simp only [lapMatrix, Matrix.add_apply, Matrix.sub_apply, degMatrix, diagonal_apply_eq,
        adjMatrix_apply, SimpleGraph.irrefl, ↓reduceIte, sub_zero, Matrix.of_apply, add_zero,
        degree_eq_sum_if_adj, Fintype.sum_option, wheelGraph_adj_none_some]
      simp [starGraph_adj]
    | some i =>
      simp only [lapMatrix, Matrix.add_apply, Matrix.sub_apply, degMatrix, diagonal_apply_eq,
        adjMatrix_apply, SimpleGraph.irrefl, ↓reduceIte, Matrix.of_apply, degree_eq_sum_if_adj,
        Fintype.sum_option, wheelGraph_adj_some_none, wheelGraph_adj_some_some]
      simp [starGraph_adj]
  · cases x <;> cases y
    · exact absurd rfl hxy
    · simp [lapMatrix, degMatrix, adjMatrix_apply, starGraph_adj]
    · simp [lapMatrix, degMatrix, adjMatrix_apply, starGraph_adj]
    · rename_i i j
      have hij : i ≠ j := fun h ↦ hxy (congrArg some h)
      simp [lapMatrix, degMatrix, diagonal_apply_ne _ hxy, diagonal_apply_ne _ hij,
        adjMatrix_apply, starGraph_adj]

private lemma sum_cos_sin_two_pi_mul_div_eq_zero {n : ℕ} (hn : 1 ≤ n) {m : ℤ}
    (hndvd : ¬((n : ℤ) ∣ m)) :
    (∑ r : Fin n, Real.cos (2 * Real.pi * (m : ℝ) * (r.1 : ℝ) / (n : ℝ)) = 0) ∧
      (∑ r : Fin n, Real.sin (2 * Real.pi * (m : ℝ) * (r.1 : ℝ) / (n : ℝ)) = 0) := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let θ : ℝ := 2 * Real.pi * (m : ℝ) / (n : ℝ)
  have h2sin : 2 * Real.sin (θ / 2) ≠ 0 := by
    refine mul_ne_zero two_ne_zero (Real.sin_ne_zero_iff.mpr fun k hk ↦ hndvd ⟨k, ?_⟩)
    have h1 : θ / 2 = Real.pi * (m : ℝ) / (n : ℝ) := by simp only [θ]; ring
    rw [h1] at hk
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hmul : (k : ℝ) * (n : ℝ) = (m : ℝ) := by field_simp at hk; linarith
    have hmulZ : k * (n : ℤ) = m := by exact_mod_cast hmul
    linarith
  have hang : ∀ r : ℕ, 2 * Real.pi * (m : ℝ) * (r : ℝ) / (n : ℝ) = (r : ℝ) * θ :=
    fun r ↦ by simp only [θ]; ring
  have hnθ : (n : ℝ) * θ - θ / 2 = (m : ℝ) * (2 * Real.pi) - θ / 2 := by
    simp only [θ]; field_simp [hnR]
  have hcos_sum : (2 * Real.sin (θ / 2)) * ∑ r ∈ Finset.range n, Real.cos ((r : ℝ) * θ) = 0 := by
    rw [Finset.mul_sum]
    have hstep : ∀ r : ℕ, 2 * Real.sin (θ / 2) * Real.cos ((r : ℝ) * θ) =
        Real.sin (((r + 1 : ℕ) : ℝ) * θ - θ / 2) - Real.sin ((r : ℝ) * θ - θ / 2) := fun r ↦ by
      rw [show ((r + 1 : ℕ) : ℝ) * θ - θ / 2 = (r : ℝ) * θ + θ / 2 by push_cast; ring,
        Real.sin_add, Real.sin_sub]; ring
    simp_rw [hstep]
    rw [Finset.sum_range_sub (fun r : ℕ ↦ Real.sin ((r : ℝ) * θ - θ / 2)) n, hnθ,
      Real.sin_int_mul_two_pi_sub, Nat.cast_zero, zero_mul, zero_sub, Real.sin_neg, sub_self]
  have hsin_sum : (2 * Real.sin (θ / 2)) * ∑ r ∈ Finset.range n, Real.sin ((r : ℝ) * θ) = 0 := by
    rw [Finset.mul_sum]
    have hstep : ∀ r : ℕ, 2 * Real.sin (θ / 2) * Real.sin ((r : ℝ) * θ) =
        Real.cos ((r : ℝ) * θ - θ / 2) - Real.cos (((r + 1 : ℕ) : ℝ) * θ - θ / 2) := fun r ↦ by
      rw [show ((r + 1 : ℕ) : ℝ) * θ - θ / 2 = (r : ℝ) * θ + θ / 2 by push_cast; ring,
        Real.cos_sub, Real.cos_add]; ring
    simp_rw [hstep]
    rw [Finset.sum_range_sub' (fun r : ℕ ↦ Real.cos ((r : ℝ) * θ - θ / 2)) n, hnθ,
      Real.cos_int_mul_two_pi_sub, Nat.cast_zero, zero_mul, zero_sub, Real.cos_neg, sub_self]
  exact ⟨by rw [Fin.sum_univ_eq_sum_range
              (fun r ↦ Real.cos (2 * Real.pi * (m : ℝ) * (r : ℝ) / (n : ℝ)))]
            simp_rw [hang]; exact (mul_eq_zero.mp hcos_sum).resolve_left h2sin,
         by rw [Fin.sum_univ_eq_sum_range
              (fun r ↦ Real.sin (2 * Real.pi * (m : ℝ) * (r : ℝ) / (n : ℝ)))]
            simp_rw [hang]; exact (mul_eq_zero.mp hsin_sum).resolve_left h2sin⟩

private noncomputable abbrev rimCosVec (n j : ℕ) (r : Fin n) : ℝ :=
  Real.cos (2 * Real.pi * (j : ℝ) / (n : ℝ) * (r.1 : ℝ))

private noncomputable abbrev rimSinVec (n j : ℕ) (r : Fin n) : ℝ :=
  Real.sin (2 * Real.pi * (j : ℝ) / (n : ℝ) * (r.1 : ℝ))

private lemma rimCos_rimSin_props {n : ℕ} (hn3 : 3 ≤ n) :
    (∀ j : ℕ, 1 ≤ j → j < n → ∑ r : Fin n, rimCosVec n j r = 0 ∧
      ∑ r : Fin n, rimSinVec n j r = 0) ∧
    (∀ j : ℕ, (cycleGraph n).lapMatrix ℝ *ᵥ rimCosVec n j =
        (2 - 2 * Real.cos (2 * Real.pi * (j : ℝ) / (n : ℝ))) • rimCosVec n j ∧
      (cycleGraph n).lapMatrix ℝ *ᵥ rimSinVec n j =
        (2 - 2 * Real.cos (2 * Real.pi * (j : ℝ) / (n : ℝ))) • rimSinVec n j) ∧
    (∀ j₁ j₂ : ℕ, 1 ≤ j₁ → 2 * j₁ ≤ n → 1 ≤ j₂ → 2 * j₂ ≤ n →
      rimCosVec n j₁ ⬝ᵥ rimCosVec n j₂ =
        (if j₁ = j₂ then (if 2 * j₁ = n then (n : ℝ) else (n : ℝ) / 2) else 0) ∧
      (2 * j₁ < n → 2 * j₂ < n →
        rimSinVec n j₁ ⬝ᵥ rimSinVec n j₂ = (if j₁ = j₂ then (n : ℝ) / 2 else 0)) ∧
      (2 * j₂ < n → rimCosVec n j₁ ⬝ᵥ rimSinVec n j₂ = 0)) := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨fun j hj1 hjn ↦ ?_, fun j ↦ ?_, fun j₁ j₂ hj₁1 hj₁n hj₂1 hj₂n ↦ ?_⟩
  · have hndvd : ¬((n : ℤ) ∣ (j : ℤ)) := by
      rintro ⟨q, hq⟩; have : (0 : ℤ) < j := by omega
      have : (j : ℤ) < n := by omega
      have : 1 ≤ q := by nlinarith
      nlinarith
    obtain ⟨hc, hs⟩ := sum_cos_sin_two_pi_mul_div_eq_zero (by omega) hndvd
    have hang : ∀ r : Fin n, 2 * Real.pi * (j : ℝ) / (n : ℝ) * (r.1 : ℝ) =
        2 * Real.pi * ((j : ℤ) : ℝ) * (r.1 : ℝ) / (n : ℝ) := fun _ ↦ by push_cast; ring
    exact ⟨by simp_rw [rimCosVec, hang]; exact hc, by simp_rw [rimSinVec, hang]; exact hs⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    let α := 2 * Real.pi * (j : ℝ) / ((m + 3 : ℕ) : ℝ)
    have hpair : ∀ r : Fin (m + 3), (r - 1 : Fin (m + 3)) ≠ r + 1 := fun r ↦ by
      simp only [ne_eq, sub_eq_iff_eq_add, add_assoc r, left_eq_add]; exact ne_of_beq_false rfl
    have hplus : ∀ r : Fin (m + 3),
        Real.cos (α * ((r + 1 : Fin (m + 3)).1 : ℝ)) = Real.cos (α * (r.1 : ℝ) + α) ∧
        Real.sin (α * ((r + 1 : Fin (m + 3)).1 : ℝ)) = Real.sin (α * (r.1 : ℝ) + α) := fun r ↦ by
      by_cases hr : r.1 + 1 < m + 3
      · have hv : (r + 1 : Fin (m + 3)).1 = r.1 + 1 := by
          rw [Fin.val_add]; simp [Nat.mod_eq_of_lt hr]
        rw [hv]; push_cast; exact ⟨by ring_nf, by ring_nf⟩
      · have hrv : r.1 + 1 = m + 3 := by have := r.2; omega
        have hv : (r + 1 : Fin (m + 3)).1 = 0 := by rw [Fin.val_add]; simp [hrv]
        have hmul : α * (r.1 : ℝ) + α = 0 + (j : ℝ) * (2 * Real.pi) := by
          have h1 : (r.1 : ℝ) + 1 = ((m + 3 : ℕ) : ℝ) := by exact_mod_cast hrv
          calc α * (r.1 : ℝ) + α = α * ((m + 3 : ℕ) : ℝ) := by rw [← h1]; ring
            _ = 0 + (j : ℝ) * (2 * Real.pi) := by simp only [α]; field_simp [hnR]; ring
        rw [hv, Nat.cast_zero, mul_zero, hmul, Real.cos_add_nat_mul_two_pi,
          Real.sin_add_nat_mul_two_pi]; exact ⟨rfl, rfl⟩
    have hminus : ∀ r : Fin (m + 3),
        Real.cos (α * ((r - 1 : Fin (m + 3)).1 : ℝ)) = Real.cos (α * (r.1 : ℝ) - α) ∧
        Real.sin (α * ((r - 1 : Fin (m + 3)).1 : ℝ)) = Real.sin (α * (r.1 : ℝ) - α) := fun r ↦ by
      by_cases hr0 : r.1 = 0
      · have hr_eq : r = 0 := Fin.ext hr0; subst hr_eq
        have hmul : α * ((m + 2 : ℕ) : ℝ) = (0 - α) + (j : ℝ) * (2 * Real.pi) := by
          have h1 : ((m + 2 : ℕ) : ℝ) = ((m + 3 : ℕ) : ℝ) - 1 := by push_cast; ring
          simp only [α, h1]; field_simp [hnR]; ring
        rw [show ((0 : Fin (m + 3)) - 1).1 = m + 2 by simp, hmul,
          Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]; simp
      · have hv : (r - 1 : Fin (m + 3)).1 = r.1 - 1 :=
          Fin.sub_val_of_le (Fin.le_iff_val_le_val.mpr (by simp; omega))
        rw [hv, Nat.cast_sub (by omega : 1 ≤ r.1), Nat.cast_one]
        exact ⟨by ring_nf, by ring_nf⟩
    refine ⟨?_, ?_⟩ <;> ext r <;>
      rw [lapMatrix_mulVec_apply, cycleGraph_degree_three_le, cycleGraph_neighborFinset,
        Finset.sum_pair (hpair r)] <;>
      simp only [rimCosVec, rimSinVec, Pi.smul_apply, smul_eq_mul, Nat.cast_ofNat]
    · rw [(hminus r).1, (hplus r).1, Real.cos_sub, Real.cos_add]; ring
    · rw [(hminus r).2, (hplus r).2, Real.sin_sub, Real.sin_add]; ring
  · let α₁ := 2 * Real.pi * (j₁ : ℝ) / (n : ℝ)
    let α₂ := 2 * Real.pi * (j₂ : ℝ) / (n : ℝ)
    have hdiff0 : j₁ ≠ j₂ → (∑ r : Fin n, Real.cos ((α₁ - α₂) * (r.1 : ℝ)) = 0) ∧
        (∑ r : Fin n, Real.sin ((α₁ - α₂) * (r.1 : ℝ)) = 0) := fun hjne ↦ by
      let m : ℤ := (j₁ : ℤ) - (j₂ : ℤ)
      have hndvd : ¬((n : ℤ) ∣ m) := by
        rintro ⟨q, hq⟩; rcases lt_trichotomy q 0 with hqlt | rfl | hqgt
        · have : m ≤ -(n : ℤ) := by nlinarith
          omega
        · omega
        · have : (n : ℤ) ≤ m := by nlinarith
          omega
      obtain ⟨hc, hs⟩ := sum_cos_sin_two_pi_mul_div_eq_zero (by omega) hndvd
      have hmR : (m : ℝ) = (j₁ : ℝ) - (j₂ : ℝ) := by simp [m]
      have hang : ∀ r : Fin n, (α₁ - α₂) * (r.1 : ℝ) =
          2 * Real.pi * (m : ℝ) * (r.1 : ℝ) / (n : ℝ) := fun _ ↦ by
        rw [hmR]; simp only [α₁, α₂]; ring
      simp_rw [hang]; exact ⟨hc, hs⟩
    have hsum0 : j₁ + j₂ < n → (∑ r : Fin n, Real.cos ((α₁ + α₂) * (r.1 : ℝ)) = 0) ∧
        (∑ r : Fin n, Real.sin ((α₁ + α₂) * (r.1 : ℝ)) = 0) := fun hlt ↦ by
      let m : ℤ := (j₁ : ℤ) + (j₂ : ℤ)
      have hndvd : ¬((n : ℤ) ∣ m) := by
        rintro ⟨q, hq⟩; have : 0 < m := by omega
        have : m < (n : ℤ) := by omega
        have : 1 ≤ q := by nlinarith
        nlinarith
      obtain ⟨hc, hs⟩ := sum_cos_sin_two_pi_mul_div_eq_zero (by omega) hndvd
      have hmR : (m : ℝ) = (j₁ : ℝ) + (j₂ : ℝ) := by simp [m]
      have hang : ∀ r : Fin n, (α₁ + α₂) * (r.1 : ℝ) =
          2 * Real.pi * (m : ℝ) * (r.1 : ℝ) / (n : ℝ) := fun _ ↦ by
        rw [hmR]; simp only [α₁, α₂]; ring
      simp_rw [hang]; exact ⟨hc, hs⟩
    refine ⟨?_, fun hj₁lt hj₂lt ↦ ?_, fun hj₂lt ↦ ?_⟩
    · rw [dotProduct]; simp only [rimCosVec]
      by_cases hj : j₁ = j₂
      · subst hj; simp only [↓reduceIte]
        by_cases h2j : 2 * j₁ = n
        · simp only [h2j, ↓reduceIte]
          have h1 : ∀ r : Fin n, Real.cos (α₁ * (r.1 : ℝ)) * Real.cos (α₁ * (r.1 : ℝ)) = 1 :=
            fun r ↦ by
              have h2jR : (2 : ℝ) * (j₁ : ℝ) = (n : ℝ) := by exact_mod_cast h2j
              have hpi : α₁ * (r.1 : ℝ) = (r.1 : ℝ) * Real.pi := by
                calc α₁ * (r.1 : ℝ) = ((2 : ℝ) * (j₁ : ℝ)) * (Real.pi * (r.1 : ℝ)) / (n : ℝ) := by
                      simp only [α₁]; ring
                  _ = (r.1 : ℝ) * Real.pi := by rw [h2jR]; field_simp [hnR]
              rw [hpi, Real.cos_nat_mul_pi, ← sq, ← pow_mul, mul_comm r.1 2, pow_mul,
                neg_one_sq, one_pow]
          rw [Finset.sum_congr rfl fun r _ ↦ h1 r, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_one]
        · simp only [h2j, ↓reduceIte]
          have hprod : ∀ r : Fin n, Real.cos (α₁ * (r.1 : ℝ)) * Real.cos (α₁ * (r.1 : ℝ)) =
              (1 + Real.cos ((α₁ + α₁) * (r.1 : ℝ))) / 2 := fun r ↦ by
            rw [add_mul, Real.cos_add, ← sq, ← sq]
            linarith [Real.sin_sq_add_cos_sq (α₁ * (r.1 : ℝ))]
          rw [Finset.sum_congr rfl fun r _ ↦ hprod r, ← Finset.sum_div, Finset.sum_add_distrib,
            (hsum0 (by omega)).1, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one]
      · simp only [hj, ↓reduceIte]
        have hprod : ∀ r : Fin n, Real.cos (α₁ * (r.1 : ℝ)) * Real.cos (α₂ * (r.1 : ℝ)) =
            (Real.cos ((α₁ - α₂) * (r.1 : ℝ)) + Real.cos ((α₁ + α₂) * (r.1 : ℝ))) / 2 :=
          fun r ↦ by rw [sub_mul, add_mul, Real.cos_sub, Real.cos_add]; ring
        rw [Finset.sum_congr rfl fun r _ ↦ hprod r, ← Finset.sum_div, Finset.sum_add_distrib,
          (hdiff0 hj).1, (hsum0 (by omega)).1, add_zero, zero_div]
    · rw [dotProduct]; simp only [rimSinVec]
      by_cases hj : j₁ = j₂
      · subst hj; simp only [↓reduceIte]
        have hprod : ∀ r : Fin n, Real.sin (α₁ * (r.1 : ℝ)) * Real.sin (α₁ * (r.1 : ℝ)) =
            (1 - Real.cos ((α₁ + α₁) * (r.1 : ℝ))) / 2 := fun r ↦ by
          rw [add_mul, Real.cos_add, ← sq, ← sq]
          linarith [Real.sin_sq_add_cos_sq (α₁ * (r.1 : ℝ))]
        rw [Finset.sum_congr rfl fun r _ ↦ hprod r, ← Finset.sum_div, Finset.sum_sub_distrib,
          (hsum0 (by omega)).1, sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one]
      · simp only [hj, ↓reduceIte]
        have hprod : ∀ r : Fin n, Real.sin (α₁ * (r.1 : ℝ)) * Real.sin (α₂ * (r.1 : ℝ)) =
            (Real.cos ((α₁ - α₂) * (r.1 : ℝ)) - Real.cos ((α₁ + α₂) * (r.1 : ℝ))) / 2 :=
          fun r ↦ by rw [sub_mul, add_mul, Real.cos_sub, Real.cos_add]; ring
        rw [Finset.sum_congr rfl fun r _ ↦ hprod r, ← Finset.sum_div, Finset.sum_sub_distrib,
          (hdiff0 hj).1, (hsum0 (by omega)).1, sub_zero, zero_div]
    · rw [dotProduct]; simp only [rimCosVec, rimSinVec]
      have hprod : ∀ r : Fin n, Real.cos (α₁ * (r.1 : ℝ)) * Real.sin (α₂ * (r.1 : ℝ)) =
          (Real.sin ((α₁ + α₂) * (r.1 : ℝ)) - Real.sin ((α₁ - α₂) * (r.1 : ℝ))) / 2 :=
        fun r ↦ by rw [sub_mul, add_mul, Real.sin_add, Real.sin_sub]; ring
      rw [Finset.sum_congr rfl fun r _ ↦ hprod r, ← Finset.sum_div, Finset.sum_sub_distrib,
        (hsum0 (by omega)).2]
      by_cases hj : j₁ = j₂
      · simp [α₁, α₂, hj]
      · rw [(hdiff0 hj).2, sub_zero, zero_div]

/-- Ordered eigenvalues of `wheelGraph n` (`n + 1` vertices): `0`, rim Fourier eigenvalues
`3 - 2 cos(2π j / n)` (`j = ⌊(k + 1) / 2⌋` for `1 ≤ k < n`), and hub eigenvalue `n + 1`. -/
noncomputable def wheelEigenval (n : ℕ) (k : Fin (n + 1)) : ℝ :=
  if k.1 = 0 then 0
  else if k.1 < n then 3 - 2 * Real.cos (2 * Real.pi * (((k.1 + 1) / 2 : ℕ) : ℝ) / (n : ℝ))
  else (n : ℝ) + 1

/-- Definitional expansion of `wheelEigenval`. -/
theorem wheelEigenval_def (n : ℕ) (k : Fin (n + 1)) :
    wheelEigenval n k = if k.1 = 0 then 0
      else if k.1 < n then 3 - 2 * Real.cos (2 * Real.pi * (((k.1 + 1) / 2 : ℕ) : ℝ) / (n : ℝ))
      else (n : ℝ) + 1 := rfl

/-- Ordered orthonormal Fourier-cone eigenbasis of `wheelGraph n` on `Option (Fin n)`. -/
noncomputable def wheelEigenvec (n : ℕ) (k : Fin (n + 1)) : Option (Fin n) → ℝ :=
  if k.1 = 0 then fun _ ↦ 1 / Real.sqrt ((n : ℝ) + 1)
  else if k.1 < n then
    let j : ℕ := (k.1 + 1) / 2
    let c : ℝ := if k.1 % 2 = 1 ∧ 2 * j = n then 1 / Real.sqrt (n : ℝ)
      else Real.sqrt (2 / (n : ℝ))
    fun x ↦ Option.elim x 0 fun r ↦ c *
      if k.1 % 2 = 1 then Real.cos (2 * Real.pi * (j : ℝ) / (n : ℝ) * (r.1 : ℝ))
      else Real.sin (2 * Real.pi * (j : ℝ) / (n : ℝ) * (r.1 : ℝ))
  else
    fun x ↦ Option.elim x ((n : ℝ) / Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)))
      fun _ ↦ -1 / Real.sqrt ((n : ℝ) * ((n : ℝ) + 1))

/-- Definitional expansion of `wheelEigenvec`. -/
theorem wheelEigenvec_def (n : ℕ) (k : Fin (n + 1)) :
    wheelEigenvec n k =
      if k.1 = 0 then fun _ ↦ 1 / Real.sqrt ((n : ℝ) + 1)
      else if k.1 < n then
        let j : ℕ := (k.1 + 1) / 2
        let c : ℝ := if k.1 % 2 = 1 ∧ 2 * j = n then 1 / Real.sqrt (n : ℝ)
          else Real.sqrt (2 / (n : ℝ))
        fun x ↦ Option.elim x 0 fun r ↦ c *
          if k.1 % 2 = 1 then Real.cos (2 * Real.pi * (j : ℝ) / (n : ℝ) * (r.1 : ℝ))
          else Real.sin (2 * Real.pi * (j : ℝ) / (n : ℝ) * (r.1 : ℝ))
      else
        fun x ↦ Option.elim x ((n : ℝ) / Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)))
          fun _ ↦ -1 / Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) := rfl

private lemma liftRim_dotProduct {n : ℕ} (c d : ℝ) (f g : Fin n → ℝ) :
    (fun x : Option (Fin n) ↦ Option.elim x 0 fun r ↦ c * f r) ⬝ᵥ
      (fun x : Option (Fin n) ↦ Option.elim x 0 fun r ↦ d * g r) = (c * d) * (f ⬝ᵥ g) := by
  simp only [dotProduct, Fintype.sum_option, Option.elim_none, Option.elim_some, mul_zero,
    zero_add, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma wheelEigenvec_rim_sum_eq_zero {n : ℕ} (hn : 3 ≤ n) {k : Fin (n + 1)}
    (hk0 : k.1 ≠ 0) (hkn : k.1 < n) :
    wheelEigenvec n k none = 0 ∧ ∑ r : Fin n, wheelEigenvec n k (some r) = 0 := by
  obtain ⟨hsums, _, _⟩ := rimCos_rimSin_props hn
  obtain ⟨hc, hs⟩ := hsums ((k.1 + 1) / 2) (by omega) (by omega)
  simp only [wheelEigenvec_def, hk0, hkn, ↓reduceIte, Option.elim_none, Option.elim_some, true_and]
  rw [← Finset.mul_sum]
  by_cases ho : k.1 % 2 = 1 <;> simp only [ho, ↓reduceIte]
  · exact mul_eq_zero_of_right _ hc
  · exact mul_eq_zero_of_right _ hs

private lemma starGraph_none_lapMatrix_mulVec_apply (n : ℕ) (v : Option (Fin n) → ℝ) :
    ((starGraph (none : Option (Fin n))).lapMatrix ℝ *ᵥ v) none =
      (n : ℝ) * v none - ∑ r : Fin n, v (some r) ∧
    ∀ r : Fin n, ((starGraph (none : Option (Fin n))).lapMatrix ℝ *ᵥ v) (some r) =
      v (some r) - v none := by
  rw [← weightedLapMatrix_unitEdgeWeight]
  refine ⟨?_, fun r ↦ ?_⟩
  · rw [weightedLapMatrix_mulVec_apply _ (isPosEdgeWeight_unitEdgeWeight _).symm,
      Fintype.sum_option]
    have h0 : (if (starGraph (none : Option (Fin n))).Adj none none then
        unitEdgeWeight (starGraph (none : Option (Fin n))) none none * (v none - v none)
        else 0) = 0 := by simp
    have her : (∑ r : Fin n, if (starGraph (none : Option (Fin n))).Adj none (some r) then
        unitEdgeWeight (starGraph (none : Option (Fin n))) none (some r) * (v none - v (some r))
        else 0) = ∑ r : Fin n, (v none - v (some r)) :=
      Finset.sum_congr rfl fun r _ ↦ by
        have hadj : (starGraph (none : Option (Fin n))).Adj none (some r) := by simp
        simp only [hadj, ↓reduceIte, unitEdgeWeight_of_adj _ hadj, one_mul]
    rw [h0, zero_add, her, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  · rw [weightedLapMatrix_mulVec_apply _ (isPosEdgeWeight_unitEdgeWeight _).symm,
      Fintype.sum_option]
    have hadj : (starGraph (none : Option (Fin n))).Adj (some r) none := by simp
    have hn1 : (if (starGraph (none : Option (Fin n))).Adj (some r) none then
        unitEdgeWeight (starGraph (none : Option (Fin n))) (some r) none *
          (v (some r) - v none) else 0) = v (some r) - v none := by
      simp only [hadj, ↓reduceIte, unitEdgeWeight_of_adj _ hadj, one_mul]
    have her : (∑ a : Fin n, if (starGraph (none : Option (Fin n))).Adj (some r) (some a) then
        unitEdgeWeight (starGraph (none : Option (Fin n))) (some r) (some a) *
          (v (some r) - v (some a)) else 0) = 0 := Finset.sum_eq_zero fun _ _ ↦ by simp
    rw [hn1, her, add_zero]

private lemma starGraph_none_lapMatrix_mulVec_wheelEigenvec {n : ℕ} (hn : 3 ≤ n)
    (k : Fin (n + 1)) :
    (starGraph (none : Option (Fin n))).lapMatrix ℝ *ᵥ wheelEigenvec n k =
      (if k.1 = 0 then (0 : ℝ) else if k.1 < n then 1 else (n : ℝ) + 1) • wheelEigenvec n k := by
  obtain ⟨hnone_app, hsome_app⟩ := starGraph_none_lapMatrix_mulVec_apply n (wheelEigenvec n k)
  by_cases hk0 : k.1 = 0
  · ext x; cases x with
    | none =>
      rw [hnone_app]; simp [wheelEigenvec_def, hk0, Finset.sum_const, nsmul_eq_mul]
    | some r =>
      rw [hsome_app r]; simp [wheelEigenvec_def, hk0]
  · by_cases hkn : k.1 < n
    · obtain ⟨hnone, hsum⟩ := wheelEigenvec_rim_sum_eq_zero hn hk0 hkn
      ext x; cases x with
      | none => rw [hnone_app, hnone, hsum]; simp [hk0, hkn, hnone]
      | some r => rw [hsome_app r, hnone]; simp [hk0, hkn]
    · ext x; cases x with
      | none =>
        rw [hnone_app]; simp only [wheelEigenvec_def, hk0, hkn, ↓reduceIte, Option.elim_none,
          Option.elim_some, Pi.smul_apply, smul_eq_mul, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]; ring
      | some r =>
        rw [hsome_app r]; simp only [wheelEigenvec_def, hk0, hkn, ↓reduceIte, Option.elim_none,
          Option.elim_some, Pi.smul_apply, smul_eq_mul]; ring

private lemma wheelEigenvec_dotProduct {n : ℕ} (hn : 3 ≤ n) (k₁ k₂ : Fin (n + 1)) :
    wheelEigenvec n k₁ ⬝ᵥ wheelEigenvec n k₂ = if k₁ = k₂ then 1 else 0 := by
  wlog hle : k₁ ≤ k₂ generalizing k₁ k₂
  · rw [dotProduct_comm, this k₂ k₁ (le_of_not_ge hle)]; simp only [eq_comm]
  have hk_le : k₁.1 ≤ k₂.1 := Fin.le_iff_val_le_val.mp hle
  have hnR_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hnn1_pos : (0 : ℝ) < (n : ℝ) * ((n : ℝ) + 1) := by positivity
  obtain ⟨_, _, hrim_orth⟩ := rimCos_rimSin_props hn
  by_cases h10 : k₁.1 = 0
  · by_cases h20 : k₂.1 = 0
    · have heq : k₁ = k₂ := Fin.ext (by omega)
      simp only [heq, ↓reduceIte, dotProduct, wheelEigenvec_def, h20, Finset.sum_const,
        Finset.card_univ, Fintype.card_option, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
        Nat.cast_one]
      rw [one_div_mul_one_div, Real.mul_self_sqrt hn1_pos.le, mul_one_div_cancel hn1_pos.ne']
    · have hne : k₁ ≠ k₂ := fun h ↦ h20 (h ▸ h10)
      simp only [hne, ↓reduceIte, dotProduct, Fintype.sum_option]
      have h0_apply : ∀ x, wheelEigenvec n k₁ x = 1 / Real.sqrt ((n : ℝ) + 1) :=
        fun x ↦ by simp [wheelEigenvec_def, h10]
      simp_rw [h0_apply, ← Finset.mul_sum]
      by_cases h2n : k₂.1 < n
      · obtain ⟨hn2, hs2⟩ := wheelEigenvec_rim_sum_eq_zero hn h20 h2n
        rw [hn2, hs2, mul_zero, add_zero]
      · simp only [wheelEigenvec_def, h20, h2n, ↓reduceIte, Option.elim_none, Option.elim_some,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  · have h20 : k₂.1 ≠ 0 := by omega
    by_cases h1n : k₁.1 < n <;> by_cases h2n : k₂.1 < n
    · let j₁ : ℕ := (k₁.1 + 1) / 2
      let j₂ : ℕ := (k₂.1 + 1) / 2
      obtain ⟨hcc, hss, hcs⟩ := hrim_orth j₁ j₂ (by omega) (by omega) (by omega) (by omega)
      obtain ⟨_, _, hcs_rev⟩ := hrim_orth j₂ j₁ (by omega) (by omega) (by omega) (by omega)
      have h2n_sq : Real.sqrt (2 / (n : ℝ)) * Real.sqrt (2 / (n : ℝ)) = 2 / (n : ℝ) :=
        Real.mul_self_sqrt (by positivity)
      by_cases heq : k₁ = k₂
      · subst heq; simp only [↓reduceIte, wheelEigenvec_def, h10, h1n]
        by_cases ho : k₁.1 % 2 = 1
        · simp only [ho, ↓reduceIte, true_and]
          rw [liftRim_dotProduct _ _ (rimCosVec n j₁) (rimCosVec n j₁), hcc,
            ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
          dsimp only [j₁]
          by_cases h2j : 2 * ((k₁.1 + 1) / 2) = n
          · simp only [h2j, ↓reduceIte, one_div_mul_one_div, Real.mul_self_sqrt hnR_pos.le,
              one_div_mul_cancel hnR_pos.ne']
          · simp only [h2j, ↓reduceIte, h2n_sq]; field_simp [hnR_pos.ne']
        · have h2j_lt : 2 * j₁ < n := by omega
          simp only [ho, ↓reduceIte, false_and]
          rw [liftRim_dotProduct _ _ (rimSinVec n j₁) (rimSinVec n j₁), h2n_sq,
            hss h2j_lt h2j_lt, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
          field_simp [hnR_pos.ne']
      · have hk_lt : k₁.1 < k₂.1 := lt_of_le_of_ne hk_le fun h ↦ heq (Fin.ext h)
        simp only [heq, ↓reduceIte, wheelEigenvec_def, h10, h20, h1n, h2n]
        by_cases ho1 : k₁.1 % 2 = 1 <;> by_cases ho2 : k₂.1 % 2 = 1
        · have hj : j₁ ≠ j₂ := by omega
          simp only [ho1, ho2, ↓reduceIte]
          rw [liftRim_dotProduct _ _ (rimCosVec n j₁) (rimCosVec n j₂), hcc]; simp [hj]
        · simp only [ho1, ho2, ↓reduceIte]
          rw [liftRim_dotProduct _ _ (rimCosVec n j₁) (rimSinVec n j₂), hcs (by omega), mul_zero]
        · simp only [ho1, ho2, ↓reduceIte]
          rw [dotProduct_comm, liftRim_dotProduct _ _ (rimCosVec n j₂) (rimSinVec n j₁),
            hcs_rev (by omega), mul_zero]
        · have hj : j₁ ≠ j₂ := by omega
          simp only [ho1, ho2, ↓reduceIte]
          rw [liftRim_dotProduct _ _ (rimSinVec n j₁) (rimSinVec n j₂),
            hss (by omega) (by omega)]; simp [hj]
    · have hne : k₁ ≠ k₂ := fun h ↦ h2n (h ▸ h1n)
      obtain ⟨hn1, hs1⟩ := wheelEigenvec_rim_sum_eq_zero hn h10 h1n
      simp only [hne, ↓reduceIte, dotProduct, Fintype.sum_option, hn1, zero_mul, zero_add]
      have hhub : ∀ r, wheelEigenvec n k₂ (some r) = -1 / Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) :=
        fun _ ↦ by simp [wheelEigenvec_def, h20, h2n]
      simp_rw [hhub]; rw [← Finset.sum_mul, hs1, zero_mul]
    · exfalso; omega
    · have heq : k₁ = k₂ := Fin.ext (by have := k₁.2; have := k₂.2; omega)
      subst heq
      simp only [↓reduceIte, dotProduct, Fintype.sum_option, wheelEigenvec_def, h10, h1n,
        Option.elim_none, Option.elim_some, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      rw [div_mul_div_comm, div_mul_div_comm, Real.mul_self_sqrt hnn1_pos.le]
      field_simp [hnn1_pos.ne']

/-- **Complete spectral decomposition of `wheelGraph n`**: for every `3 ≤ n`,
`(wheelEigenval n, wheelEigenvec n)` is a Laplacian eigenbasis of
`(wheelGraph n, unitEdgeWeight (wheelGraph n))`. -/
theorem isLaplacianEigenbasis_wheelGraph {n : ℕ} (hn : 3 ≤ n) :
    IsLaplacianEigenbasis (wheelGraph n) (unitEdgeWeight (wheelGraph n))
      (wheelEigenval n) (wheelEigenvec n) := by
  have hnR_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  obtain ⟨_, hcyc_ev, _⟩ := rimCos_rimSin_props hn
  let rimL : Matrix (Option (Fin n)) (Option (Fin n)) ℝ :=
    Matrix.of fun x y ↦ match x, y with
      | some i, some j => (cycleGraph n).lapMatrix ℝ i j
      | _, _ => 0
  have hrim_lift : ∀ (c : ℝ) (f : Fin n → ℝ),
      rimL *ᵥ (fun x ↦ Option.elim x 0 fun r ↦ c * f r) =
      fun x ↦ Option.elim x 0 fun r ↦ c * ((cycleGraph n).lapMatrix ℝ *ᵥ f) r := fun c f ↦ by
    ext x; cases x <;> simp [rimL, mulVec, dotProduct, Fintype.sum_option, Finset.mul_sum,
      mul_left_comm]
  have hrim_const : ∀ (v : Option (Fin n) → ℝ) (c : ℝ),
      (∀ r : Fin n, v (some r) = c) → rimL *ᵥ v = 0 := fun v c hv ↦ by
    ext x; cases x with
    | none => simp [rimL, mulVec, dotProduct]
    | some i =>
      simp only [Pi.zero_apply, rimL, mulVec, dotProduct, Fintype.sum_option, Matrix.of_apply,
        zero_mul, zero_add]
      simp_rw [hv]
      have h0 := congrFun (mulVec_smul ((cycleGraph n).lapMatrix ℝ) c 1) i
      rw [lapMatrix_mulVec_one_eq_zero, smul_zero] at h0
      simpa [mulVec, dotProduct] using h0
  refine ⟨⟨by simp, wheelEigenvec_dotProduct hn, fun k ↦ ?_, fun k₁ k₂ hk ↦ ?_⟩,
    fun _ ↦ ⟨by simp [wheelEigenval_def], ?_⟩⟩
  · rw [weightedLapMatrix_unitEdgeWeight, wheelGraph_lapMatrix_eq_starGraph_add_rim]
    change ((starGraph (none : Option (Fin n))).lapMatrix ℝ + rimL) *ᵥ wheelEigenvec n k = _
    rw [add_mulVec, starGraph_none_lapMatrix_mulVec_wheelEigenvec hn k]
    by_cases hk0 : k.1 = 0
    · rw [hrim_const _ (1 / Real.sqrt ((n : ℝ) + 1)) fun _ ↦ by simp [wheelEigenvec_def, hk0]]
      simp [wheelEigenval_def, hk0]
    · by_cases hkn : k.1 < n
      · let j : ℕ := (k.1 + 1) / 2
        obtain ⟨hcos_ev, hsin_ev⟩ := hcyc_ev j
        simp only [wheelEigenval_def, wheelEigenvec_def, hk0, hkn, ↓reduceIte, one_smul]
        by_cases ho : k.1 % 2 = 1 <;> simp only [ho, ↓reduceIte]
        · rw [hrim_lift _ (rimCosVec n j), hcos_ev]
          ext x; cases x <;>
            simp only [Option.elim_none, Option.elim_some, Pi.add_apply, Pi.smul_apply,
              smul_eq_mul, rimCosVec] <;> ring
        · rw [hrim_lift _ (rimSinVec n j), hsin_ev]
          ext x; cases x <;>
            simp only [Option.elim_none, Option.elim_some, Pi.add_apply, Pi.smul_apply,
              smul_eq_mul, rimSinVec] <;> ring
      · rw [hrim_const _ (-1 / Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)))
          fun _ ↦ by simp [wheelEigenvec_def, hk0, hkn], add_zero]
        simp [wheelEigenval_def, hk0, hkn]
  · have hle : k₁.1 ≤ k₂.1 := Fin.le_iff_val_le_val.mp hk
    simp only [wheelEigenval_def]
    split_ifs with h10 h20 h2n h1n
    · exact le_rfl
    · linarith [Real.cos_le_one (2 * Real.pi * (((k₂.1 + 1) / 2 : ℕ) : ℝ) / (n : ℝ))]
    · positivity
    · omega
    · have hj_le : (k₁.1 + 1) / 2 ≤ (k₂.1 + 1) / 2 := Nat.div_le_div_right (by omega)
      have hj2_bound : 2 * ((k₂.1 + 1) / 2) ≤ n := by omega
      have hy_pi : 2 * Real.pi * (((k₂.1 + 1) / 2 : ℕ) : ℝ) / (n : ℝ) ≤ Real.pi := by
        rw [div_le_iff₀ hnR_pos]
        have : (2 : ℝ) * (((k₂.1 + 1) / 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast hj2_bound
        nlinarith [Real.pi_pos]
      have hxy : 2 * Real.pi * (((k₁.1 + 1) / 2 : ℕ) : ℝ) / (n : ℝ) ≤
          2 * Real.pi * (((k₂.1 + 1) / 2 : ℕ) : ℝ) / (n : ℝ) := by gcongr
      linarith [Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hy_pi hxy]
    · by_cases hn4 : 4 ≤ n
      · have : (4 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn4
        linarith [Real.neg_one_le_cos (2 * Real.pi * (((k₁.1 + 1) / 2 : ℕ) : ℝ) / (n : ℝ))]
      · have hn_eq : n = 3 := by omega
        subst hn_eq
        have hj1 : (k₁.1 + 1) / 2 = 1 := by omega
        have hcos3 : Real.cos (2 * Real.pi * (1 : ℝ) / (3 : ℝ)) = -1 / 2 := by
          rw [show 2 * Real.pi * (1 : ℝ) / (3 : ℝ) = Real.pi - Real.pi / 3 by ring,
            Real.cos_pi_sub, Real.cos_pi_div_three]; ring
        rw [hj1]; push_cast; linarith [hcos3]
    · omega
    · omega
    · exact le_rfl
  · ext x; simp [wheelEigenvec_def, Nat.cast_add, Nat.cast_one]

/-- Among all nonzero rim frequencies `1 ≤ j < n` (`3 ≤ n`), `3 - 2 cos(2π j / n)` attains its
minimum `3 - 2 cos(2π / n)` at `j = 1` and `j = n - 1`. -/
theorem wheel_rim_eigenval_min_and_symm {n : ℕ} (hn : 3 ≤ n) :
    3 - 2 * Real.cos (2 * Real.pi * ((n - 1 : ℕ) : ℝ) / (n : ℝ)) =
      3 - 2 * Real.cos (2 * Real.pi / (n : ℝ)) ∧
    ∀ j : ℕ, 1 ≤ j → j < n →
      3 - 2 * Real.cos (2 * Real.pi / (n : ℝ)) ≤
        3 - 2 * Real.cos (2 * Real.pi * (j : ℝ) / (n : ℝ)) := by
  have hnR_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsymm : ∀ j : ℕ, j ≤ n →
      Real.cos (2 * Real.pi * ((n - j : ℕ) : ℝ) / (n : ℝ)) =
        Real.cos (2 * Real.pi * (j : ℝ) / (n : ℝ)) := fun j hj ↦ by
    rw [Nat.cast_sub hj, show 2 * Real.pi * ((n : ℝ) - (j : ℝ)) / (n : ℝ) =
      2 * Real.pi - 2 * Real.pi * (j : ℝ) / (n : ℝ) by field_simp [hnR_pos.ne'],
      Real.cos_two_pi_sub]
  have hhalf : ∀ m : ℕ, 1 ≤ m → 2 * m ≤ n →
      3 - 2 * Real.cos (2 * Real.pi / (n : ℝ)) ≤
        3 - 2 * Real.cos (2 * Real.pi * (m : ℝ) / (n : ℝ)) := fun m hm1 hm2 ↦ by
    have hy_pi : 2 * Real.pi * (m : ℝ) / (n : ℝ) ≤ Real.pi := by
      rw [div_le_iff₀ hnR_pos]
      have : (2 : ℝ) * (m : ℝ) ≤ n := by exact_mod_cast hm2
      nlinarith [Real.pi_pos]
    have hx_le : 2 * Real.pi / (n : ℝ) ≤ 2 * Real.pi * (m : ℝ) / (n : ℝ) := by
      have : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm1
      exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hnR_pos.le
    linarith [Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hy_pi hx_le]
  refine ⟨by have h1 := hsymm 1 (by omega)
             rw [Nat.cast_one, mul_one] at h1
             exact congrArg (fun c ↦ 3 - 2 * c) h1, fun j hj1 hjn ↦ ?_⟩
  by_cases hj2 : 2 * j ≤ n
  · exact hhalf j hj1 hj2
  · have hsub := hsymm (n - j) (by omega)
    rw [Nat.sub_sub_self (by omega)] at hsub
    rw [hsub]; exact hhalf (n - j) (by omega) (by omega)

/-- Under `(wheelEigenval n, wheelEigenvec n)`, `(starGraph none, wheelStarWeight n)` is a
spanning-tree $3$-sparsifier of `(wheelGraph n, unitEdgeWeight (wheelGraph n))` for `3 ≤ n`. -/
theorem isKSparsifier_wheelGraph_wheelEigenbasis {n : ℕ} (hn : 3 ≤ n) :
    IsKSparsifier (wheelGraph n) (unitEdgeWeight (wheelGraph n))
      (wheelEigenval n) (wheelEigenvec n) 3
      (starGraph (none : Option (Fin n))) (wheelStarWeight n) := by
  let c : ℝ := 3 - 2 * Real.cos (2 * Real.pi / (n : ℝ))
  have hc_pos : 0 < c := by dsimp only [c]; linarith [Real.cos_le_one (2 * Real.pi / (n : ℝ))]
  let lam' : Fin (n + 1) → ℝ := fun k ↦
    c * (if k.1 = 0 then 0 else if k.1 < n then 1 else (n : ℝ) + 1)
  have hBasis' : IsOrderedEigenbasis
      ((starGraph (none : Option (Fin n))).weightedLapMatrix (wheelStarWeight n))
      lam' (wheelEigenvec n) := by
    refine ⟨by simp, wheelEigenvec_dotProduct hn, fun k ↦ ?_, fun k₁ k₂ hk ↦ ?_⟩
    · rw [wheelStarWeight_def, weightedLapMatrix_smul, weightedLapMatrix_unitEdgeWeight,
        smul_mulVec, starGraph_none_lapMatrix_mulVec_wheelEigenvec hn k, smul_smul]
    · have hle : k₁.1 ≤ k₂.1 := Fin.le_iff_val_le_val.mp hk
      refine mul_le_mul_of_nonneg_left ?_ hc_pos.le
      split_ifs <;> try linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
      omega
  refine ⟨starGraph_none_lt_wheelGraph (by omega), starGraph_none_le_wheelGraph n,
    isPosEdgeWeight_wheelStarWeight n, lam', wheelEigenvec n, hBasis', fun k hk ↦ ⟨?_, rfl⟩⟩
  rcases k with ⟨_ | _ | _ | kv, hkv⟩
  · simp [lam', wheelEigenval_def]
  · simp [lam', wheelEigenval_def, c, show 1 < n by omega]
  · simp [lam', wheelEigenval_def, c, show 2 < n by omega]
  · simp at hk; omega

/-- **Wheel graph spanning-tree $3$-sparsifier theorem**: for every `3 ≤ n`, `starGraph none` is a
spanning tree and there exists a Laplacian eigenbasis `(lam, phi)` of `wheelGraph n` under which
`(starGraph none, wheelStarWeight n)` is a $3$-sparsifier. -/
theorem exists_isLaplacianEigenbasis_wheelGraph_isKSparsifier {n : ℕ} (hn : 3 ≤ n) :
    (starGraph (none : Option (Fin n))).IsTree ∧
      ∃ (lam : Fin (n + 1) → ℝ) (phi : Fin (n + 1) → Option (Fin n) → ℝ),
        IsLaplacianEigenbasis (wheelGraph n) (unitEdgeWeight (wheelGraph n)) lam phi ∧
        IsKSparsifier (wheelGraph n) (unitEdgeWeight (wheelGraph n)) lam phi 3
          (starGraph (none : Option (Fin n))) (wheelStarWeight n) :=
  ⟨isTree_starGraph none, wheelEigenval n, wheelEigenvec n, isLaplacianEigenbasis_wheelGraph hn,
    isKSparsifier_wheelGraph_wheelEigenbasis hn⟩

/-- **Eigenbasis-independent wheel $3$-sparsifier theorem (`4 ≤ n`)**: when `4 ≤ n`,
`lam ⟨2, _⟩ = 3 - 2 cos(2π / n) < lam ⟨3, _⟩`, so `(starGraph none, wheelStarWeight n)` is a
spanning-tree $3$-sparsifier of `wheelGraph n` for **every** Laplacian eigenbasis `(lam, phi)`. -/
theorem isKSparsifier_wheelGraph_of_four_le {n : ℕ} (hn : 4 ≤ n)
    {lam : Fin (n + 1) → ℝ} {phi : Fin (n + 1) → Option (Fin n) → ℝ}
    (hBasis : IsLaplacianEigenbasis (wheelGraph n) (unitEdgeWeight (wheelGraph n)) lam phi) :
    lam ⟨2, by omega⟩ = 3 - 2 * Real.cos (2 * Real.pi / (n : ℝ)) ∧
      lam ⟨2, by omega⟩ < lam ⟨3, by omega⟩ ∧
      IsKSparsifier (wheelGraph n) (unitEdgeWeight (wheelGraph n)) lam phi 3
        (starGraph (none : Option (Fin n))) (wheelStarWeight n) := by
  have hW := isLaplacianEigenbasis_wheelGraph (n := n) (by omega)
  have hlam_eq : lam = wheelEigenval n := hBasis.isOrderedEigenbasis.lam_eq hW.isOrderedEigenbasis
  have hl2 : wheelEigenval n ⟨2, by omega⟩ = 3 - 2 * Real.cos (2 * Real.pi / (n : ℝ)) := by
    simp [wheelEigenval_def, show 2 < n by omega]
  have hl3 : wheelEigenval n ⟨3, by omega⟩ =
      3 - 2 * Real.cos (2 * Real.pi * 2 / (n : ℝ)) := by
    simp [wheelEigenval_def, show 3 < n by omega]
  have hlt : wheelEigenval n ⟨2, by omega⟩ < wheelEigenval n ⟨3, by omega⟩ := by
    rw [hl2, hl3]
    have hnR_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hy_pi : 2 * Real.pi * 2 / (n : ℝ) ≤ Real.pi := by
      rw [div_le_iff₀ hnR_pos]
      have : (4 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
      nlinarith [Real.pi_pos]
    have hx_lt : 2 * Real.pi / (n : ℝ) < 2 * Real.pi * 2 / (n : ℝ) :=
      div_lt_div_of_pos_right (by linarith [Real.pi_pos]) hnR_pos
    linarith [Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) hy_pi hx_lt]
  have hSetEq := isospectralLaplacianSet_eq_of_lam_lt hBasis hW (k := 3) (by omega) (by omega)
    (hlam_eq ▸ hlt)
  have hIsoW := (isKSparsifier_wheelGraph_wheelEigenbasis (by omega : 3 ≤ n)).isKIsospectralSubgraph
  have hIso : IsKIsospectralSubgraph (wheelGraph n) (unitEdgeWeight (wheelGraph n)) lam phi 3
      (starGraph (none : Option (Fin n))) (wheelStarWeight n) := by
    rw [← weightedLapMatrix_mem_isospectralLaplacianSet_iff (isPosEdgeWeight_wheelStarWeight n),
      hSetEq, weightedLapMatrix_mem_isospectralLaplacianSet_iff (isPosEdgeWeight_wheelStarWeight n)]
    exact hIsoW
  exact ⟨hlam_eq ▸ hl2, hlam_eq ▸ hlt, starGraph_none_lt_wheelGraph (by omega), hIso⟩

end WheelGraph

/-! ### General Spanning-Tree Principle and Tree Boundary Counterexample -/

section GeneralPrinciple

/-- Restricting `unitEdgeWeight G` to a subgraph `H ≤ G` yields `unitEdgeWeight H`. -/
@[simp] theorem restrictEdgeWeight_unitEdgeWeight_of_le {V : Type*} {G H : SimpleGraph V}
    (hHG : H ≤ G) : restrictEdgeWeight H (unitEdgeWeight G) = unitEdgeWeight H := by
  ext u v; by_cases h : H.Adj u v
  · rw [restrictEdgeWeight_of_adj H _ h, unitEdgeWeight_of_adj G (hHG h), unitEdgeWeight_of_adj H h]
  · rw [restrictEdgeWeight_of_not_adj H _ h, unitEdgeWeight_of_not_adj H h]

/-- For a spanning tree `T ≤ G`, `T < G` holds if and only if `¬G.IsTree`. -/
theorem lt_iff_not_isTree_of_le_of_isTree {V : Type*} {G T : SimpleGraph V}
    (hTG : T ≤ G) (hT : T.IsTree) : T < G ↔ ¬G.IsTree :=
  ⟨fun hlt hGTree ↦ hlt.ne (eq_of_le_of_connected_of_isTree hGTree hTG hT.connected),
   fun hnTree ↦ lt_of_le_of_ne hTG fun heq ↦ hnTree (heq ▸ hT)⟩

/-- If `T ≤ G` and every edge of `G` outside `T` connects vertices where `phiT i` (`i.1 < k`) is
equal, then `L_G - L_T` is positive semidefinite and annihilates `phiT i` for all `i.1 < k`. -/
theorem posSemidef_weightedLapMatrix_sub_restrict_and_mulVec_eq_zero
    {V : Type*} [Fintype V] [DecidableEq V] {G T : SimpleGraph V} {w : V → V → ℝ}
    {n k : ℕ} {phiT : Fin n → V → ℝ} (hw : IsPosEdgeWeight G w) (hTG : T ≤ G)
    (hconst : ∀ u v : V, G.Adj u v → T.Adj u v ∨ ∀ i : Fin n, i.1 < k → phiT i u = phiT i v) :
    (G.weightedLapMatrix w - T.weightedLapMatrix (restrictEdgeWeight T w)).PosSemidef ∧
      ∀ i : Fin n, i.1 < k →
        (G.weightedLapMatrix w - T.weightedLapMatrix (restrictEdgeWeight T w)) *ᵥ phiT i = 0 := by
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  let _ : DecidableRel T.Adj := Classical.decRel T.Adj
  let D := G.weightedLapMatrix w - T.weightedLapMatrix (restrictEdgeWeight T w)
  have hwT : IsPosEdgeWeight T (restrictEdgeWeight T w) := hw.restrict hTG
  have hquad : ∀ x : V → ℝ, x ⬝ᵥ (D *ᵥ x) =
      (∑ u : V, ∑ v : V, if G.Adj u v ∧ ¬T.Adj u v then w u v * (x u - x v) ^ 2 else 0) / 2 := by
    intro x
    rw [sub_mulVec, dotProduct_sub, ← weightedQuadForm_def, ← weightedQuadForm_def,
      weightedQuadForm_eq_half_sum G hw.symm x, weightedQuadForm_eq_half_sum T hwT.symm x,
      ← sub_div, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hTuv : T.Adj u v
    · simp [hTuv, hTG hTuv]
    · by_cases hGuv : G.Adj u v <;> simp [hGuv, hTuv]
  have hPSD : D.PosSemidef :=
    PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_iff_isSymm.mpr (hw.isSymm_weightedLapMatrix.sub hwT.isSymm_weightedLapMatrix))
      fun x ↦ by
        rw [star_trivial, hquad x]
        refine div_nonneg (Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ ?_) zero_le_two
        split_ifs with h
        · exact mul_nonneg (hw.pos h.1).le (sq_nonneg _)
        · exact le_rfl
  refine ⟨hPSD, fun i hi ↦ ?_⟩
  rw [← hPSD.dotProduct_mulVec_zero_iff, star_trivial, hquad (phiT i)]
  suffices ∀ u v : V, (if G.Adj u v ∧ ¬T.Adj u v then
      w u v * (phiT i u - phiT i v) ^ 2 else 0) = 0 by simp [this]
  intro u v; split_ifs with h
  · exact (hconst u v h.1).elim (fun hTa ↦ False.elim (h.2 hTa)) fun heq ↦ by simp [heq i hi]
  · rfl

/-- **General spanning-tree isospectrality principle**: if `(G, w)` is a positively weighted graph,
`T ≤ G` (`k ≤ n`), and `(lamT, phiT)` is a Laplacian eigenbasis of `(T, restrictEdgeWeight T w)`
whose first `k` eigenvectors are constant across all non-tree edges of `G`, then `(G, w)` admits an
extended Laplacian eigenbasis `(lamG, phiG)` agreeing with `(lamT, phiT)` on `i.1 < k` under which
`(T, restrictEdgeWeight T w)` is `$k$-isospectral` to `(G, w)`. -/
theorem exists_isLaplacianEigenbasis_and_isKIsospectralSubgraph_of_isTree
    {V : Type*} [Fintype V] [DecidableEq V] {G T : SimpleGraph V} {w : V → V → ℝ}
    {n : ℕ} {lamT : Fin n → ℝ} {phiT : Fin n → V → ℝ} {k : ℕ}
    (hw : IsPosEdgeWeight G w) (hTG : T ≤ G)
    (hBasisT : IsLaplacianEigenbasis T (restrictEdgeWeight T w) lamT phiT) (hkn : k ≤ n)
    (hconst : ∀ u v : V, G.Adj u v → T.Adj u v ∨ ∀ i : Fin n, i.1 < k → phiT i u = phiT i v) :
    ∃ (lamG : Fin n → ℝ) (phiG : Fin n → V → ℝ),
      IsLaplacianEigenbasis G w lamG phiG ∧
      (∀ i : Fin n, i.1 < k → lamG i = lamT i ∧ phiG i = phiT i) ∧
      IsKIsospectralSubgraph G w lamG phiG k T (restrictEdgeWeight T w) := by
  have hwT : IsPosEdgeWeight T (restrictEdgeWeight T w) := hw.restrict hTG
  by_cases hk0 : k = 0
  · subst hk0
    obtain ⟨lamG, phiG, hBG⟩ := hw.exists_isLaplacianEigenbasis hBasisT.card_eq
    exact ⟨lamG, phiG, hBG, fun _ hi ↦ False.elim (Nat.not_lt_zero _ hi),
      ⟨hTG, hwT, lamT, phiT, hBasisT.isOrderedEigenbasis,
        fun _ hi ↦ False.elim (Nat.not_lt_zero _ hi)⟩⟩
  · obtain ⟨hPSD_diff, hker_diff⟩ :=
      posSemidef_weightedLapMatrix_sub_restrict_and_mulVec_eq_zero hw hTG hconst
    have hLG_low : ∀ i : Fin n, i.1 < k → G.weightedLapMatrix w *ᵥ phiT i = lamT i • phiT i :=
      fun i hi ↦ by
        have h0 := hker_diff i hi
        rw [sub_mulVec, sub_eq_zero] at h0; rw [h0, hBasisT.isOrderedEigenbasis.mulVec_phi i]
    let M : Matrix (Fin (n - k)) (Fin (n - k)) ℝ :=
      (highEigenMatrix phiT k)ᵀ * G.weightedLapMatrix w * highEigenMatrix phiT k
    have hMSymm : M.IsSymm := by
      rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose,
        hw.isSymm_weightedLapMatrix.eq, ← Matrix.mul_assoc]
    obtain ⟨μ, b, hMBasis⟩ := exists_isOrderedEigenbasis hMSymm (Fintype.card_fin (n - k))
    let lamG : Fin n → ℝ := fun i ↦
      if hi : i.1 < k then lamT i else μ ⟨i.1 - k, by have := i.2; omega⟩
    let phiG : Fin n → V → ℝ := fun i ↦
      if hi : i.1 < k then phiT i else highEigenMatrix phiT k *ᵥ b ⟨i.1 - k, by have := i.2; omega⟩
    have hHigh_low : ∀ i : Fin n, i.1 < k → (highEigenMatrix phiT k)ᵀ *ᵥ phiT i = 0 :=
      fun i hi ↦ by
        ext r; have hr_ne : (⟨k + r.1, by omega⟩ : Fin n) ≠ i := fun heq ↦ by
          have := Fin.ext_iff.mp heq; simp only at this; omega
        simpa [mulVec, dotProduct] using hBasisT.isOrderedEigenbasis.dotProduct_phi_of_ne hr_ne
    have hLG_high : ∀ r : Fin (n - k),
        G.weightedLapMatrix w *ᵥ (highEigenMatrix phiT k *ᵥ b r) =
          μ r • (highEigenMatrix phiT k *ᵥ b r) := fun r ↦ by
      let ψ := highEigenMatrix phiT k *ᵥ b r
      have horth_low : ∀ j : Fin k,
          phiT ⟨j.1, Nat.lt_of_lt_of_le j.2 hkn⟩ ⬝ᵥ (G.weightedLapMatrix w *ᵥ ψ) = 0 := fun j ↦ by
        rw [dotProduct_mulVec_eq, hw.isSymm_weightedLapMatrix.eq,
          hLG_low ⟨j.1, Nat.lt_of_lt_of_le j.2 hkn⟩ j.2, smul_dotProduct, dotProduct_mulVec_eq,
          hHigh_low ⟨j.1, Nat.lt_of_lt_of_le j.2 hkn⟩ j.2, zero_dotProduct, smul_zero]
      have hexp := hBasisT.isOrderedEigenbasis.eq_sum_dotProduct_phi (G.weightedLapMatrix w *ᵥ ψ)
      rw [sum_fin_split hkn, Finset.sum_eq_zero (fun j _ ↦ by rw [horth_low j, zero_smul]),
        zero_add] at hexp
      have hhigh_eq : (∑ s : Fin (n - k), (phiT ⟨k + s.1, by omega⟩ ⬝ᵥ
          (G.weightedLapMatrix w *ᵥ ψ)) • phiT ⟨k + s.1, by omega⟩) =
          highEigenMatrix phiT k *ᵥ (M *ᵥ b r) := by
        have hm : M *ᵥ b r = (highEigenMatrix phiT k)ᵀ *ᵥ (G.weightedLapMatrix w *ᵥ ψ) := by
          simp only [M, ψ, Matrix.mul_assoc, ← mulVec_mulVec]
        rw [hm]; ext v; simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]
      rw [hexp, hhigh_eq, hMBasis.mulVec_phi r, mulVec_smul]
    have hμ_ge : ∀ r : Fin (n - k), lamT ⟨k - 1, by omega⟩ ≤ μ r := fun r ↦ by
      let ψ := highEigenMatrix phiT k *ᵥ b r
      have hψ_norm : ψ ⬝ᵥ ψ = 1 := by
        rw [dotProduct_mulVec_eq, mulVec_mulVec,
          hBasisT.isOrderedEigenbasis.transpose_highEigenMatrix_mul_self k, one_mulVec,
          hMBasis.dotProduct_phi_self r]
      have hμ_eq : μ r = ψ ⬝ᵥ (G.weightedLapMatrix w *ᵥ ψ) := by
        rw [hLG_high r, dotProduct_smul, hψ_norm, smul_eq_mul, mul_one]
      have hdiff_nn : 0 ≤ ψ ⬝ᵥ ((G.weightedLapMatrix w -
          T.weightedLapMatrix (restrictEdgeWeight T w)) *ᵥ ψ) := by
        simpa using hPSD_diff.dotProduct_mulVec_nonneg ψ
      rw [sub_mulVec, dotProduct_sub] at hdiff_nn
      have hLT_ge : lamT ⟨k - 1, by omega⟩ ≤
          ψ ⬝ᵥ (T.weightedLapMatrix (restrictEdgeWeight T w) *ᵥ ψ) := by
        rw [hBasisT.isOrderedEigenbasis.quadForm_eq_sum ψ]
        have hparseval : ∑ m : Fin n, (phiT m ⬝ᵥ ψ) ^ 2 = 1 := by
          simpa [sq] using
            (hBasisT.isOrderedEigenbasis.dotProduct_eq_sum_dotProduct_phi ψ ψ).symm.trans hψ_norm
        calc lamT ⟨k - 1, by omega⟩
            = ∑ m : Fin n, lamT ⟨k - 1, by omega⟩ * (phiT m ⬝ᵥ ψ) ^ 2 := by
                rw [← Finset.mul_sum, hparseval, mul_one]
          _ ≤ ∑ m : Fin n, lamT m * (phiT m ⬝ᵥ ψ) ^ 2 := Finset.sum_le_sum fun m _ ↦ by
              by_cases hm : m.1 < k
              · simp [show phiT m ⬝ᵥ ψ = 0 by
                  rw [dotProduct_mulVec_eq, hHigh_low m hm, zero_dotProduct]]
              · exact mul_le_mul_of_nonneg_right
                  (hBasisT.isOrderedEigenbasis.monotone_lam (Fin.mk_le_mk.mpr (by omega)))
                  (sq_nonneg _)
      linarith
    have hBasisG : IsLaplacianEigenbasis G w lamG phiG := by
      refine ⟨⟨hBasisT.card_eq, fun i j ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩, fun h0 ↦ ?_⟩
      · by_cases hi : i.1 < k <;> by_cases hj : j.1 < k
        · simp [phiG, hi, hj, hBasisT.isOrderedEigenbasis.dotProduct_phi i j]
        · simp [phiG, hi, hj, show i ≠ j from fun heq ↦ hj (heq ▸ hi),
            dotProduct_mulVec_eq, hHigh_low i hi]
        · rw [dotProduct_comm]; simp [phiG, hi, hj, show i ≠ j from fun heq ↦ hi (heq.symm ▸ hj),
            dotProduct_mulVec_eq, hHigh_low j hj]
        · simp only [phiG, hi, hj, ↓reduceDIte]
          rw [dotProduct_mulVec_eq, mulVec_mulVec,
            hBasisT.isOrderedEigenbasis.transpose_highEigenMatrix_mul_self k, one_mulVec,
            hMBasis.dotProduct_phi]
          simp [show (⟨i.1 - k, by have := i.2; omega⟩ : Fin (n - k)) =
              ⟨j.1 - k, by have := j.2; omega⟩ ↔ i = j by
            simp only [Fin.ext_iff]; have := i.2; have := j.2; omega]
      · by_cases hi : i.1 < k
        · simp [phiG, lamG, hi, hLG_low i hi]
        · simp [phiG, lamG, hi, hLG_high ⟨i.1 - k, by have := i.2; omega⟩]
      · by_cases hi : i.1 < k <;> by_cases hj : j.1 < k
        · simp [lamG, hi, hj, hBasisT.isOrderedEigenbasis.monotone_lam hij]
        · simp only [lamG, hi, hj, ↓reduceDIte]
          exact (hBasisT.isOrderedEigenbasis.monotone_lam
            (Fin.mk_le_mk.mpr (by omega))).trans (hμ_ge ⟨j.1 - k, by have := j.2; omega⟩)
        · exfalso; have := Fin.le_iff_val_le_val.mp hij; omega
        · simp only [lamG, hi, hj, ↓reduceDIte]
          exact hMBasis.monotone_lam
            (Fin.mk_le_mk.mpr (by have := Fin.le_iff_val_le_val.mp hij; omega))
      · have h0k : (⟨0, h0⟩ : Fin n).1 < k := by simp; omega
        simp [lamG, phiG, h0k, hBasisT.lam_zero h0, hBasisT.phi_zero h0]
    exact ⟨lamG, phiG, hBasisG, fun i hi ↦ by simp [lamG, phiG, hi],
      ⟨hTG, hwT, lamT, phiT, hBasisT.isOrderedEigenbasis, fun i hi ↦ by simp [lamG, phiG, hi]⟩⟩

/-- **General spanning-tree sparsification principle**: if `(G, w)` is a positively weighted graph
that is **not** itself a tree (`¬G.IsTree`), and `T ≤ G` is a spanning tree (`T.IsTree`, which
forces `G.Connected`) whose first `k` Laplacian eigenvectors (`k ≤ n`) are constant across all
non-tree edges of `G`, then `(T, restrictEdgeWeight T w)` is a `$k$-sparsifier` of `(G, w)` under
an extended Laplacian eigenbasis `(lamG, phiG)`. -/
theorem exists_isLaplacianEigenbasis_and_isKSparsifier_of_isTree
    {V : Type*} [Fintype V] [DecidableEq V] {G T : SimpleGraph V} {w : V → V → ℝ}
    {n : ℕ} {lamT : Fin n → ℝ} {phiT : Fin n → V → ℝ} {k : ℕ}
    (hnTree : ¬G.IsTree) (hw : IsPosEdgeWeight G w) (hTG : T ≤ G)
    (hT : T.IsTree) (hBasisT : IsLaplacianEigenbasis T (restrictEdgeWeight T w) lamT phiT)
    (hkn : k ≤ n)
    (hconst : ∀ u v : V, G.Adj u v → T.Adj u v ∨ ∀ i : Fin n, i.1 < k → phiT i u = phiT i v) :
    G.Connected ∧ ∃ (lamG : Fin n → ℝ) (phiG : Fin n → V → ℝ),
      IsLaplacianEigenbasis G w lamG phiG ∧
      (∀ i : Fin n, i.1 < k → lamG i = lamT i ∧ phiG i = phiT i) ∧
      IsKSparsifier G w lamG phiG k T (restrictEdgeWeight T w) := by
  obtain ⟨lamG, phiG, hBG, hAgree, hIso⟩ :=
    exists_isLaplacianEigenbasis_and_isKIsospectralSubgraph_of_isTree hw hTG hBasisT hkn hconst
  exact ⟨hT.connected.mono hTG, lamG, phiG, hBG, hAgree,
    (lt_iff_not_isTree_of_le_of_isTree hTG hT).mpr hnTree, hIso⟩

/-- **Tree boundary counterexample**: on `Fin 3`, the 3-vertex tree `G = starGraph 0` with unit
weights and spanning tree `T = G` satisfies all standing hypotheses of the general spanning-tree
principle at `k = 2`, yet `T` is not a `2`-sparsifier (and `G` admits no `2`-sparsifiers at all). -/
theorem counterexample_general_principle_isTree_fin_three :
    let G : SimpleGraph (Fin 3) := starGraph 0
    let w : Fin 3 → Fin 3 → ℝ := unitEdgeWeight G
    let T : SimpleGraph (Fin 3) := G
    G.Connected ∧ IsPosEdgeWeight G w ∧ T ≤ G ∧ T.IsTree ∧
      (∃ (lamT : Fin 3 → ℝ) (phiT : Fin 3 → Fin 3 → ℝ),
        IsLaplacianEigenbasis T (restrictEdgeWeight T w) lamT phiT ∧
        ∀ u v : Fin 3, G.Adj u v → T.Adj u v ∨ ∀ i : Fin 3, i.1 < 2 → phiT i u = phiT i v) ∧
      (∀ (lamG : Fin 3 → ℝ) (phiG : Fin 3 → Fin 3 → ℝ),
        ¬IsKSparsifier G w lamG phiG 2 T (restrictEdgeWeight T w)) ∧
      (∀ (lamG : Fin 3 → ℝ) (phiG : Fin 3 → Fin 3 → ℝ),
        IsLaplacianEigenbasis G w lamG phiG →
        ∀ (H : SimpleGraph (Fin 3)) (w' : Fin 3 → Fin 3 → ℝ),
          ¬IsKSparsifier G w lamG phiG 2 H w') := by
  intro G w T
  have hw : IsPosEdgeWeight G w := isPosEdgeWeight_unitEdgeWeight G
  obtain ⟨lamT, phiT, hBT⟩ := (hw.restrict (le_rfl : T ≤ G)).exists_isLaplacianEigenbasis
    (Fintype.card_fin 3)
  exact ⟨connected_starGraph 0, hw, le_rfl, isTree_starGraph 0,
    ⟨lamT, phiT, hBT, fun _ _ hadj ↦ Or.inl hadj⟩,
    fun _ _ hSp ↦ hSp.ne rfl,
    fun _ _ hBG _ _ ↦ not_isKSparsifier_of_isTree (isTree_starGraph 0) hw hBG le_rfl⟩

end GeneralPrinciple

end Papers.arxiv_2306_06204
