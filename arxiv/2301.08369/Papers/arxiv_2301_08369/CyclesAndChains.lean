module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. -G. Caputo, A. Knippel, "Eigenvectors of
   graph Laplacians: a landscape", arXiv:2301.08369 (v1), https://arxiv.org/abs/2301.08369.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08369.PreservingTransforms
public import PaperLib.Combinatorics.SpectralGraph.CanonicalGraphSpectra
public import PaperLib.Combinatorics.SpectralGraph.HypercubeLaplacian
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-!
# Laplacian Spectra and Soft Nodes of Cycles and Chains

Formalizes Section 3.3 (Cycles, `ck.tex:381-446`) and Section 3.4 (Chains, `ck.tex:449-504`) of
Caputo and Knippel, *Eigenvectors of graph Laplacians: a landscape* (`arXiv:2301.08369v1`).

All definitions and theorems are stated on canonical `Mathlib` and `PaperLib` carriers
(`SimpleGraph.cycleGraph`, `SimpleGraph.pathGraph`, `SimpleGraph.cycleCosVec`,
`SimpleGraph.cycleSinVec`, `SimpleGraph.cycleAltVec`, `SimpleGraph.cycleFourierBasis`,
`SimpleGraph.pathLaplacianEigenvalue`, `SimpleGraph.pathLaplacianBasis`, `IsLapEigenvector`,
`IsSoftNode`, `IsLambdaSoftGraph`) under standard Lean axioms.

## Source correspondence

- `ck.tex:385-409` (`\label{val_cyc}`, `\label{vec_cyc}`):
  `cycleEigenvalue`, `cycleComplexVec`, `lapMatrix_mulVec_cycleComplexVec`,
  `isLapEigenvector_cycleCosVec`, `isLapEigenvector_cycleSinVec`, `isLapEigenvector_cycleAltVec`,
  `isSoftNode_cycleGraph_of_lt_half`, `charpoly_lapMatrix_cycleGraph`,
  `not_isLambdaSoftGraph_cycleGraph_four`.
- `ck.tex:439-445`:
  `IsLapEigenvector.not_both_zero_of_adj_cycleGraph`,
  `IsLapEigenvector.card_filter_eq_zero_le_half_cycleGraph`,
  `exists_lapEigenvector_card_filter_eq_zero_half_iff_of_four_le`,
  `exists_lapEigenvector_card_filter_eq_zero_half_real_iff`.
- `ck.tex:451-465` (`\label{vp_chemin}`, `\label{vec_chemin}`,
  `\label{cos0}`): `chainVec`, `isLapEigenvector_chainVec`, `strictMono_pathLaplacianEigenvalue`,
  `charpoly_lapMatrix_pathGraph`, `isZero_chainVec_iff`, `no_softNode_chainVec_of_eq_two_pow`,
  `not_isSoftNode_pathGraph_of_eq_two_pow`, `exists_softNode_pathGraph_of_not_two_pow`,
  `softNode_pathGraph_prime_iff`, `isZero_chainVec_iff_dvd_gcd`, `isZero_chainVec_iff_of_dvd`.
- `ck.tex:496-503`:
  `pathLaplacianEigenvalue_two_mul_eq_cycleEigenvalue`, `chainVec_endpoint_eq_of_odd`,
  `pathGraph_sup_edge_eq_cycleGraph`, `isLapEigenvector_cycleGraph_chainVec`,
  `shared_chain_cycle_eigenpairs_of_odd`.
-/

public section

open Finset
open scoped Matrix BigOperators Polynomial SimpleGraph

namespace Papers.arxiv_2301_08369

section SpectralBasisHelpers

private lemma charpoly_and_eigenspace_of_orthonormalBasis
    {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    (A : Matrix V V ℝ) (b₀ : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V))
    (μ : ι → ℝ) (heig : ∀ i : ι, A *ᵥ ⇑(b₀ i) = μ i • ⇑(b₀ i)) :
    A.charpoly = ∏ i : ι, (Polynomial.X - Polynomial.C (μ i)) ∧
      (∀ lam : ℝ,
        Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin' A) lam) =
          #(Finset.univ.filter fun i : ι ↦ μ i = lam)) ∧
      (∀ lam : ℝ, ∀ x : V → ℝ, A *ᵥ x = lam • x →
        ∀ i : ι, μ i ≠ lam →
          (b₀.toBasis.map (WithLp.linearEquiv 2 ℝ (V → ℝ))).repr x i = 0) := by
  classical
  let b : Module.Basis ι ℝ (V → ℝ) := b₀.toBasis.map (WithLp.linearEquiv 2 ℝ (V → ℝ))
  have hb_apply : ∀ i : ι, b i = ⇑(b₀ i) := fun _ ↦ rfl
  have htoMat : LinearMap.toMatrix b b (Matrix.toLin' A) = Matrix.diagonal μ := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.toLin'_apply, hb_apply j, heig j,
      ← hb_apply j, map_smul, Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self,
      Finsupp.single_apply, Matrix.diagonal_apply]
    by_cases hij : j = i
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  have hcp : A.charpoly = ∏ i : ι, (Polynomial.X - Polynomial.C (μ i)) := by
    rw [← Matrix.charpoly_toLin' A, ← LinearMap.charpoly_toMatrix (Matrix.toLin' A) b,
      htoMat, Matrix.charpoly_diagonal]
  have hrepr_zero : ∀ lam : ℝ, ∀ x : V → ℝ, A *ᵥ x = lam • x →
      ∀ i : ι, μ i ≠ lam → b.repr x i = 0 := by
    intro lam x hx i hne
    have hlin : Matrix.toLin' A x = lam • x := by simpa [Matrix.toLin'_apply] using hx
    have hAx_repr : b.repr (Matrix.toLin' A x) i = μ i * b.repr x i := by
      calc b.repr (Matrix.toLin' A x) i
          = b.repr (Matrix.toLin' A (∑ j : ι, b.repr x j • b j)) i := by rw [b.sum_repr x]
        _ = ∑ j : ι, b.repr x j * b.repr (Matrix.toLin' A (b j)) i := by
              simp only [map_sum, map_smul, Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul]
        _ = ∑ j : ι, b.repr x j * (Matrix.diagonal μ i j) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [← LinearMap.toMatrix_apply (v₁ := b) (v₂ := b) (Matrix.toLin' A) i j, htoMat]
        _ = μ i * b.repr x i := by simp [Matrix.diagonal_apply, mul_comm]
    have hlam_repr : b.repr (lam • x) i = lam * b.repr x i := by simp
    have heq : μ i * b.repr x i = lam * b.repr x i := by rw [← hAx_repr, hlin, hlam_repr]
    by_contra h0
    exact hne (mul_right_cancel₀ h0 heq)
  have hfin : ∀ lam : ℝ,
      Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin' A) lam) =
        #(Finset.univ.filter fun i : ι ↦ μ i = lam) := by
    intro lam
    have hspan : Module.End.eigenspace (Matrix.toLin' A) lam =
        Submodule.span ℝ (Set.range fun i : {i : ι // μ i = lam} ↦ b i.1) := by
      refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
      · intro x hx
        have hx' : A *ᵥ x = lam • x := by
          simpa [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] using hx
        have hsum : x = ∑ i ∈ Finset.univ.filter (fun i : ι ↦ μ i = lam),
            b.repr x i • b i := by
          calc x = ∑ i : ι, b.repr x i • b i := (b.sum_repr x).symm
            _ = ∑ i ∈ Finset.univ.filter (fun i : ι ↦ μ i = lam), b.repr x i • b i := by
                  have hnot : (∑ i ∈ Finset.univ.filter (fun i : ι ↦ ¬ μ i = lam),
                      b.repr x i • b i) = 0 :=
                    Finset.sum_eq_zero fun i hi ↦ by
                      rw [hrepr_zero lam x hx' i (Finset.mem_filter.mp hi).2, zero_smul]
                  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
                    (fun i : ι ↦ μ i = lam) (fun i ↦ b.repr x i • b i), hnot, add_zero]
        rw [hsum]
        exact Submodule.sum_mem _ fun i hi ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, rfl⟩)
      · rintro _ ⟨i, rfl⟩
        change b i.1 ∈ Module.End.eigenspace (Matrix.toLin' A) lam
        rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, hb_apply, heig i.1, i.2]
    have hli : LinearIndependent ℝ (fun i : {i : ι // μ i = lam} ↦ b i.1) :=
      b.linearIndependent.comp Subtype.val Subtype.val_injective
    rw [hspan, finrank_span_eq_card hli, Fintype.card_subtype]
  exact ⟨hcp, hfin, hrepr_zero⟩

private lemma count_roots_prod_linear {ι : Type*} [Fintype ι] (μ : ι → ℝ) (lam : ℝ) :
    (∏ i : ι, (Polynomial.X - Polynomial.C (μ i))).roots.count lam =
      #(Finset.univ.filter fun i : ι ↦ μ i = lam) := by
  have hprod : (∏ i : ι, (Polynomial.X - Polynomial.C (μ i))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero (μ i)
  rw [Polynomial.roots_prod (fun i ↦ Polynomial.X - Polynomial.C (μ i)) Finset.univ hprod]
  simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton, Finset.card_def, Finset.filter_val]
  have hmap : (Finset.univ.val.map fun i ↦ μ i) = Multiset.map μ Finset.univ.val := rfl
  rw [hmap, Multiset.count_map]
  exact congrArg Multiset.card (Multiset.filter_congr fun _ _ ↦ eq_comm)

private lemma eq_smul_of_unique_eigenvalue
    {V ι : Type*} [Fintype V] [Fintype ι]
    (A : Matrix V V ℝ) (b₀ : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V))
    (μ : ι → ℝ) (heig : ∀ i : ι, A *ᵥ ⇑(b₀ i) = μ i • ⇑(b₀ i))
    {lam : ℝ} {i₀ : ι} (huniq : ∀ i : ι, μ i = lam ↔ i = i₀)
    {x : V → ℝ} (hx : A *ᵥ x = lam • x) :
    ∃ c : ℝ, x = c • ⇑(b₀ i₀) := by
  classical
  let b : Module.Basis ι ℝ (V → ℝ) := b₀.toBasis.map (WithLp.linearEquiv 2 ℝ (V → ℝ))
  have hzero := (charpoly_and_eigenspace_of_orthonormalBasis A b₀ μ heig).2.2 lam x hx
  refine ⟨b.repr x i₀, ?_⟩
  calc x = ∑ i : ι, b.repr x i • b i := (b.sum_repr x).symm
    _ = b.repr x i₀ • b i₀ :=
          Finset.sum_eq_single i₀
            (fun i _ hi ↦ by rw [hzero i (fun h ↦ hi ((huniq i).mp h)), zero_smul])
            (fun hi ↦ absurd (Finset.mem_univ _) hi)
    _ = b.repr x i₀ • ⇑(b₀ i₀) := rfl

end SpectralBasisHelpers

/-! ### Section 3.3: Cycles (`ck.tex:381-446`) -/

section Cycles

/-- Cycle Laplacian eigenvalue `μ_k = 4 sin²(k π / n)` (`\label{val_cyc}`, `ck.tex:385-386`,
0-indexed by `k : ℕ`). -/
noncomputable def cycleEigenvalue (n k : ℕ) : ℝ :=
  4 * Real.sin ((k : ℝ) * Real.pi / (n : ℝ)) ^ 2

theorem cycleEigenvalue_def (n k : ℕ) :
    cycleEigenvalue n k = 4 * Real.sin ((k : ℝ) * Real.pi / (n : ℝ)) ^ 2 := by
  unfold cycleEigenvalue; rfl

@[simp]
theorem cycleEigenvalue_zero (n : ℕ) : cycleEigenvalue n 0 = 0 := by
  simp [cycleEigenvalue_def]

theorem cycleEigenvalue_nonneg (n k : ℕ) : 0 ≤ cycleEigenvalue n k := by
  rw [cycleEigenvalue_def]; positivity

/-- Double-angle identity `cycleEigenvalue n k = 2 - 2 cos(2 π k / n)`. -/
theorem cycleEigenvalue_eq_two_sub_two_cos (n k : ℕ) :
    cycleEigenvalue n k = 2 - 2 * Real.cos (2 * Real.pi * (k : ℝ) / (n : ℝ)) := by
  rw [cycleEigenvalue_def]
  have harg : 2 * Real.pi * (k : ℝ) / (n : ℝ) = 2 * ((k : ℝ) * Real.pi / (n : ℝ)) := by ring
  rw [harg, Real.cos_two_mul', Real.cos_sq']; ring

/-- For even `n > 0`, `cycleEigenvalue n (n / 2) = 4` (`ck.tex:405`, repaired index `μ_{p+1}`). -/
theorem cycleEigenvalue_half {n : ℕ} (hn : 0 < n) (heven : Even n) :
    cycleEigenvalue n (n / 2) = 4 := by
  obtain ⟨p, rfl⟩ := heven
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [cycleEigenvalue_def, show (p + p) / 2 = p by omega]
  have harg : (p : ℝ) * Real.pi / ((p + p : ℕ) : ℝ) = Real.pi / 2 := by
    push_cast; field_simp [hp_ne]; ring
  rw [harg, Real.sin_pi_div_two]; norm_num

/-- Symmetry `cycleEigenvalue n (n - k) = cycleEigenvalue n k` for `k ≤ n`. -/
theorem cycleEigenvalue_symm {n k : ℕ} (hk : k ≤ n) :
    cycleEigenvalue n (n - k) = cycleEigenvalue n k := by
  by_cases hn : n = 0
  · subst hn
    have hk0 : k = 0 := by omega
    subst hk0
    rfl
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [cycleEigenvalue_def, cycleEigenvalue_def, Nat.cast_sub hk]
    have harg : ((n : ℝ) - (k : ℝ)) * Real.pi / (n : ℝ) =
        Real.pi - (k : ℝ) * Real.pi / (n : ℝ) := by field_simp [hn_ne]
    rw [harg, Real.sin_pi_sub]

/-- Strict monotonicity of `cycleEigenvalue n` on `{k : ℕ | 2 * k ≤ n}`. -/
theorem strictMonoOn_cycleEigenvalue (n : ℕ) :
    StrictMonoOn (cycleEigenvalue n) {k : ℕ | 2 * k ≤ n} := by
  intro k₁ hk₁ k₂ hk₂ hlt
  change 2 * k₁ ≤ n at hk₁; change 2 * k₂ ≤ n at hk₂
  have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set θ₁ : ℝ := (k₁ : ℝ) * Real.pi / (n : ℝ)
  set θ₂ : ℝ := (k₂ : ℝ) * Real.pi / (n : ℝ)
  have hθ₁_nn : 0 ≤ θ₁ := by dsimp [θ₁]; positivity
  have hθ₁_lt : θ₁ < θ₂ :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hlt) Real.pi_pos) hn_r
  have hθ₂_le : θ₂ ≤ Real.pi / 2 := by
    dsimp [θ₂]; rw [div_le_div_iff₀ hn_r (by norm_num)]
    have : (2 : ℝ) * (k₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk₂
    nlinarith [Real.pi_pos]
  have hsin₁_nn : 0 ≤ Real.sin θ₁ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ₁_nn (hθ₁_lt.le.trans (by linarith [Real.pi_pos]))
  have hsin_lt : Real.sin θ₁ < Real.sin θ₂ :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) hθ₂_le hθ₁_lt
  have hsq : Real.sin θ₁ ^ 2 < Real.sin θ₂ ^ 2 := by nlinarith
  rw [cycleEigenvalue_def, cycleEigenvalue_def]; exact mul_lt_mul_of_pos_left hsq (by norm_num)

theorem cycleEigenvalue_eq_iff_of_two_mul_le {n k₁ k₂ : ℕ}
    (hk₁ : 2 * k₁ ≤ n) (hk₂ : 2 * k₂ ≤ n) :
    cycleEigenvalue n k₁ = cycleEigenvalue n k₂ ↔ k₁ = k₂ :=
  (strictMonoOn_cycleEigenvalue n).injOn.eq_iff hk₁ hk₂

/-- Complex Fourier eigenvector `v_j^k = exp(i 2 π k j / n)` (`\label{vec_cyc}`,
`ck.tex:387-388`, 0-indexed). -/
noncomputable def cycleComplexVec (n k : ℕ) (j : Fin n) : ℂ :=
  Complex.exp (Complex.I * ((2 * Real.pi * (k : ℝ) * (j.val : ℝ) / (n : ℝ) : ℝ) : ℂ))

theorem cycleComplexVec_def (n k : ℕ) :
    cycleComplexVec n k = fun j : Fin n ↦
      Complex.exp (Complex.I * ((2 * Real.pi * (k : ℝ) * (j.val : ℝ) / (n : ℝ) : ℝ) : ℂ)) := by
  unfold cycleComplexVec; rfl

@[simp]
theorem cycleComplexVec_apply (n k : ℕ) (j : Fin n) :
    cycleComplexVec n k j =
      Complex.exp (Complex.I * ((2 * Real.pi * (k : ℝ) * (j.val : ℝ) / (n : ℝ) : ℝ) : ℂ)) := by
  rw [cycleComplexVec_def]

theorem cycleComplexVec_ne_zero {n : ℕ} [NeZero n] (k : ℕ) : cycleComplexVec n k ≠ 0 := by
  intro h
  have h0 := congr_fun h ⟨0, NeZero.pos n⟩
  simp [cycleComplexVec_apply] at h0

private lemma lapMatrix_mulVec_of_adjMatrix_regular {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : G.IsRegularOfDegree d)
    {x : V → ℝ} {θ : ℝ} (hx : G.adjMatrix ℝ *ᵥ x = θ • x) :
    G.lapMatrix ℝ *ᵥ x = ((d : ℝ) - θ) • x := by
  ext v
  have hv := congr_fun hx v
  have hlap : (G.lapMatrix ℝ *ᵥ x) v = (d : ℝ) * x v - (G.adjMatrix ℝ *ᵥ x) v := by
    simp [SimpleGraph.lapMatrix, Matrix.sub_mulVec, SimpleGraph.degMatrix_mulVec_apply, hd v]
  rw [hlap, hv, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring

private lemma lapMatrix_mulVec_cycleCosVec {n : ℕ} (hn : 3 ≤ n) (k : ℕ) :
    (SimpleGraph.cycleGraph n).lapMatrix ℝ *ᵥ SimpleGraph.cycleCosVec n k =
      cycleEigenvalue n k • SimpleGraph.cycleCosVec n k := by
  rw [cycleEigenvalue_eq_two_sub_two_cos]
  exact lapMatrix_mulVec_of_adjMatrix_regular (SimpleGraph.cycleGraph n)
    (SimpleGraph.isRegularOfDegree_cycleGraph hn) (SimpleGraph.adjMatrix_mulVec_cycleCosVec hn k)

private lemma lapMatrix_mulVec_cycleSinVec {n : ℕ} (hn : 3 ≤ n) (k : ℕ) :
    (SimpleGraph.cycleGraph n).lapMatrix ℝ *ᵥ SimpleGraph.cycleSinVec n k =
      cycleEigenvalue n k • SimpleGraph.cycleSinVec n k := by
  rw [cycleEigenvalue_eq_two_sub_two_cos]
  exact lapMatrix_mulVec_of_adjMatrix_regular (SimpleGraph.cycleGraph n)
    (SimpleGraph.isRegularOfDegree_cycleGraph hn) (SimpleGraph.adjMatrix_mulVec_cycleSinVec hn k)

private lemma lapMatrix_mulVec_cycleAltVec {n : ℕ} (hn : 3 ≤ n) (heven : Even n) :
    (SimpleGraph.cycleGraph n).lapMatrix ℝ *ᵥ SimpleGraph.cycleAltVec n =
      (4 : ℝ) • SimpleGraph.cycleAltVec n := by
  rw [← SimpleGraph.cycleCosVec_half_eq_cycleAltVec (by omega) heven,
    lapMatrix_mulVec_cycleCosVec hn (n / 2), cycleEigenvalue_half (by omega) heven]

/-- Complex Laplacian eigenpair identity on `SimpleGraph.cycleGraph n` (`3 ≤ n`,
`ck.tex:387-388`). -/
theorem lapMatrix_mulVec_cycleComplexVec {n : ℕ} (hn : 3 ≤ n) (k : ℕ) :
    (SimpleGraph.cycleGraph n).lapMatrix ℂ *ᵥ cycleComplexVec n k =
      (cycleEigenvalue n k : ℂ) • cycleComplexVec n k := by
  have hcos := lapMatrix_mulVec_cycleCosVec hn k
  have hsin := lapMatrix_mulVec_cycleSinVec hn k
  have hc : cycleComplexVec n k = fun u : Fin n ↦
      (SimpleGraph.cycleCosVec n k u : ℂ) +
        Complex.I * (SimpleGraph.cycleSinVec n k u : ℂ) := by
    funext u
    rw [cycleComplexVec_apply, mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, SimpleGraph.cycleCosVec_apply, SimpleGraph.cycleSinVec_apply]; ring
  ext j
  rw [hc]
  have hcv := congr_fun hcos j
  have hsv := congr_fun hsin j
  simp only [SimpleGraph.lapMatrix_mulVec_apply', Pi.smul_apply, smul_eq_mul] at hcv hsv ⊢
  calc ∑ u ∈ (SimpleGraph.cycleGraph n).neighborFinset j,
        (((SimpleGraph.cycleCosVec n k j : ℂ) +
            Complex.I * (SimpleGraph.cycleSinVec n k j : ℂ)) -
          ((SimpleGraph.cycleCosVec n k u : ℂ) +
            Complex.I * (SimpleGraph.cycleSinVec n k u : ℂ)))
      = (((∑ u ∈ (SimpleGraph.cycleGraph n).neighborFinset j,
            (SimpleGraph.cycleCosVec n k j - SimpleGraph.cycleCosVec n k u) : ℝ) : ℂ) +
          Complex.I * ((∑ u ∈ (SimpleGraph.cycleGraph n).neighborFinset j,
            (SimpleGraph.cycleSinVec n k j - SimpleGraph.cycleSinVec n k u) : ℝ) : ℂ)) := by
          push_cast; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ((cycleEigenvalue n k * SimpleGraph.cycleCosVec n k j : ℝ) : ℂ) +
          Complex.I * ((cycleEigenvalue n k * SimpleGraph.cycleSinVec n k j : ℝ) : ℂ) := by
          rw [hcv, hsv]
    _ = (cycleEigenvalue n k : ℂ) *
          ((SimpleGraph.cycleCosVec n k j : ℂ) +
            Complex.I * (SimpleGraph.cycleSinVec n k j : ℂ)) := by push_cast; ring

/-- Every cosine mode `SimpleGraph.cycleCosVec n k` is a real Laplacian eigenvector of
`cycleGraph n` (`3 ≤ n`) for `cycleEigenvalue n k` (`ck.tex:392`). -/
theorem isLapEigenvector_cycleCosVec {n : ℕ} (hn : 3 ≤ n) (k : ℕ) :
    IsLapEigenvector (SimpleGraph.cycleGraph n) (cycleEigenvalue n k)
      (SimpleGraph.cycleCosVec n k) := by
  rw [isLapEigenvector_iff]
  refine ⟨fun h0 ↦ ?_, lapMatrix_mulVec_cycleCosVec hn k⟩
  have h := congr_fun h0 ⟨0, by omega⟩
  simp [SimpleGraph.cycleCosVec_apply] at h

/-- Every interior sine mode `SimpleGraph.cycleSinVec n k` (`1 ≤ k`, `2 * k < n`) is a real
Laplacian eigenvector of `cycleGraph n` for `cycleEigenvalue n k` (`ck.tex:391`). -/
theorem isLapEigenvector_cycleSinVec {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k) (hk2 : 2 * k < n) :
    IsLapEigenvector (SimpleGraph.cycleGraph n) (cycleEigenvalue n k)
      (SimpleGraph.cycleSinVec n k) := by
  rw [isLapEigenvector_iff]
  refine ⟨fun h0 ↦ ?_, lapMatrix_mulVec_cycleSinVec hn k⟩
  have hdot := SimpleGraph.dotProduct_cycleSinVec (by omega) hk1 hk2 hk1 hk2
  rw [h0, zero_dotProduct] at hdot
  simp only [↓reduceIte] at hdot
  have : (0 : ℝ) < (n : ℝ) := by positivity
  linarith

/-- For even `n ≥ 3`, `SimpleGraph.cycleAltVec n` is a Laplacian eigenvector for `4`
(`ck.tex:405-407`). -/
theorem isLapEigenvector_cycleAltVec {n : ℕ} (hn : 3 ≤ n) (heven : Even n) :
    IsLapEigenvector (SimpleGraph.cycleGraph n) 4 (SimpleGraph.cycleAltVec n) := by
  rw [isLapEigenvector_iff]
  refine ⟨fun h0 ↦ ?_, lapMatrix_mulVec_cycleAltVec hn heven⟩
  have h := congr_fun h0 ⟨0, by omega⟩
  simp [SimpleGraph.cycleAltVec_apply] at h

/-- For `1 ≤ k` and `2 * k < n`, every vertex of `cycleGraph n` is a soft node for
`cycleEigenvalue n k` (`ck.tex:408-409`). -/
theorem isSoftNode_cycleGraph_of_lt_half {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k) (hk2 : 2 * k < n)
    (v : Fin n) :
    IsSoftNode (SimpleGraph.cycleGraph n) (cycleEigenvalue n k) v := by
  rw [isSoftNode_iff]
  let c₁ : ℝ := SimpleGraph.cycleCosVec n k v
  let c₂ : ℝ := SimpleGraph.cycleSinVec n k v
  let y : Fin n → ℝ := c₁ • SimpleGraph.cycleSinVec n k - c₂ • SimpleGraph.cycleCosVec n k
  have hy_ne : y ≠ 0 := by
    intro hy0
    have hdot_cos : SimpleGraph.cycleCosVec n k ⬝ᵥ y = 0 := by rw [hy0, dotProduct_zero]
    have hdot_sin : SimpleGraph.cycleSinVec n k ⬝ᵥ y = 0 := by rw [hy0, dotProduct_zero]
    have hcc := SimpleGraph.dotProduct_cycleCosVec (n := n) (by omega) hk2.le hk2.le
    have hss := SimpleGraph.dotProduct_cycleSinVec (n := n) (by omega) hk1 hk2 hk1 hk2
    have hcs := SimpleGraph.dotProduct_cycleCosVec_cycleSinVec (n := n) (by omega) k k
    have hsc : SimpleGraph.cycleSinVec n k ⬝ᵥ SimpleGraph.cycleCosVec n k = 0 := by
      rw [dotProduct_comm, hcs]
    have hk_ne : k ≠ 0 := Nat.ne_of_gt hk1
    have h2k_ne : 2 * k ≠ n := Nat.ne_of_lt hk2
    simp only [↓reduceIte, hk_ne, h2k_ne, or_self] at hcc hss
    have h1 : -c₂ * ((n : ℝ) / 2) = 0 := by
      have hdot : SimpleGraph.cycleCosVec n k ⬝ᵥ y =
          c₁ * (SimpleGraph.cycleCosVec n k ⬝ᵥ SimpleGraph.cycleSinVec n k) -
            c₂ * (SimpleGraph.cycleCosVec n k ⬝ᵥ SimpleGraph.cycleCosVec n k) := by
        simp only [y, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      rw [hdot, hcs, hcc, mul_zero, zero_sub] at hdot_cos; linarith
    have h2 : c₁ * ((n : ℝ) / 2) = 0 := by
      have hdot : SimpleGraph.cycleSinVec n k ⬝ᵥ y =
          c₁ * (SimpleGraph.cycleSinVec n k ⬝ᵥ SimpleGraph.cycleSinVec n k) -
            c₂ * (SimpleGraph.cycleSinVec n k ⬝ᵥ SimpleGraph.cycleCosVec n k) := by
        simp only [y, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      rw [hdot, hss, hsc, mul_zero, sub_zero] at hdot_sin; exact hdot_sin
    have hn2_ne : (n : ℝ) / 2 ≠ 0 := by positivity
    have hc2 : c₂ = 0 := neg_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hn2_ne)
    have hc1 : c₁ = 0 := (mul_eq_zero.mp h2).resolve_right hn2_ne
    have hsq := Real.sin_sq_add_cos_sq (2 * Real.pi * (k : ℝ) * (v.val : ℝ) / (n : ℝ))
    have hc1' : Real.cos (2 * Real.pi * (k : ℝ) * (v.val : ℝ) / (n : ℝ)) = 0 := by
      simpa [c₁, SimpleGraph.cycleCosVec_apply] using hc1
    have hc2' : Real.sin (2 * Real.pi * (k : ℝ) * (v.val : ℝ) / (n : ℝ)) = 0 := by
      simpa [c₂, SimpleGraph.cycleSinVec_apply] using hc2
    rw [hc1', hc2'] at hsq; norm_num at hsq
  have hy_eig : (SimpleGraph.cycleGraph n).lapMatrix ℝ *ᵥ y = cycleEigenvalue n k • y := by
    simp only [y, Matrix.mulVec_sub, Matrix.mulVec_smul, lapMatrix_mulVec_cycleSinVec hn,
      lapMatrix_mulVec_cycleCosVec hn]
    ext u; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  refine ⟨y, (isLapEigenvector_iff _).mpr ⟨hy_ne, hy_eig⟩, ?_⟩
  simp only [y, c₁, c₂, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem isLambdaSoftGraph_cycleGraph_of_lt_half {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k)
    (hk2 : 2 * k < n) :
    IsLambdaSoftGraph (SimpleGraph.cycleGraph n) (cycleEigenvalue n k) :=
  (isLambdaSoftGraph_iff_exists_isSoftNode _).mpr
    ⟨⟨0, by omega⟩, isSoftNode_cycleGraph_of_lt_half hn hk1 hk2 ⟨0, by omega⟩⟩

private lemma lapMatrix_mulVec_cycleFourierBasis {n : ℕ} (hn : 3 ≤ n) (k : Fin n) :
    (SimpleGraph.cycleGraph n).lapMatrix ℝ *ᵥ ⇑(SimpleGraph.cycleFourierBasis n k) =
      cycleEigenvalue n (SimpleGraph.cycleFourierFreq n k) •
        ⇑(SimpleGraph.cycleFourierBasis n k) := by
  have hscale : ⇑(SimpleGraph.cycleFourierBasis n k) =
      (if k.val = 0 ∨ 2 * k.val = n then 1 / Real.sqrt (n : ℝ) else Real.sqrt (2 / (n : ℝ))) •
        ⇑(SimpleGraph.cycleFourierVec n k) := by
    rw [SimpleGraph.cycleFourierBasis_apply]; rfl
  rw [hscale, Matrix.mulVec_smul, cycleEigenvalue_eq_two_sub_two_cos,
    lapMatrix_mulVec_of_adjMatrix_regular (SimpleGraph.cycleGraph n)
      (SimpleGraph.isRegularOfDegree_cycleGraph hn)
      (SimpleGraph.adjMatrix_mulVec_cycleFourierVec hn k), Nat.cast_ofNat, smul_comm]

/-- Characteristic polynomial of `(SimpleGraph.cycleGraph n).lapMatrix ℝ` for `3 ≤ n`. -/
theorem charpoly_lapMatrix_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    ((SimpleGraph.cycleGraph n).lapMatrix ℝ).charpoly =
      ∏ k : Fin n,
        (Polynomial.X - Polynomial.C (cycleEigenvalue n (SimpleGraph.cycleFourierFreq n k))) :=
  (charpoly_and_eigenspace_of_orthonormalBasis ((SimpleGraph.cycleGraph n).lapMatrix ℝ)
    (SimpleGraph.cycleFourierBasis n)
    (fun k ↦ cycleEigenvalue n (SimpleGraph.cycleFourierFreq n k))
    (lapMatrix_mulVec_cycleFourierBasis hn)).1

theorem mem_roots_charpoly_lapMatrix_cycleGraph_iff {n : ℕ} (hn : 3 ≤ n) (lam : ℝ) :
    lam ∈ ((SimpleGraph.cycleGraph n).lapMatrix ℝ).charpoly.roots ↔
      ∃ k : ℕ, 2 * k ≤ n ∧ cycleEigenvalue n k = lam := by
  rw [charpoly_lapMatrix_cycleGraph hn, Polynomial.roots_prod _ Finset.univ
    (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _)]
  simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton, Multiset.mem_map,
    Finset.mem_val, Finset.mem_univ, true_and]
  exact ⟨fun ⟨k, hk⟩ ↦
      ⟨SimpleGraph.cycleFourierFreq n k, SimpleGraph.two_mul_cycleFourierFreq_le k, hk⟩,
    fun ⟨k, hk, hlam⟩ ↦
      ⟨⟨k, by omega⟩, by simpa [SimpleGraph.cycleFourierFreq_apply, hk] using hlam⟩⟩

private lemma cycleFourierFreq_eq_zero_iff {n : ℕ} (k : Fin n) :
    SimpleGraph.cycleFourierFreq n k = 0 ↔ k.val = 0 := by
  rw [SimpleGraph.cycleFourierFreq_apply]; have := k.isLt; split_ifs with h <;> omega

private lemma cycleFourierFreq_eq_half_iff {n : ℕ} (heven : Even n) (k : Fin n) :
    SimpleGraph.cycleFourierFreq n k = n / 2 ↔ k.val = n / 2 := by
  rw [SimpleGraph.cycleFourierFreq_apply]; obtain ⟨p, rfl⟩ := heven
  have := k.isLt; split_ifs with h <;> omega

/-- Multiplicity `1` of eigenvalue `0` in `cycleGraph n` (`3 ≤ n`, `ck.tex:397`). -/
theorem finrank_eigenspace_lapMatrix_cycleGraph_zero {n : ℕ} (hn : 3 ≤ n) :
    Module.finrank ℝ
      (Module.End.eigenspace (Matrix.toLin' ((SimpleGraph.cycleGraph n).lapMatrix ℝ)) 0) = 1 := by
  rw [(charpoly_and_eigenspace_of_orthonormalBasis ((SimpleGraph.cycleGraph n).lapMatrix ℝ)
    (SimpleGraph.cycleFourierBasis n) _ (lapMatrix_mulVec_cycleFourierBasis hn)).2.1 0]
  have hfilt : (Finset.univ.filter fun k : Fin n ↦
      cycleEigenvalue n (SimpleGraph.cycleFourierFreq n k) = 0) = {⟨0, by omega⟩} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Fin.ext_iff]
    rw [← cycleEigenvalue_zero n,
      cycleEigenvalue_eq_iff_of_two_mul_le (SimpleGraph.two_mul_cycleFourierFreq_le k) (by omega),
      cycleFourierFreq_eq_zero_iff]
  rw [hfilt, Finset.card_singleton]

theorem count_roots_charpoly_lapMatrix_cycleGraph_zero {n : ℕ} (hn : 3 ≤ n) :
    ((SimpleGraph.cycleGraph n).lapMatrix ℝ).charpoly.roots.count 0 = 1 := by
  rw [charpoly_lapMatrix_cycleGraph hn, count_roots_prod_linear,
    ← (charpoly_and_eigenspace_of_orthonormalBasis ((SimpleGraph.cycleGraph n).lapMatrix ℝ)
      (SimpleGraph.cycleFourierBasis n) _ (lapMatrix_mulVec_cycleFourierBasis hn)).2.1 0]
  exact finrank_eigenspace_lapMatrix_cycleGraph_zero hn

/-- Multiplicity `1` of eigenvalue `4` for even cycles (`3 ≤ n`, `ck.tex:405-406`). -/
theorem finrank_eigenspace_lapMatrix_cycleGraph_four_of_even {n : ℕ} (hn : 3 ≤ n)
    (heven : Even n) :
    Module.finrank ℝ
      (Module.End.eigenspace (Matrix.toLin' ((SimpleGraph.cycleGraph n).lapMatrix ℝ)) 4) = 1 := by
  rw [(charpoly_and_eigenspace_of_orthonormalBasis ((SimpleGraph.cycleGraph n).lapMatrix ℝ)
    (SimpleGraph.cycleFourierBasis n) _ (lapMatrix_mulVec_cycleFourierBasis hn)).2.1 4]
  have h4 : (4 : ℝ) = cycleEigenvalue n (n / 2) := (cycleEigenvalue_half (by omega) heven).symm
  have hfilt : (Finset.univ.filter fun k : Fin n ↦
      cycleEigenvalue n (SimpleGraph.cycleFourierFreq n k) = 4) =
      {⟨n / 2, Nat.div_lt_self (by omega) (by omega)⟩} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Fin.ext_iff]
    rw [h4, cycleEigenvalue_eq_iff_of_two_mul_le (SimpleGraph.two_mul_cycleFourierFreq_le k)
      (Nat.mul_div_le n 2), cycleFourierFreq_eq_half_iff heven]
  rw [hfilt, Finset.card_singleton]

theorem count_roots_charpoly_lapMatrix_cycleGraph_four_of_even {n : ℕ} (hn : 3 ≤ n)
    (heven : Even n) :
    ((SimpleGraph.cycleGraph n).lapMatrix ℝ).charpoly.roots.count 4 = 1 := by
  rw [charpoly_lapMatrix_cycleGraph hn, count_roots_prod_linear,
    ← (charpoly_and_eigenspace_of_orthonormalBasis ((SimpleGraph.cycleGraph n).lapMatrix ℝ)
      (SimpleGraph.cycleFourierBasis n) _ (lapMatrix_mulVec_cycleFourierBasis hn)).2.1 4]
  exact finrank_eigenspace_lapMatrix_cycleGraph_four_of_even hn heven

/-- Multiplicity `2` of interior eigenvalues `cycleEigenvalue n k` (`1 ≤ k`, `2 * k < n`,
`ck.tex:398-403, 408-409`). -/
theorem finrank_eigenspace_lapMatrix_cycleGraph_of_lt_half {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k)
    (hk2 : 2 * k < n) :
    Module.finrank ℝ (Module.End.eigenspace
      (Matrix.toLin' ((SimpleGraph.cycleGraph n).lapMatrix ℝ)) (cycleEigenvalue n k)) = 2 := by
  rw [(charpoly_and_eigenspace_of_orthonormalBasis ((SimpleGraph.cycleGraph n).lapMatrix ℝ)
    (SimpleGraph.cycleFourierBasis n) _ (lapMatrix_mulVec_cycleFourierBasis hn)).2.1 _]
  have hfilt : (Finset.univ.filter fun j : Fin n ↦
      cycleEigenvalue n (SimpleGraph.cycleFourierFreq n j) = cycleEigenvalue n k) =
      {⟨k, by omega⟩, ⟨n - k, by omega⟩} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]
    rw [cycleEigenvalue_eq_iff_of_two_mul_le (SimpleGraph.two_mul_cycleFourierFreq_le j)
      (by omega), SimpleGraph.cycleFourierFreq_apply]
    have hj := j.isLt; split_ifs with h <;> omega
  rw [hfilt, Finset.card_pair]; simp only [ne_eq, Fin.ext_iff]; omega

theorem count_roots_charpoly_lapMatrix_cycleGraph_of_lt_half {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k)
    (hk2 : 2 * k < n) :
    ((SimpleGraph.cycleGraph n).lapMatrix ℝ).charpoly.roots.count (cycleEigenvalue n k) = 2 := by
  rw [charpoly_lapMatrix_cycleGraph hn, count_roots_prod_linear,
    ← (charpoly_and_eigenspace_of_orthonormalBasis ((SimpleGraph.cycleGraph n).lapMatrix ℝ)
      (SimpleGraph.cycleFourierBasis n) _ (lapMatrix_mulVec_cycleFourierBasis hn)).2.1 _]
  exact finrank_eigenspace_lapMatrix_cycleGraph_of_lt_half hn hk1 hk2

/-- For even `n ≥ 3`, `λ = 4` has no soft node on `cycleGraph n` (`ck.tex:405-407`). -/
theorem not_isLambdaSoftGraph_cycleGraph_four {n : ℕ} (hn : 3 ≤ n) (heven : Even n) :
    ¬ IsLambdaSoftGraph (SimpleGraph.cycleGraph n) 4 := by
  rw [isLambdaSoftGraph_iff]
  rintro ⟨x, hx, v, hxv⟩
  let k₀ : Fin n := ⟨n / 2, Nat.div_lt_self (by omega) (by omega)⟩
  have huniq : ∀ k : Fin n,
      cycleEigenvalue n (SimpleGraph.cycleFourierFreq n k) = 4 ↔ k = k₀ := by
    intro k
    rw [← cycleEigenvalue_half (by omega) heven,
      cycleEigenvalue_eq_iff_of_two_mul_le (SimpleGraph.two_mul_cycleFourierFreq_le k)
        (Nat.mul_div_le n 2), cycleFourierFreq_eq_half_iff heven, Fin.ext_iff]
  obtain ⟨c, rfl⟩ := eq_smul_of_unique_eigenvalue ((SimpleGraph.cycleGraph n).lapMatrix ℝ)
    (SimpleGraph.cycleFourierBasis n) _ (lapMatrix_mulVec_cycleFourierBasis hn) huniq hx.mulVec_eq
  have hc0 : c ≠ 0 := fun hc ↦ hx.ne_zero (by simp [hc])
  have hhalf := SimpleGraph.cycleFourierVec_half (by omega) heven
  have hbasis_v : (SimpleGraph.cycleFourierBasis n k₀) v =
      (1 / Real.sqrt (n : ℝ)) * SimpleGraph.cycleAltVec n v := by
    have h1 := SimpleGraph.cycleFourierBasis_apply n k₀
    have hk0 : k₀.val = 0 ∨ 2 * k₀.val = n := by
      right; obtain ⟨p, rfl⟩ := heven; dsimp [k₀]; omega
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk0 h)] at h1
    have h2 : SimpleGraph.cycleFourierBasis n k₀ =
        (1 / Real.sqrt (n : ℝ)) • WithLp.toLp 2 (SimpleGraph.cycleAltVec n) := by
      simpa [k₀, hhalf] using h1
    rw [h2]; rfl
  simp only [Pi.smul_apply, smul_eq_mul, hbasis_v, SimpleGraph.cycleAltVec_apply] at hxv
  have hsqrt_ne : 1 / Real.sqrt (n : ℝ) ≠ 0 := by positivity
  exact (mul_ne_zero hc0 (mul_ne_zero hsqrt_ne (pow_ne_zero _ (by norm_num)))) hxv

theorem not_isSoftNode_cycleGraph_four {n : ℕ} (hn : 3 ≤ n) (heven : Even n) (v : Fin n) :
    ¬ IsSoftNode (SimpleGraph.cycleGraph n) 4 v :=
  fun hv ↦ not_isLambdaSoftGraph_cycleGraph_four hn heven
    ((isLambdaSoftGraph_iff_exists_isSoftNode _).mpr ⟨v, hv⟩)

/-- Erratum witness for `ck.tex:405`: for `n = 2p` with `p ≥ 2`, `μ_p` (`p - 1` in 0-indexed
convention) is strictly less than `4` (e.g. `cycleEigenvalue 4 1 = 2`), whereas `4 = μ_{p+1}`. -/
theorem cycleEigenvalue_half_sub_one_lt_four {p : ℕ} (hp : 2 ≤ p) :
    cycleEigenvalue (2 * p) (p - 1) < 4 := by
  have hlt : cycleEigenvalue (2 * p) (p - 1) < cycleEigenvalue (2 * p) p :=
    strictMonoOn_cycleEigenvalue (2 * p) (by change 2 * (p - 1) ≤ 2 * p; omega)
      (by change 2 * p ≤ 2 * p; omega) (by omega)
  have heq : cycleEigenvalue (2 * p) p = 4 := by
    simpa [show 2 * p / 2 = p by omega] using
      cycleEigenvalue_half (n := 2 * p) (by omega) ⟨p, by omega⟩
  linarith

theorem cycleEigenvalue_four_one_eq_two : cycleEigenvalue 4 1 = 2 := by
  rw [cycleEigenvalue_eq_two_sub_two_cos]
  have harg : 2 * Real.pi * ((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = Real.pi / 2 := by push_cast; ring
  rw [harg, Real.cos_pi_div_two]; ring

private lemma cycleGraph_adj_add_one {n : ℕ} (hn : 3 ≤ n) [NeZero n] (v : Fin n) :
    (SimpleGraph.cycleGraph n).Adj v (v + 1) := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 3 := ⟨n - 3, by omega⟩
  rw [SimpleGraph.cycleGraph_adj]; right; abel

private lemma nsmul_one_fin_val {n : ℕ} (hn : 2 ≤ n) [NeZero n] (t : ℕ) :
    (t • (1 : Fin n)).val = t % n := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h1 : (1 : Fin n).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    rw [add_nsmul, one_nsmul, Fin.val_add, ih, h1, Nat.add_mod, Nat.mod_mod_of_dvd _ (dvd_refl n),
      ← Nat.add_mod]

private lemma cycleGraph_lapEigenvector_rec {n : ℕ} (hn : 3 ≤ n) [NeZero n] {lam : ℝ}
    {x : Fin n → ℝ} (hx : IsLapEigenvector (SimpleGraph.cycleGraph n) lam x) (v : Fin n) :
    x (v - 1) + x (v + 1) = (2 - lam) * x v := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hdeg := hx.degree_mul_sub_sum_eq v
  rw [SimpleGraph.cycleGraph_degree_three_le, SimpleGraph.cycleGraph_neighborFinset,
    Finset.sum_pair (by
      simp only [ne_eq, sub_eq_iff_eq_add, add_assoc v, left_eq_add]
      exact ne_of_beq_false rfl)] at hdeg
  norm_num at hdeg; linarith

/-- Two adjacent vertices in `cycleGraph n` (`3 ≤ n`) cannot both vanish in a Laplacian
eigenvector (`ck.tex:440-443`). -/
theorem IsLapEigenvector.not_both_zero_of_adj_cycleGraph {n : ℕ} (hn : 3 ≤ n) {lam : ℝ}
    {x : Fin n → ℝ} (hx : IsLapEigenvector (SimpleGraph.cycleGraph n) lam x)
    {u v : Fin n} (hadj : (SimpleGraph.cycleGraph n).Adj u v) :
    ¬ (x u = 0 ∧ x v = 0) := by
  rintro ⟨hu, hv⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hmem : v ∈ (SimpleGraph.cycleGraph (m + 3)).neighborFinset u :=
    (SimpleGraph.mem_neighborFinset _ u v).mpr hadj
  rw [SimpleGraph.cycleGraph_neighborFinset] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  have hstep : ∃ w : Fin (m + 3), x w = 0 ∧ x (w + 1) = 0 := by
    rcases hmem with rfl | rfl
    · exact ⟨u - 1, hv, by simpa using hu⟩
    · exact ⟨u, hu, hv⟩
  obtain ⟨w, hw0, hw1⟩ := hstep
  have hchain : ∀ t : ℕ, x (w + t • (1 : Fin (m + 3))) = 0 := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      rcases t with _ | _ | t'
      · simpa using hw0
      · simpa using hw1
      · have hrec := cycleGraph_lapEigenvector_rec hn hx (w + (t' + 1) • (1 : Fin (m + 3)))
        have hsub : w + (t' + 1) • (1 : Fin (m + 3)) - 1 = w + t' • (1 : Fin (m + 3)) := by
          rw [add_nsmul, one_nsmul]; abel
        have hadd : w + (t' + 1) • (1 : Fin (m + 3)) + 1 =
            w + (t' + 2) • (1 : Fin (m + 3)) := by
          symm
          calc w + (t' + 2) • (1 : Fin (m + 3))
              = w + ((t' + 1) + 1) • (1 : Fin (m + 3)) := rfl
            _ = w + (t' + 1) • (1 : Fin (m + 3)) + 1 := by
                  rw [add_nsmul, one_nsmul, add_assoc]
        rw [hsub, hadd, ih t' (by omega), ih (t' + 1) (by omega), mul_zero, zero_add] at hrec
        exact hrec
  apply hx.ne_zero; funext z
  have hz : w + (z - w).val • (1 : Fin (m + 3)) = z := by
    have hval : ((z - w).val • (1 : Fin (m + 3))).val = (z - w).val := by
      rw [nsmul_one_fin_val (by omega), Nat.mod_eq_of_lt (z - w).isLt]
    have heq : (z - w).val • (1 : Fin (m + 3)) = z - w := Fin.ext hval
    rw [heq]; abel
  rw [← hz]; exact hchain (z - w).val

/-- Any Laplacian eigenvector of `cycleGraph n` (`3 ≤ n`) has at most `n / 2` zero entries
(`ck.tex:439-445`). -/
theorem IsLapEigenvector.card_filter_eq_zero_le_half_cycleGraph {n : ℕ} (hn : 3 ≤ n)
    {lam : ℝ} {x : Fin n → ℝ} (hx : IsLapEigenvector (SimpleGraph.cycleGraph n) lam x) :
    #{v : Fin n | x v = 0} ≤ n / 2 := by
  have : NeZero n := ⟨by omega⟩
  let S : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦ x v = 0
  let f : Fin n → Fin n := fun v ↦ v + 1
  have hdisj : Disjoint S (S.image f) := by
    rw [Finset.disjoint_left]; intro w hwS hwT
    rcases Finset.mem_image.mp hwT with ⟨v, hvS, rfl⟩
    exact hx.not_both_zero_of_adj_cycleGraph hn (cycleGraph_adj_add_one hn v)
      ⟨(Finset.mem_filter.mp hvS).2, (Finset.mem_filter.mp hwS).2⟩
  have hcard : (S ∪ S.image f).card = 2 * S.card := by
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (add_left_injective 1), two_mul]
  have hle : (S ∪ S.image f).card ≤ n :=
    (Finset.card_le_card (Finset.subset_univ _)).trans_eq (Finset.card_fin n)
  change S.card ≤ n / 2; omega

/-- When `4 ∣ n` (`3 ≤ n`), `SimpleGraph.cycleSinVec n (n / 4)` is a Laplacian eigenvector of
`cycleGraph n` reaching `n / 2` zeros (`ck.tex:445`). -/
theorem exists_lapEigenvector_card_filter_eq_zero_half_of_four_dvd {n : ℕ} (hn : 3 ≤ n)
    (hdvd : 4 ∣ n) :
    ∃ lam : ℝ, ∃ x : Fin n → ℝ,
      IsLapEigenvector (SimpleGraph.cycleGraph n) lam x ∧ #{v : Fin n | x v = 0} = n / 2 := by
  obtain ⟨q, rfl⟩ := hdvd
  have hq : 1 ≤ q := by omega
  let x := SimpleGraph.cycleSinVec (4 * q) q
  refine ⟨cycleEigenvalue (4 * q) q, x, isLapEigenvector_cycleSinVec (by omega) hq (by omega), ?_⟩
  have hzero_iff : ∀ v : Fin (4 * q), x v = 0 ↔ Even v.val := by
    intro v
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have harg : 2 * Real.pi * (q : ℝ) * (v.val : ℝ) / ((4 * q : ℕ) : ℝ) =
        (v.val : ℝ) * Real.pi / 2 := by push_cast; field_simp [hq_ne]; ring
    simp only [x, SimpleGraph.cycleSinVec_apply, harg, Real.sin_eq_zero_iff]
    constructor
    · rintro ⟨m, hm⟩
      have hv_eq : (v.val : ℝ) = (2 * m : ℤ) := by
        have hpi := Real.pi_ne_zero
        have hmul := congrArg (· * 2 / Real.pi) hm
        push_cast
        linarith [show (m : ℝ) * Real.pi * 2 / Real.pi = 2 * (m : ℝ) by field_simp [hpi],
          show (v.val : ℝ) * Real.pi / 2 * 2 / Real.pi = (v.val : ℝ) by field_simp [hpi]]
      have hv_z : (v.val : ℤ) = 2 * m := by exact_mod_cast hv_eq
      exact ⟨m.toNat, by omega⟩
    · rintro ⟨r, hr⟩; refine ⟨r, ?_⟩; rw [hr]; push_cast; ring
  let emb : Fin (2 * q) ↪ Fin (4 * q) :=
    ⟨fun r ↦ ⟨2 * r.val, by have := r.isLt; omega⟩,
      fun a b h ↦ Fin.ext (by have h' := congrArg Fin.val h; dsimp at h'; omega)⟩
  have hfilt : (Finset.univ.filter fun v : Fin (4 * q) ↦ x v = 0) =
      (Finset.univ : Finset (Fin (2 * q))).map emb := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hzero_iff, Finset.mem_map,
      Fin.ext_iff]
    exact ⟨fun ⟨r, hr⟩ ↦ ⟨⟨r, by have := v.isLt; omega⟩, by change 2 * r = v.val; omega⟩,
      fun ⟨r, hr⟩ ↦ ⟨r.val, by change 2 * r.val = v.val at hr; omega⟩⟩
  rw [hfilt, Finset.card_map, Finset.card_fin]
  omega

private lemma even_half_of_card_filter_eq_zero_half_of_even {n : ℕ} (hn : 4 ≤ n) (heven : Even n)
    {lam : ℝ} {x : Fin n → ℝ} (hx : IsLapEigenvector (SimpleGraph.cycleGraph n) lam x)
    (hcard : #{v : Fin n | x v = 0} = n / 2) :
    4 ∣ n := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨m, hm_eq⟩ : ∃ m, n = 2 * m := by obtain ⟨r, rfl⟩ := heven; exact ⟨r, by omega⟩
  have hm : 2 ≤ m := by omega
  let S : Finset (Fin n) := Finset.univ.filter fun v ↦ x v = 0
  let f : Fin n → Fin n := fun v ↦ v + 1
  have hdisj : Disjoint S (S.image f) := by
    rw [Finset.disjoint_left]; intro w hwS hwT
    rcases Finset.mem_image.mp hwT with ⟨v, hvS, rfl⟩
    exact hx.not_both_zero_of_adj_cycleGraph (by omega) (cycleGraph_adj_add_one (by omega) v)
      ⟨(Finset.mem_filter.mp hvS).2, (Finset.mem_filter.mp hwS).2⟩
  have hcard_union : (S ∪ S.image f).card = n := by
    have hS : S.card = m := by change #{v : Fin n | x v = 0} = m; omega
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (add_left_injective 1), hS]; omega
  have huniv : S ∪ S.image f = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [hcard_union, Fintype.card_fin])
  have hstep2 : ∀ v ∈ S, v + 1 + 1 ∈ S := by
    intro v hv
    rcases Finset.mem_union.mp (huniv ▸ Finset.mem_univ (v + 1 + 1)) with hS2 | hT2
    · exact hS2
    · rcases Finset.mem_image.mp hT2 with ⟨u, huS, hu_eq⟩
      have huv : u = v + 1 := by dsimp [f] at hu_eq; exact add_right_cancel hu_eq
      exact absurd ⟨(Finset.mem_filter.mp hv).2, huv ▸ (Finset.mem_filter.mp huS).2⟩
        (hx.not_both_zero_of_adj_cycleGraph (by omega) (cycleGraph_adj_add_one (by omega) v))
  have hS_ne : S.Nonempty := by rw [← Finset.card_pos]; change 0 < #{v : Fin n | x v = 0}; omega
  obtain ⟨v₀, hv₀⟩ := hS_ne
  let u : ℕ → Fin n := fun j ↦ v₀ + (2 * j) • (1 : Fin n)
  let w : ℕ → Fin n := fun j ↦ v₀ + (2 * j + 1) • (1 : Fin n)
  have hu_mem : ∀ j : ℕ, u j ∈ S := by
    intro j
    induction j with
    | zero => simpa [u] using hv₀
    | succ j ih =>
      have hu_eq : u (j + 1) = u j + 1 + 1 := by
        dsimp [u]
        rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega, add_nsmul, add_nsmul, one_nsmul]
        abel
      rw [hu_eq]; exact hstep2 (u j) ih
  have hx_w : ∀ j : ℕ, x (w j) = (-1 : ℝ) ^ j * x (w 0) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hrec := cycleGraph_lapEigenvector_rec (by omega) hx (u (j + 1))
      have hx_u : x (u (j + 1)) = 0 := (Finset.mem_filter.mp (hu_mem (j + 1))).2
      have hsub : u (j + 1) - 1 = w j := by
        dsimp [u, w]; rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega, add_nsmul, one_nsmul,
          ← add_assoc, add_sub_cancel_right]
      have hadd : u (j + 1) + 1 = w (j + 1) := by
        dsimp [u, w]; rw [add_nsmul, one_nsmul, add_assoc]
      rw [hsub, hadd, hx_u, mul_zero, ih] at hrec
      rw [pow_succ']
      linarith
  have hw_wrap : x (w (m - 1)) + x (w 0) = 0 := by
    have hrec := cycleGraph_lapEigenvector_rec (by omega) hx (u 0)
    have hx_u : x (u 0) = 0 := (Finset.mem_filter.mp (hu_mem 0)).2
    have hsub : u 0 - 1 = w (m - 1) := by
      dsimp [u, w]
      have hn0 : n • (1 : Fin n) = 0 :=
        Fin.ext (by rw [nsmul_one_fin_val (by omega), Nat.mod_self]; rfl)
      have h2m : (2 * (m - 1) + 1 + 1) • (1 : Fin n) = 0 := by
        rw [show 2 * (m - 1) + 1 + 1 = n by omega, hn0]
      simp only [zero_nsmul, add_zero]
      calc v₀ - 1 = v₀ + (2 * (m - 1) + 1 + 1) • (1 : Fin n) - 1 := by rw [h2m, add_zero]
        _ = v₀ + (2 * (m - 1) + 1) • (1 : Fin n) + 1 - 1 := by
              rw [add_nsmul, one_nsmul, add_assoc]
        _ = v₀ + (2 * (m - 1) + 1) • (1 : Fin n) := add_sub_cancel_right _ _
    have hadd : u 0 + 1 = w 0 := by dsimp [u, w]; simp
    rw [hsub, hadd, hx_u, mul_zero] at hrec; exact hrec
  rw [hx_w (m - 1)] at hw_wrap
  have hw0_ne : x (w 0) ≠ 0 := fun hw0 ↦
    hx.not_both_zero_of_adj_cycleGraph (by omega)
      (by simpa [w] using cycleGraph_adj_add_one (by omega) v₀)
      ⟨(Finset.mem_filter.mp hv₀).2, hw0⟩
  have hpow : (-1 : ℝ) ^ (m - 1) = -1 := by
    have hmul : ((-1 : ℝ) ^ (m - 1) + 1) * x (w 0) = 0 := by linarith
    linarith [(mul_eq_zero.mp hmul).resolve_right hw0_ne]
  have hodd : Odd (m - 1) := by
    by_contra hev
    rw [Nat.not_odd_iff_even] at hev; rw [hev.neg_one_pow] at hpow; norm_num at hpow
  obtain ⟨t, ht⟩ := hodd
  exact ⟨t + 1, by omega⟩

private lemma false_of_card_filter_eq_zero_half_of_odd {n : ℕ} (hn : 4 ≤ n) (hodd : Odd n)
    {lam : ℝ} {x : Fin n → ℝ} (hx : IsLapEigenvector (SimpleGraph.cycleGraph n) lam x)
    (hcard : #{v : Fin n | x v = 0} = n / 2) :
    False := by
  obtain ⟨m, rfl⟩ := hodd
  have hm : 2 ≤ m := by omega
  let S : Finset (Fin (2 * m + 1)) := Finset.univ.filter fun v ↦ x v = 0
  let f : Fin (2 * m + 1) → Fin (2 * m + 1) := fun v ↦ v + 1
  have hdisj : Disjoint S (S.image f) := by
    rw [Finset.disjoint_left]; intro w hwS hwT
    rcases Finset.mem_image.mp hwT with ⟨v, hvS, rfl⟩
    exact hx.not_both_zero_of_adj_cycleGraph (by omega) (cycleGraph_adj_add_one (by omega) v)
      ⟨(Finset.mem_filter.mp hvS).2, (Finset.mem_filter.mp hwS).2⟩
  have hS_card : S.card = m := by change #{v : Fin (2 * m + 1) | x v = 0} = m; omega
  have hcard_union : (S ∪ S.image f).card = 2 * m := by
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (add_left_injective 1), hS_card]; omega
  have hcomp_card : (Finset.univ \ (S ∪ S.image f)).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin, hcard_union]; omega
  obtain ⟨w₀, hw₀_eq⟩ := Finset.card_eq_one.mp hcomp_card
  have hw₀_iff : ∀ z : Fin (2 * m + 1), z ∉ S ∪ S.image f ↔ z = w₀ := fun z ↦ by
    rw [← Finset.mem_singleton, ← hw₀_eq, Finset.mem_sdiff]; simp
  have hw₀_notS : w₀ ∉ S := fun h ↦ (hw₀_iff w₀).mpr rfl (Finset.mem_union_left _ h)
  have hw₀_notT : w₀ ∉ S.image f := fun h ↦ (hw₀_iff w₀).mpr rfl (Finset.mem_union_right _ h)
  have hw₀_sub1_notS : w₀ - 1 ∉ S := fun h ↦
    hw₀_notT (Finset.mem_image.mpr ⟨w₀ - 1, h, by simp [f]⟩)
  have hw₀_add1_ne : w₀ + 1 ≠ w₀ := fun h ↦ by
    have h1 : (1 : Fin (2 * m + 1)) = 0 := by
      calc (1 : Fin (2 * m + 1)) = (w₀ + 1) - w₀ := by abel
        _ = 0 := by rw [h, sub_self]
    simp [Fin.ext_iff] at h1
    omega
  have hw₀_add1_inS : w₀ + 1 ∈ S := by
    by_contra hnot
    have hnotT : w₀ + 1 ∉ S.image f := fun hT ↦ by
      rcases Finset.mem_image.mp hT with ⟨v, hvS, hv_eq⟩
      exact hw₀_notS ((add_right_cancel hv_eq : v = w₀) ▸ hvS)
    exact hw₀_add1_ne
      ((hw₀_iff (w₀ + 1)).mp (Finset.mem_union.not.mpr (not_or.mpr ⟨hnot, hnotT⟩)))
  have hw₀_add2_notS : w₀ + 1 + 1 ∉ S := fun h2 ↦
    hx.not_both_zero_of_adj_cycleGraph (by omega) (cycleGraph_adj_add_one (by omega) (w₀ + 1))
      ⟨(Finset.mem_filter.mp hw₀_add1_inS).2, (Finset.mem_filter.mp h2).2⟩
  have hw₀_add3_ne : w₀ + 1 + 1 + 1 ≠ w₀ := fun h ↦ by
    have h3 : (1 : Fin (2 * m + 1)) + 1 + 1 = 0 := by
      calc (1 : Fin (2 * m + 1)) + 1 + 1 = (w₀ + 1 + 1 + 1) - w₀ := by abel
        _ = 0 := by rw [h, sub_self]
    have h1val : (1 : Fin (2 * m + 1)).val = 1 := by
      rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    have hval := congrArg Fin.val h3
    rw [Fin.val_add, Fin.val_add, h1val, Fin.val_zero,
      Nat.mod_eq_of_lt (by omega : 1 + 1 < 2 * m + 1),
      Nat.mod_eq_of_lt (by omega : 1 + 1 + 1 < 2 * m + 1)] at hval
    omega
  have hw₀_add3_inS : w₀ + 1 + 1 + 1 ∈ S := by
    by_contra hnot
    have hnotT : w₀ + 1 + 1 + 1 ∉ S.image f := fun hT ↦ by
      rcases Finset.mem_image.mp hT with ⟨v, hvS, hv_eq⟩
      exact hw₀_add2_notS ((add_right_cancel hv_eq : v = w₀ + 1 + 1) ▸ hvS)
    exact hw₀_add3_ne
      ((hw₀_iff _).mp (Finset.mem_union.not.mpr (not_or.mpr ⟨hnot, hnotT⟩)))
  have hrec2 := cycleGraph_lapEigenvector_rec (by omega) hx (w₀ + 1 + 1)
  rw [add_sub_cancel_right, (Finset.mem_filter.mp hw₀_add1_inS).2,
    (Finset.mem_filter.mp hw₀_add3_inS).2, zero_add] at hrec2
  have hx2_ne : x (w₀ + 1 + 1) ≠ 0 :=
    fun h ↦ hw₀_add2_notS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have h2lam : 2 - lam = 0 := (mul_eq_zero.mp hrec2.symm).resolve_right hx2_ne
  have hrec0 := cycleGraph_lapEigenvector_rec (by omega) hx w₀
  rw [h2lam, zero_mul, (Finset.mem_filter.mp hw₀_add1_inS).2, add_zero] at hrec0
  exact hw₀_sub1_notS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrec0⟩)

/-- Repaired reachability of the zero-count bound (`ck.tex:445`) for `4 ≤ n`:
a Laplacian eigenvector of `cycleGraph n` reaches `n / 2` zeros iff `4 ∣ n`. -/
theorem exists_lapEigenvector_card_filter_eq_zero_half_iff_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    (∃ lam : ℝ, ∃ x : Fin n → ℝ,
      IsLapEigenvector (SimpleGraph.cycleGraph n) lam x ∧ #{v : Fin n | x v = 0} = n / 2) ↔
      4 ∣ n := by
  constructor
  · rintro ⟨lam, x, hx, hcard⟩
    rcases Nat.even_or_odd n with hev | hodd
    · exact even_half_of_card_filter_eq_zero_half_of_even hn hev hx hcard
    · exact absurd (false_of_card_filter_eq_zero_half_of_odd hn hodd hx hcard) id
  · exact exists_lapEigenvector_card_filter_eq_zero_half_of_four_dvd (by omega)

/-- Repaired reachability for even cycles (`3 ≤ n`, `Even n`, `ck.tex:445`). -/
theorem exists_lapEigenvector_card_filter_eq_zero_half_iff_of_even {n : ℕ} (hn : 3 ≤ n)
    (heven : Even n) :
    (∃ lam : ℝ, ∃ x : Fin n → ℝ,
      IsLapEigenvector (SimpleGraph.cycleGraph n) lam x ∧ #{v : Fin n | x v = 0} = n / 2) ↔
      4 ∣ n :=
  exists_lapEigenvector_card_filter_eq_zero_half_iff_of_four_le (by obtain ⟨m, rfl⟩ := heven; omega)

/-- Real-division reachability for all `3 ≤ n` (`ck.tex:445`): `(#{v | x v = 0} : ℝ) = n / 2`
is reached by a Laplacian eigenvector of `cycleGraph n` iff `4 ∣ n`. -/
theorem exists_lapEigenvector_card_filter_eq_zero_half_real_iff {n : ℕ} (hn : 3 ≤ n) :
    (∃ lam : ℝ, ∃ x : Fin n → ℝ,
      IsLapEigenvector (SimpleGraph.cycleGraph n) lam x ∧
        (#{v : Fin n | x v = 0} : ℝ) = (n : ℝ) / 2) ↔ 4 ∣ n := by
  constructor
  · rintro ⟨lam, x, hx, hcard⟩
    have heq2 : 2 * #{v : Fin n | x v = 0} = n := by
      have hcast : ((2 * #{v : Fin n | x v = 0} : ℕ) : ℝ) = (n : ℝ) := by push_cast; linarith
      exact Nat.cast_injective hcast
    have hn4 : 4 ≤ n := by
      by_contra hlt
      have hn3 : n = 3 := by omega
      subst hn3; have hle := hx.card_filter_eq_zero_le_half_cycleGraph le_rfl; omega
    exact (exists_lapEigenvector_card_filter_eq_zero_half_iff_of_four_le hn4).mp
      ⟨lam, x, hx, by omega⟩
  · intro hdvd
    obtain ⟨lam, x, hx, hcard⟩ := exists_lapEigenvector_card_filter_eq_zero_half_of_four_dvd hn hdvd
    obtain ⟨q, rfl⟩ := hdvd
    have hcard' : #{v : Fin (4 * q) | x v = 0} = 2 * q := by
      simpa [show 4 * q / 2 = 2 * q by omega] using hcard
    exact ⟨lam, x, hx, by rw [hcard']; push_cast; ring⟩

/-- Refutation on `C_6` (`n = 6`, `ck.tex:445`): no Laplacian eigenvector of `cycleGraph 6`
has `3` zeros. -/
theorem not_exists_lapEigenvector_cycleGraph_six_three_zeros :
    ¬ ∃ lam : ℝ, ∃ x : Fin 6 → ℝ,
      IsLapEigenvector (SimpleGraph.cycleGraph 6) lam x ∧ #{v : Fin 6 | x v = 0} = 3 := by
  rw [show (3 : ℕ) = 6 / 2 by norm_num,
    exists_lapEigenvector_card_filter_eq_zero_half_iff_of_four_le (by omega)]
  decide

/-- Witness on `C_3` (`n = 3`) showing why `4 ≤ n` (or `Even n` or real `(n : ℝ) / 2`) is needed
under integer division `3 / 2 = 1`: `cycleSinVec 3 1` vanishes at `v = 0`. -/
theorem exists_lapEigenvector_cycleGraph_three_one_zero :
    ∃ lam : ℝ, ∃ x : Fin 3 → ℝ,
      IsLapEigenvector (SimpleGraph.cycleGraph 3) lam x ∧ #{v : Fin 3 | x v = 0} = 3 / 2 := by
  refine ⟨cycleEigenvalue 3 1, SimpleGraph.cycleSinVec 3 1,
    isLapEigenvector_cycleSinVec le_rfl le_rfl (by omega), ?_⟩
  have hfilt : (Finset.univ.filter fun v : Fin 3 ↦ SimpleGraph.cycleSinVec 3 1 v = 0) = {0} := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    fin_cases v
    · simp [SimpleGraph.cycleSinVec_apply]
    · simp only [SimpleGraph.cycleSinVec_apply, Nat.cast_one, mul_one]
      have hpos : 0 < Real.sin (2 * Real.pi * 1 / 3) :=
        Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
      exact ⟨fun h ↦ absurd (by simpa using h) hpos.ne', fun h ↦ by cases h⟩
    · simp only [SimpleGraph.cycleSinVec_apply, Nat.cast_ofNat]
      have hpos : 0 < Real.sin (2 * Real.pi / 3) :=
        Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
      have hne : Real.sin (2 * Real.pi * ((1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) ≠ 0 := by
        have : 2 * Real.pi * ((1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) =
            2 * Real.pi - 2 * Real.pi / 3 := by push_cast; ring
        rw [this, Real.sin_two_pi_sub]; linarith
      exact ⟨fun h ↦ absurd (by simpa using h) hne, fun h ↦ by cases h⟩
  rw [hfilt, Finset.card_singleton]

end Cycles

/-! ### Section 3.4: Chains (`ck.tex:449-504`) -/

section Chains

/-- Unnormalized DCT-II chain eigenvector `v_j^k = cos(π k (j + 1/2) / n)` (`\label{vec_chemin}`,
`ck.tex:456-457`, 0-indexed by `k j : Fin n`). -/
noncomputable def chainVec (n : ℕ) (k j : Fin n) : ℝ :=
  Real.cos (Real.pi * (k.val : ℝ) * ((j.val : ℝ) + 1 / 2) / (n : ℝ))

theorem chainVec_def (n : ℕ) (k : Fin n) :
    chainVec n k = fun j : Fin n ↦
      Real.cos (Real.pi * (k.val : ℝ) * ((j.val : ℝ) + 1 / 2) / (n : ℝ)) := by
  unfold chainVec; rfl

@[simp]
theorem chainVec_apply (n : ℕ) (k j : Fin n) :
    chainVec n k j = Real.cos (Real.pi * (k.val : ℝ) * ((j.val : ℝ) + 1 / 2) / (n : ℝ)) := by
  rw [chainVec_def]

theorem chainVec_zero (n : ℕ) [NeZero n] (j : Fin n) : chainVec n 0 j = 1 := by
  simp [chainVec_apply]

/-- Relation between `chainVec n k` and `SimpleGraph.pathLaplacianBasis n k`. -/
theorem chainVec_eq_smul_pathLaplacianBasis {n : ℕ} (hn : 1 ≤ n) (k : Fin n) :
    chainVec n k =
      (if k.val = 0 then Real.sqrt (n : ℝ) else Real.sqrt ((n : ℝ) / 2)) •
        ⇑(SimpleGraph.pathLaplacianBasis n k) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  ext j
  rw [Pi.smul_apply, smul_eq_mul, SimpleGraph.pathLaplacianBasis_apply, chainVec_apply]
  by_cases hk : k.val = 0
  · simp only [hk, ↓reduceIte, Nat.cast_zero, mul_zero, zero_mul, zero_div, Real.cos_zero,
      mul_one_div, div_self (Real.sqrt_ne_zero'.mpr hn_pos)]
  · simp only [hk, ↓reduceIte]
    have harg : Real.pi * (k.val : ℝ) * ((j.val : ℝ) + 1 / 2) / (n : ℝ) =
        Real.pi * (k.val : ℝ) * (2 * (j.val : ℝ) + 1) / (2 * (n : ℝ)) := by ring
    rw [harg, ← mul_assoc, ← Real.sqrt_mul (by positivity)]
    have hmul : (n : ℝ) / 2 * (2 / (n : ℝ)) = 1 := by field_simp [hn_pos.ne']
    rw [hmul, Real.sqrt_one, one_mul]

/-- Matrix-vector eigenvalue equation for `chainVec n k` on `pathGraph n` (`1 ≤ n`). -/
theorem lapMatrix_mulVec_chainVec {n : ℕ} (hn : 1 ≤ n) (k : Fin n) :
    (SimpleGraph.pathGraph n).lapMatrix ℝ *ᵥ chainVec n k =
      SimpleGraph.pathLaplacianEigenvalue n k.val • chainVec n k := by
  rw [chainVec_eq_smul_pathLaplacianBasis hn k, Matrix.mulVec_smul,
    SimpleGraph.lapMatrix_mulVec_pathLaplacianBasis, smul_comm]

/-- Every `chainVec n k` (`1 ≤ n`) is a Laplacian eigenvector of `SimpleGraph.pathGraph n`
for `SimpleGraph.pathLaplacianEigenvalue n k.val` (`ck.tex:453-457`). -/
theorem isLapEigenvector_chainVec {n : ℕ} (hn : 1 ≤ n) (k : Fin n) :
    IsLapEigenvector (SimpleGraph.pathGraph n) (SimpleGraph.pathLaplacianEigenvalue n k.val)
      (chainVec n k) := by
  rw [isLapEigenvector_iff]
  refine ⟨fun h0 ↦ ?_, lapMatrix_mulVec_chainVec hn k⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hc_ne : (if k.val = 0 then Real.sqrt (n : ℝ) else Real.sqrt ((n : ℝ) / 2)) ≠ 0 := by
    split_ifs <;> positivity
  have hzero : (SimpleGraph.pathLaplacianBasis n k : EuclideanSpace ℝ (Fin n)) = 0 := by
    ext j
    have hj := congr_fun h0 j
    rw [chainVec_eq_smul_pathLaplacianBasis hn k, Pi.smul_apply, smul_eq_mul] at hj
    exact (mul_eq_zero.mp hj).resolve_left hc_ne
  exact (SimpleGraph.pathLaplacianBasis n).orthonormal.ne_zero k hzero

/-- Path Laplacian eigenvalues are strictly increasing on `Fin n` (`ck.tex:451`). -/
theorem strictMono_pathLaplacianEigenvalue (n : ℕ) :
    StrictMono (fun k : Fin n ↦ SimpleGraph.pathLaplacianEigenvalue n k.val) := by
  intro k₁ k₂ hlt
  have h1lt := k₁.isLt; have h2lt := k₂.isLt
  have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set θ₁ : ℝ := Real.pi * (k₁.val : ℝ) / (2 * (n : ℝ))
  set θ₂ : ℝ := Real.pi * (k₂.val : ℝ) / (2 * (n : ℝ))
  have hθ₁_nn : 0 ≤ θ₁ := by dsimp [θ₁]; positivity
  have hθ₁_lt : θ₁ < θ₂ := div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hlt) Real.pi_pos) (by positivity)
  have hθ₂_le : θ₂ ≤ Real.pi / 2 := by
    dsimp [θ₂]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hk₂_le : (k₂.val : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr h2lt.le
    nlinarith [Real.pi_pos]
  have hsin₁_nn : 0 ≤ Real.sin θ₁ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ₁_nn (hθ₁_lt.le.trans (by linarith [Real.pi_pos]))
  have hsin_lt : Real.sin θ₁ < Real.sin θ₂ :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) hθ₂_le hθ₁_lt
  have hsq : Real.sin θ₁ ^ 2 < Real.sin θ₂ ^ 2 := by nlinarith
  dsimp only; rw [SimpleGraph.pathLaplacianEigenvalue_def, SimpleGraph.pathLaplacianEigenvalue_def]
  exact mul_lt_mul_of_pos_left hsq (by norm_num)

/-- Characteristic polynomial of `(SimpleGraph.pathGraph n).lapMatrix ℝ`. -/
theorem charpoly_lapMatrix_pathGraph (n : ℕ) :
    ((SimpleGraph.pathGraph n).lapMatrix ℝ).charpoly =
      ∏ k : Fin n, (Polynomial.X - Polynomial.C (SimpleGraph.pathLaplacianEigenvalue n k.val)) := by
  by_cases hn : n = 0
  · subst hn; simp [Matrix.charpoly_isEmpty]
  · exact (charpoly_and_eigenspace_of_orthonormalBasis ((SimpleGraph.pathGraph n).lapMatrix ℝ)
      (SimpleGraph.pathLaplacianBasis n)
      (fun k ↦ SimpleGraph.pathLaplacianEigenvalue n k.val)
      (SimpleGraph.lapMatrix_mulVec_pathLaplacianBasis n)).1

theorem mem_roots_charpoly_lapMatrix_pathGraph_iff (n : ℕ) (lam : ℝ) :
    lam ∈ ((SimpleGraph.pathGraph n).lapMatrix ℝ).charpoly.roots ↔
      ∃ k : Fin n, SimpleGraph.pathLaplacianEigenvalue n k.val = lam := by
  rw [charpoly_lapMatrix_pathGraph n, Polynomial.roots_prod _ Finset.univ
    (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _)]
  simp

/-- Every path Laplacian eigenvalue has algebraic multiplicity `1` (`ck.tex:451`). -/
theorem count_roots_charpoly_lapMatrix_pathGraph {n : ℕ} (k : Fin n) :
    ((SimpleGraph.pathGraph n).lapMatrix ℝ).charpoly.roots.count
      (SimpleGraph.pathLaplacianEigenvalue n k.val) = 1 := by
  rw [charpoly_lapMatrix_pathGraph n, count_roots_prod_linear]
  have hfilt : (Finset.univ.filter fun j : Fin n ↦
      SimpleGraph.pathLaplacianEigenvalue n j.val =
        SimpleGraph.pathLaplacianEigenvalue n k.val) = {k} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact (strictMono_pathLaplacianEigenvalue n).injective.eq_iff
  rw [hfilt, Finset.card_singleton]

/-- Every path Laplacian eigenvalue has geometric multiplicity `1` (`ck.tex:451`). -/
theorem finrank_eigenspace_lapMatrix_pathGraph {n : ℕ} (k : Fin n) :
    Module.finrank ℝ (Module.End.eigenspace
      (Matrix.toLin' ((SimpleGraph.pathGraph n).lapMatrix ℝ))
      (SimpleGraph.pathLaplacianEigenvalue n k.val)) = 1 := by
  rw [(charpoly_and_eigenspace_of_orthonormalBasis ((SimpleGraph.pathGraph n).lapMatrix ℝ)
    (SimpleGraph.pathLaplacianBasis n) _ (SimpleGraph.lapMatrix_mulVec_pathLaplacianBasis n)).2.1 _]
  have hfilt : (Finset.univ.filter fun j : Fin n ↦
      SimpleGraph.pathLaplacianEigenvalue n j.val =
        SimpleGraph.pathLaplacianEigenvalue n k.val) = {k} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact (strictMono_pathLaplacianEigenvalue n).injective.eq_iff
  rw [hfilt, Finset.card_singleton]

/-- Every Laplacian eigenvector of `pathGraph n` (`1 ≤ n`) is a nonzero scalar multiple of
a unique `chainVec n k`. -/
theorem IsLapEigenvector.exists_eq_smul_chainVec {n : ℕ} (hn : 1 ≤ n) {lam : ℝ} {x : Fin n → ℝ}
    (hx : IsLapEigenvector (SimpleGraph.pathGraph n) lam x) :
    ∃ (k : Fin n) (c : ℝ), c ≠ 0 ∧ lam = SimpleGraph.pathLaplacianEigenvalue n k.val ∧
      x = c • chainVec n k := by
  have hroot : lam ∈ ((SimpleGraph.pathGraph n).lapMatrix ℝ).charpoly.roots := by
    rw [Polynomial.mem_roots ((Matrix.charpoly_monic _).ne_zero)]
    exact (isLapEigenvalue_iff_isRoot_charpoly (SimpleGraph.pathGraph n)).mp
      ((isLapEigenvalue_iff _).mpr ⟨x, hx⟩)
  obtain ⟨k, rfl⟩ := (mem_roots_charpoly_lapMatrix_pathGraph_iff n lam).mp hroot
  obtain ⟨c₀, rfl⟩ := eq_smul_of_unique_eigenvalue ((SimpleGraph.pathGraph n).lapMatrix ℝ)
    (SimpleGraph.pathLaplacianBasis n) _ (SimpleGraph.lapMatrix_mulVec_pathLaplacianBasis n)
    (fun j ↦ (strictMono_pathLaplacianEigenvalue n).injective.eq_iff) hx.mulVec_eq
  let s : ℝ := if k.val = 0 then Real.sqrt (n : ℝ) else Real.sqrt ((n : ℝ) / 2)
  have hs_ne : s ≠ 0 := by
    have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    dsimp [s]; split_ifs <;> positivity
  refine ⟨k, c₀ / s, div_ne_zero (fun h ↦ hx.ne_zero (by simp [h])) hs_ne, rfl, ?_⟩
  rw [chainVec_eq_smul_pathLaplacianBasis hn k, smul_smul, div_mul_cancel₀ _ hs_ne]

/-- Exact characterization of soft nodes on `SimpleGraph.pathGraph n` (`1 ≤ n`). -/
theorem isSoftNode_pathGraph_iff {n : ℕ} (hn : 1 ≤ n) (lam : ℝ) (j : Fin n) :
    IsSoftNode (SimpleGraph.pathGraph n) lam j ↔
      ∃ k : Fin n, lam = SimpleGraph.pathLaplacianEigenvalue n k.val ∧ chainVec n k j = 0 := by
  rw [isSoftNode_iff]
  constructor
  · rintro ⟨x, hx, hxj⟩
    obtain ⟨k, c, hc, rfl, rfl⟩ := hx.exists_eq_smul_chainVec hn
    simp only [Pi.smul_apply, smul_eq_mul] at hxj
    exact ⟨k, rfl, (mul_eq_zero.mp hxj).resolve_left hc⟩
  · rintro ⟨k, rfl, hkj⟩
    exact ⟨chainVec n k, isLapEigenvector_chainVec hn k, hkj⟩

/-- Cosine vanishing criterion `\label{cos0}` (`ck.tex:458-460`):
`chainVec n k j = 0 ↔ ∃ m : ℤ, k.val * (2 * j.val + 1) = n * (1 + 2 * m)` (`1 ≤ n`). -/
theorem isZero_chainVec_iff {n : ℕ} (hn : 1 ≤ n) (k j : Fin n) :
    chainVec n k j = 0 ↔
      ∃ m : ℤ, (k.val : ℤ) * (2 * (j.val : ℤ) + 1) = (n : ℤ) * (1 + 2 * m) := by
  rw [chainVec_apply, Real.cos_eq_zero_iff]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  constructor <;> rintro ⟨m, hm⟩ <;> refine ⟨m, ?_⟩
  · have hm' := congrArg (· * (2 * (n : ℝ)) / Real.pi) hm
    have hlhs : Real.pi * (k.val : ℝ) * ((j.val : ℝ) + 1 / 2) / (n : ℝ) *
        (2 * (n : ℝ)) / Real.pi = (k.val : ℝ) * (2 * (j.val : ℝ) + 1) := by
      field_simp [hn_ne, hpi]
    have hrhs : (2 * (m : ℝ) + 1) * Real.pi / 2 * (2 * (n : ℝ)) / Real.pi =
        (n : ℝ) * (1 + 2 * (m : ℝ)) := by field_simp [hpi]; ring
    rw [hlhs, hrhs] at hm'; exact_mod_cast hm'
  · have hm_r : (k.val : ℝ) * (2 * (j.val : ℝ) + 1) = (n : ℝ) * (1 + 2 * (m : ℝ)) := by
      exact_mod_cast hm
    calc Real.pi * (k.val : ℝ) * ((j.val : ℝ) + 1 / 2) / (n : ℝ)
        = Real.pi * ((k.val : ℝ) * (2 * (j.val : ℝ) + 1)) / (2 * (n : ℝ)) := by ring
      _ = Real.pi * ((n : ℝ) * (1 + 2 * (m : ℝ))) / (2 * (n : ℝ)) := by rw [hm_r]
      _ = (2 * (m : ℝ) + 1) * Real.pi / 2 := by field_simp [hn_ne]; ring

private lemma int_mul_odd_eq_toNat {a b n : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : 0 < n)
    {m : ℤ} (hm : (a : ℤ) * (b : ℤ) = (n : ℤ) * (1 + 2 * m)) :
    a * b = n * (1 + 2 * m.toNat) := by
  have hm_nn : 0 ≤ m := by
    have : (0 : ℤ) < (n : ℤ) * (1 + 2 * m) := by rw [← hm]; positivity
    nlinarith
  have hcast : ((a * b : ℕ) : ℤ) = ((n * (1 + 2 * m.toNat) : ℕ) : ℤ) := by
    push_cast; rw [Int.toNat_of_nonneg hm_nn]; exact hm
  exact Nat.cast_injective hcast

/-- For `n = 2 ^ α` (`1 ≤ α`), no nonzero mode `k` has a zero coordinate (`ck.tex:461`). -/
theorem no_softNode_chainVec_of_eq_two_pow {n α : ℕ} (hn : n = 2 ^ α) (_hα : 1 ≤ α)
    {k : Fin n} (hk : k.val ≠ 0) (j : Fin n) :
    chainVec n k j ≠ 0 := by
  have hn_pos : 1 ≤ n := by rw [hn]; exact Nat.one_le_pow _ _ (by omega)
  rw [ne_eq, isZero_chainVec_iff hn_pos]
  rintro ⟨m, hm⟩
  have hm_nat :=
    int_mul_odd_eq_toNat (Nat.pos_of_ne_zero hk) (by omega : 0 < 2 * j.val + 1) hn_pos hm
  have hcop : Nat.Coprime (2 ^ α) (2 * j.val + 1) :=
    (Odd.coprime_two_right ⟨j.val, by omega⟩).symm.pow_left α
  have hdvd : 2 ^ α ∣ k.val := hcop.dvd_of_dvd_mul_right ⟨1 + 2 * m.toNat, by rw [← hn, hm_nat]⟩
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hk) hdvd
  have hklt := k.isLt; omega

/-- For `n = 2 ^ α` (`1 ≤ α`), `pathGraph n` has no soft node for any eigenvalue `lam`
(`ck.tex:461`). -/
theorem not_isSoftNode_pathGraph_of_eq_two_pow {n α : ℕ} (hn : n = 2 ^ α) (hα : 1 ≤ α)
    (lam : ℝ) (j : Fin n) :
    ¬ IsSoftNode (SimpleGraph.pathGraph n) lam j := by
  have hn_pos : 1 ≤ n := by rw [hn]; exact Nat.one_le_pow _ _ (by omega)
  rw [isSoftNode_pathGraph_iff hn_pos]
  rintro ⟨k, -, hkj⟩
  by_cases hk0 : k.val = 0
  · have hk_eq : k = ⟨0, hn_pos⟩ := Fin.ext hk0
    rw [hk_eq] at hkj; simp at hkj
  · exact no_softNode_chainVec_of_eq_two_pow hn hα hk0 j hkj

theorem not_isLambdaSoftGraph_pathGraph_of_eq_two_pow {n α : ℕ} (hn : n = 2 ^ α) (hα : 1 ≤ α)
    (lam : ℝ) :
    ¬ IsLambdaSoftGraph (SimpleGraph.pathGraph n) lam := by
  rw [isLambdaSoftGraph_iff_exists_isSoftNode]
  exact fun ⟨j, hj⟩ ↦ not_isSoftNode_pathGraph_of_eq_two_pow hn hα lam j hj

/-- Whenever `3 ≤ n` is not a power of `2`, `pathGraph n` has a soft node at a nonzero
eigenvalue (`ck.tex:462`). -/
theorem exists_softNode_pathGraph_of_not_two_pow {n : ℕ} (hn : 3 ≤ n)
    (hpow : ¬ ∃ α : ℕ, n = 2 ^ α) :
    ∃ lam ≠ 0, IsLambdaSoftGraph (SimpleGraph.pathGraph n) lam := by
  obtain ⟨a, q, hq_odd, hn_eq⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
  have hq_ne1 : q ≠ 1 := fun h1 ↦ hpow ⟨a, by rw [hn_eq, h1, mul_one]⟩
  have hq3 : 3 ≤ q := by obtain ⟨t, ht⟩ := hq_odd; omega
  have h2a_pos : 1 ≤ 2 ^ a := Nat.one_le_pow _ _ (by omega)
  have h2a_lt : 2 ^ a < n := by rw [hn_eq]; nlinarith
  have hqn : q ≤ n := by rw [hn_eq]; exact Nat.le_mul_of_pos_left q h2a_pos
  have hj_lt : (q - 1) / 2 < n := by omega
  let k : Fin n := ⟨2 ^ a, h2a_lt⟩
  let j : Fin n := ⟨(q - 1) / 2, hj_lt⟩
  have hzero : chainVec n k j = 0 := by
    rw [isZero_chainVec_iff (by omega)]; refine ⟨0, ?_⟩
    have h2j1 : 2 * j.val + 1 = q := by obtain ⟨t, ht⟩ := hq_odd; dsimp [j]; omega
    have hmul_n : k.val * (2 * j.val + 1) = n := by dsimp [k]; rw [h2j1, ← hn_eq]
    exact_mod_cast (by simpa using hmul_n : k.val * (2 * j.val + 1) = n * (1 + 2 * 0))
  have hlam_ne : SimpleGraph.pathLaplacianEigenvalue n k.val ≠ 0 := by
    have hlt := strictMono_pathLaplacianEigenvalue n (a := ⟨0, by omega⟩) (b := k)
      (by simp [k, Fin.lt_def])
    dsimp only at hlt
    rw [SimpleGraph.pathLaplacianEigenvalue_zero] at hlt; exact hlt.ne'
  refine ⟨SimpleGraph.pathLaplacianEigenvalue n k.val, hlam_ne, ?_⟩
  rw [isLambdaSoftGraph_iff_exists_isSoftNode]
  exact ⟨j, (isSoftNode_pathGraph_iff (by omega) _ j).mpr ⟨k, rfl, hzero⟩⟩

/-- For odd prime `n ≥ 3`, `chainVec n k j = 0` (`k.val ≠ 0`) iff `j` is the middle vertex
`2 * j.val + 1 = n` and `k.val` is odd (`ck.tex:462-464`). -/
theorem isZero_chainVec_prime_iff {n : ℕ} (hn : 3 ≤ n) (hp : Nat.Prime n)
    {k : Fin n} (hk : k.val ≠ 0) (j : Fin n) :
    chainVec n k j = 0 ↔ 2 * j.val + 1 = n ∧ Odd k.val := by
  rw [isZero_chainVec_iff (by omega)]
  constructor
  · rintro ⟨m, hm⟩
    have hm_nat :=
      int_mul_odd_eq_toNat (Nat.pos_of_ne_zero hk) (by omega : 0 < 2 * j.val + 1) (by omega) hm
    have hk_not_dvd : ¬ n ∣ k.val := fun hd ↦ by
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hk) hd; have := k.isLt; omega
    have hdvd_j : n ∣ 2 * j.val + 1 :=
      (hp.dvd_mul.mp ⟨1 + 2 * m.toNat, hm_nat⟩).resolve_left hk_not_dvd
    obtain ⟨t, ht⟩ := hdvd_j
    have hj := j.isLt
    have ht0 : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; simp at ht)
    have ht1 : t = 1 := by nlinarith
    have hmid : 2 * j.val + 1 = n := by rw [ht, ht1, mul_one]
    have hk_eq : k.val = 1 + 2 * m.toNat := by
      rw [hmid, mul_comm k.val n] at hm_nat; exact mul_left_cancel₀ (by omega) hm_nat
    exact ⟨hmid, ⟨m.toNat, by omega⟩⟩
  · rintro ⟨hmid, ⟨r, hr⟩⟩
    refine ⟨r, ?_⟩
    have hnat : k.val * (2 * j.val + 1) = n * (1 + 2 * r) := by rw [hmid, hr]; ring
    exact_mod_cast hnat

/-- For prime `n ≥ 3`, the unique soft node of `SimpleGraph.pathGraph n` is the middle vertex
`2 * j.val + 1 = n` (`ck.tex:462-464`). -/
theorem softNode_pathGraph_prime_iff {n : ℕ} (hn : 3 ≤ n) (hp : Nat.Prime n) (j : Fin n) :
    (∃ lam : ℝ, IsSoftNode (SimpleGraph.pathGraph n) lam j) ↔ 2 * j.val + 1 = n := by
  constructor
  · rintro ⟨lam, hj⟩
    rw [isSoftNode_pathGraph_iff (by omega)] at hj
    obtain ⟨k, -, hkj⟩ := hj
    by_cases hk0 : k.val = 0
    · have hk_eq : k = ⟨0, by omega⟩ := Fin.ext hk0
      rw [hk_eq] at hkj; simp at hkj
    · exact ((isZero_chainVec_prime_iff hn hp hk0 j).mp hkj).1
  · intro hmid
    let k : Fin n := ⟨1, by omega⟩
    exact ⟨SimpleGraph.pathLaplacianEigenvalue n 1,
      (isSoftNode_pathGraph_iff (by omega) _ j).mpr
        ⟨k, rfl, (isZero_chainVec_prime_iff hn hp (by simp [k]) j).mpr ⟨hmid, ⟨0, by simp [k]⟩⟩⟩⟩

/-- Repaired divisibility characterization of `chainVec n k j = 0` (`ck.tex:464-465`):
`chainVec n k j = 0 ↔ d ∣ k.val ∧ Odd (k.val / d)` where `d = n / gcd n (2 * j.val + 1)`. -/
theorem isZero_chainVec_iff_dvd_gcd {n : ℕ} (hn : 1 ≤ n) (k j : Fin n) :
    chainVec n k j = 0 ↔
      (n / Nat.gcd n (2 * j.val + 1)) ∣ k.val ∧
        Odd (k.val / (n / Nat.gcd n (2 * j.val + 1))) := by
  rw [isZero_chainVec_iff hn]
  set g := Nat.gcd n (2 * j.val + 1)
  set d := n / g
  set b := (2 * j.val + 1) / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ hn
  have hdn : d * g = n := Nat.div_mul_cancel (Nat.gcd_dvd_left n (2 * j.val + 1))
  have hbg : b * g = 2 * j.val + 1 := Nat.div_mul_cancel (Nat.gcd_dvd_right n (2 * j.val + 1))
  have hd_pos : 0 < d := Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left _ _)) hg_pos
  have hb_odd : Odd b := by
    by_contra hev
    rw [Nat.not_odd_iff_even] at hev; obtain ⟨t, ht⟩ := hev
    have : 2 ∣ 2 * j.val + 1 := ⟨t * g, by rw [← hbg, ht]; ring⟩; omega
  have hcop : Nat.Coprime d b := by simpa [g, d, b] using Nat.coprime_div_gcd_div_gcd hg_pos
  constructor
  · rintro ⟨m, hm⟩
    by_cases hk0 : k.val = 0
    · simp only [hk0, Nat.cast_zero, zero_mul] at hm
      have hn0 : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
      have : 1 + 2 * m = 0 := (mul_eq_zero.mp hm.symm).resolve_left hn0
      omega
    have hm_nat :=
      int_mul_odd_eq_toNat (Nat.pos_of_ne_zero hk0) (by omega : 0 < 2 * j.val + 1) hn hm
    have hred : k.val * b = d * (1 + 2 * m.toNat) := by
      have hmul : (k.val * b) * g = (d * (1 + 2 * m.toNat)) * g := by
        rw [mul_assoc, hbg, hm_nat, ← hdn]; ring
      exact mul_right_cancel₀ hg_pos.ne' hmul
    have hdvd : d ∣ k.val := hcop.dvd_of_dvd_mul_right ⟨1 + 2 * m.toNat, hred⟩
    refine ⟨hdvd, ?_⟩
    have hq_mul : (k.val / d) * b = 1 + 2 * m.toNat := by
      have hmul : d * ((k.val / d) * b) = d * (1 + 2 * m.toNat) := by
        rw [← mul_assoc, Nat.mul_div_cancel' hdvd, hred]
      exact mul_left_cancel₀ hd_pos.ne' hmul
    by_contra hev
    rw [Nat.not_odd_iff_even] at hev; obtain ⟨t, ht⟩ := hev
    have : 2 * (t * b) = 1 + 2 * m.toNat := by rw [← hq_mul, ht]; ring
    omega
  · rintro ⟨hdvd, ⟨t, ht⟩⟩
    obtain ⟨r, hr⟩ := hb_odd
    have hm₀ : (k.val / d) * b = 1 + 2 * (2 * t * r + t + r) := by rw [ht, hr]; ring
    refine ⟨(2 * t * r + t + r : ℕ), ?_⟩
    have hnat : k.val * (2 * j.val + 1) = n * (1 + 2 * (2 * t * r + t + r)) := by
      rw [← Nat.mul_div_cancel' hdvd, ← hbg, ← hm₀]
      calc d * (k.val / d) * (b * g) = (d * g) * (k.val / d * b) := by ring
        _ = n * (k.val / d * b) := by rw [hdn]
    exact_mod_cast hnat

/-- Specialization of `isZero_chainVec_iff_dvd_gcd` when `2 * j.val + 1 ∣ n` (`ck.tex:464-465`). -/
theorem isZero_chainVec_iff_of_dvd {n : ℕ} (hn : 1 ≤ n) (k j : Fin n)
    (hdvd : (2 * j.val + 1) ∣ n) :
    chainVec n k j = 0 ↔
      (n / (2 * j.val + 1)) ∣ k.val ∧ Odd (k.val / (n / (2 * j.val + 1))) := by
  have hgcd : Nat.gcd n (2 * j.val + 1) = 2 * j.val + 1 := Nat.gcd_eq_right hdvd
  simpa [hgcd] using isZero_chainVec_iff_dvd_gcd hn k j

/-- Endpoint vertex `j = 0` (`2 * 0 + 1 = 1 ∣ n`) never vanishes in any `chainVec n k`,
refuting the unguarded claim at `ck.tex:464-465` for `j = 1` (1-indexed). -/
theorem chainVec_zero_vertex_ne_zero {n : ℕ} (hn : 1 ≤ n) (k : Fin n) :
    chainVec n k ⟨0, hn⟩ ≠ 0 := by
  rw [ne_eq, isZero_chainVec_iff_of_dvd hn k ⟨0, hn⟩ (one_dvd n)]
  rintro ⟨hdvd, ⟨t, ht⟩⟩
  dsimp only at hdvd ht
  norm_num at hdvd ht
  have hk_lt := k.isLt
  have hk_pos : 0 < k.val := by
    by_contra hk0
    have hk_eq : k.val = 0 := by omega
    rw [hk_eq, Nat.zero_div] at ht
    omega
  have hle : n ≤ k.val := Nat.le_of_dvd hk_pos hdvd
  omega

/-- Interior counterexample at `n = 9`, `k = 2` (1-indexed `k_paper = 3` odd), `j = 1`
(1-indexed `j_paper = 2`, `2 * 2 - 1 = 3 ∣ 9`) to `ck.tex:464-465`. -/
theorem chainVec_nine_two_one_ne_zero :
    chainVec 9 ⟨2, by decide⟩ ⟨1, by decide⟩ ≠ 0 := by
  rw [ne_eq, isZero_chainVec_iff_dvd_gcd (by decide)]
  decide

/-- Equality of odd-`n` shared eigenvalues between `pathGraph (2 * p + 1)` and
`cycleGraph (2 * p + 1)` (`ck.tex:498-500`). -/
theorem pathLaplacianEigenvalue_two_mul_eq_cycleEigenvalue (p q : ℕ) :
    SimpleGraph.pathLaplacianEigenvalue (2 * p + 1) (2 * q) =
      cycleEigenvalue (2 * p + 1) q := by
  rw [SimpleGraph.pathLaplacianEigenvalue_def, cycleEigenvalue_def]
  have hne : ((2 * p + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have harg : Real.pi * ((2 * q : ℕ) : ℝ) / (2 * ((2 * p + 1 : ℕ) : ℝ)) =
      (q : ℝ) * Real.pi / ((2 * p + 1 : ℕ) : ℝ) := by push_cast; field_simp [hne]
  rw [harg]

/-- Endpoint equality `v_1 = v_{2p+1}` for odd-`n` shared chain-cycle modes (`ck.tex:501-502`). -/
theorem chainVec_endpoint_eq_of_odd (p q : ℕ) (hq : q ≤ p) :
    chainVec (2 * p + 1) ⟨2 * q, by omega⟩ ⟨0, by omega⟩ =
      chainVec (2 * p + 1) ⟨2 * q, by omega⟩ ⟨2 * p, by omega⟩ := by
  simp only [chainVec_apply, Nat.cast_zero, zero_add]
  have hn_ne : ((2 * p + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have harg : Real.pi * ((2 * q : ℕ) : ℝ) * (((2 * p : ℕ) : ℝ) + 1 / 2) /
      ((2 * p + 1 : ℕ) : ℝ) =
      (2 * q : ℝ) * Real.pi -
        Real.pi * ((2 * q : ℕ) : ℝ) * (1 / 2) / ((2 * p + 1 : ℕ) : ℝ) := by
    push_cast; field_simp [hn_ne]; ring
  rw [harg, Real.cos_sub]
  have hsin : Real.sin ((2 * q : ℝ) * Real.pi) = 0 := by
    simpa [Nat.cast_mul, Nat.cast_ofNat] using Real.sin_nat_mul_pi (2 * q)
  have hcos : Real.cos ((2 * q : ℝ) * Real.pi) = 1 := by
    simpa [Nat.cast_mul, Nat.cast_ofNat, pow_mul] using Real.cos_nat_mul_pi (2 * q)
  rw [hsin, hcos]; ring

/-- Linking the two endpoints `0` and `2 * p` of `pathGraph (2 * p + 1)` (`1 ≤ p`) yields
`cycleGraph (2 * p + 1)`. -/
theorem pathGraph_sup_edge_eq_cycleGraph {p : ℕ} (hp : 1 ≤ p) :
    SimpleGraph.pathGraph (2 * p + 1) ⊔ SimpleGraph.edge ⟨0, by omega⟩ ⟨2 * p, by omega⟩ =
      SimpleGraph.cycleGraph (2 * p + 1) := by
  ext u v
  simp only [SimpleGraph.sup_adj, SimpleGraph.pathGraph_adj, SimpleGraph.edge_adj]
  have h1_val : (1 : Fin (2 * p + 1)).val = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have hcyc : (SimpleGraph.cycleGraph (2 * p + 1)).Adj u v ↔ u - v = 1 ∨ v - u = 1 := by
    rw [SimpleGraph.cycleGraph_adj']
    simp only [Fin.ext_iff, h1_val]
  have hadd1 : ∀ a b : Fin (2 * p + 1), a - b = 1 ↔ a = b + 1 := fun a b ↦ by
    rw [sub_eq_iff_eq_add, add_comm (1 : Fin (2 * p + 1)) b]
  have hval_add1 : ∀ b : Fin (2 * p + 1), (b + 1).val = (b.val + 1) % (2 * p + 1) :=
    fun b ↦ by rw [Fin.val_add, h1_val]
  rw [hcyc, hadd1 u v, hadd1 v u]
  simp_rw [Fin.ext_iff, hval_add1]
  have hu := u.isLt; have hv := v.isLt
  constructor
  · rintro ((h1 | h2) | ⟨hpair, _⟩)
    · right; rw [← h1, Nat.mod_eq_of_lt (by omega)]
    · left; rw [← h2, Nat.mod_eq_of_lt (by omega)]
    · rcases hpair with ⟨hu0, hv2p⟩ | ⟨hu2p, hv0⟩
      · left; rw [hu0, hv2p, Nat.mod_self]
      · right; rw [hu2p, hv0, Nat.mod_self]
  · intro h
    rcases h with h1 | h2
    · by_cases hv_top : v.val = 2 * p
      · rw [hv_top, Nat.mod_self] at h1
        right; refine ⟨Or.inl ⟨h1, hv_top⟩, ?_⟩; intro heq; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at h1; left; right; exact h1.symm
    · by_cases hu_top : u.val = 2 * p
      · rw [hu_top, Nat.mod_self] at h2
        right; refine ⟨Or.inr ⟨hu_top, h2⟩, ?_⟩; intro heq; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at h2; left; left; exact h2.symm

/-- Explicit graph isomorphism `(pathGraph (2 * p + 1) ⊔ edge 0 (2 * p)) ≃g cycleGraph (2 * p + 1)`
for `1 ≤ p`. -/
def pathGraphSupEdgeIsoCycleGraph {p : ℕ} (hp : 1 ≤ p) :
    SimpleGraph.pathGraph (2 * p + 1) ⊔ SimpleGraph.edge ⟨0, by omega⟩ ⟨2 * p, by omega⟩ ≃g
      SimpleGraph.cycleGraph (2 * p + 1) where
  toEquiv := Equiv.refl _
  map_rel_iff' := by intro a b; rw [pathGraph_sup_edge_eq_cycleGraph hp]; rfl

@[simp]
theorem pathGraphSupEdgeIsoCycleGraph_apply {p : ℕ} (hp : 1 ≤ p) (v : Fin (2 * p + 1)) :
    pathGraphSupEdgeIsoCycleGraph hp v = v := by
  unfold pathGraphSupEdgeIsoCycleGraph; rfl

/-- Odd-`n` shared eigenvector theorem (`ck.tex:496-503`): for `n = 2 * p + 1` (`1 ≤ p`) and
`q ≤ p`, `chainVec (2 * p + 1) ⟨2 * q, _⟩` is also a Laplacian eigenvector of
`SimpleGraph.cycleGraph (2 * p + 1)` for `cycleEigenvalue (2 * p + 1) q`. -/
theorem isLapEigenvector_cycleGraph_chainVec {p q : ℕ} (hp : 1 ≤ p) (hq : q ≤ p) :
    IsLapEigenvector (SimpleGraph.cycleGraph (2 * p + 1)) (cycleEigenvalue (2 * p + 1) q)
      (chainVec (2 * p + 1) ⟨2 * q, by omega⟩) := by
  have hchain : IsLapEigenvector (SimpleGraph.pathGraph (2 * p + 1))
      (cycleEigenvalue (2 * p + 1) q) (chainVec (2 * p + 1) ⟨2 * q, by omega⟩) := by
    rw [← pathLaplacianEigenvalue_two_mul_eq_cycleEigenvalue]
    exact isLapEigenvector_chainVec (by omega) ⟨2 * q, by omega⟩
  have hsup := (isLapEigenvector_sup_edge_iff (SimpleGraph.pathGraph (2 * p + 1))
    (chainVec_endpoint_eq_of_odd p q hq)).mpr hchain
  exact (pathGraph_sup_edge_eq_cycleGraph hp) ▸ hsup

/-- For odd `n = 2 * p + 1` (`1 ≤ p`), `pathGraph (2 * p + 1)` and `cycleGraph (2 * p + 1)`
share the `p = (n - 1) / 2` distinct nonzero eigenvalues `cycleEigenvalue (2 * p + 1) q`
(`1 ≤ q ≤ p`) together with their eigenvectors `chainVec (2 * p + 1) ⟨2 * q, _⟩`
(`ck.tex:496-503`). -/
theorem shared_chain_cycle_eigenpairs_of_odd {p : ℕ} (hp : 1 ≤ p) :
    StrictMonoOn (fun q ↦ cycleEigenvalue (2 * p + 1) q) (Finset.Icc 1 p : Set ℕ) ∧
      ∀ q : ℕ, 1 ≤ q → ∀ (hq : q ≤ p),
        SimpleGraph.pathLaplacianEigenvalue (2 * p + 1) (2 * q) = cycleEigenvalue (2 * p + 1) q ∧
          cycleEigenvalue (2 * p + 1) q ≠ 0 ∧
          IsLapEigenvector (SimpleGraph.pathGraph (2 * p + 1)) (cycleEigenvalue (2 * p + 1) q)
            (chainVec (2 * p + 1) ⟨2 * q, by omega⟩) ∧
          IsLapEigenvector (SimpleGraph.cycleGraph (2 * p + 1)) (cycleEigenvalue (2 * p + 1) q)
            (chainVec (2 * p + 1) ⟨2 * q, by omega⟩) := by
  refine ⟨?_, ?_⟩
  · intro q₁ hq₁ q₂ hq₂ hlt
    simp only [Finset.coe_Icc, Set.mem_Icc] at hq₁ hq₂
    exact strictMonoOn_cycleEigenvalue (2 * p + 1)
      (by change 2 * q₁ ≤ 2 * p + 1; omega) (by change 2 * q₂ ≤ 2 * p + 1; omega) hlt
  · intro q hq1 hqp
    have hlt0 : cycleEigenvalue (2 * p + 1) 0 < cycleEigenvalue (2 * p + 1) q :=
      strictMonoOn_cycleEigenvalue (2 * p + 1) (by simp)
        (by change 2 * q ≤ 2 * p + 1; omega) (by omega)
    rw [cycleEigenvalue_zero] at hlt0
    refine ⟨pathLaplacianEigenvalue_two_mul_eq_cycleEigenvalue p q, hlt0.ne', ?_,
      isLapEigenvector_cycleGraph_chainVec hp hqp⟩
    rw [← pathLaplacianEigenvalue_two_mul_eq_cycleEigenvalue p q]
    exact isLapEigenvector_chainVec (by omega) ⟨2 * q, by omega⟩

end Chains

end Papers.arxiv_2301_08369
