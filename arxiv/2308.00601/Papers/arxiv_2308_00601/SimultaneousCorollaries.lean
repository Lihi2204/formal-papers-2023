module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rudra Kamat, "On Simultaneous Symplectic
   Diagonalization in the sense of Williamson's Theorem", arXiv:2308.00601,
   https://arxiv.org/abs/2308.00601v4. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.WeightedGeometricMean
public import PaperLib.LinearAlgebra.JordanNormalForm.Basic
public import Papers.arxiv_2308_00601.SimultaneousDiagonalization

import PaperLib.LinearAlgebra.JordanNormalForm.Canonical
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Geometry.Symplectic.Hamiltonian.Williamson

/-!
# Simultaneous Symplectic Diagonalization: Semidefinite Case and Corollaries

Continuation of Section 3 of Rudra Kamat, *"On Simultaneous Symplectic Diagonalization in the
sense of Williamson's Theorem"* (`arXiv:2308.00601`, 2023-07-05):
* Positive semidefinite simultaneous Williamson diagonalization (`simul2`, with counterexample
  on nested-prefix indexing and repaired statement, plus symplectic-kernel property).
* Non-simultaneous Jordanizability of a Jordan block `J_n` and `J_n^2` (`n ≥ 3`).
* Orthosymplectic Williamson diagonalization iff `[J, M] = 0` (Corollary `3.4`:
  `orthosymplectic_williamson_iff_commute_symplecticJ` and
  `orthosymplectic_williamson_symplecticEigenvalues_iff`).
* Commutator preservation `[J A^s, J B^s] = 0` for commuting positive definite `A, B` with
  `[J A, J B] = 0`.
* Simultaneous Williamson diagonalization of weighted matrix geometric means `A #_t B`.

## Formalization notes

* **Theorem `simul2` nested-prefix indexing**: `simul2_nested_index_counterexample` shows that
  on `ℝ^4` with `f(q, p) = q₀^2 + p₀^2` and `g(q, p) = q₁^2 + p₁^2`, the supports of the nonzero
  symplectic eigenvalues of `f` and `g` need not be nested prefixes `{1, ..., k}` and
  `{1, ..., l}` of the same Darboux ordering; `simultaneous_williamson_posSemidef` provides the
  repaired statement with `μ_j, γ_j ≥ 0`.
-/

public section

noncomputable section

open Module TauCeti TauCeti.SymplecticForm
open scoped BigOperators InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2308_00601

/-! ### 4. Positive Semidefinite Simultaneous Williamson Diagonalization (`simul2`) -/

section SimultaneousPosSemidef

private lemma mem_radical_of_nonneg_of_eq_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    {h : QuadraticForm ℝ V} (hh : ∀ w, 0 ≤ h w) {v : V} (hv : h v = 0) :
    v ∈ h.radical := by
  rw [radical_eq_ker_assocForm, LinearMap.mem_ker]
  ext w
  rw [LinearMap.zero_apply, assocForm_eq_half_polar]
  have hpolar : QuadraticMap.polar h v w = 0 := by
    by_contra hp
    let t : ℝ := -(h w + 1) / QuadraticMap.polar h v w
    have hnonneg : 0 ≤ h (t • v + w) := hh _
    have hexp : h (t • v + w) = t * QuadraticMap.polar h v w + h w := by
      rw [QuadraticMap.map_add h (t • v) w, QuadraticMap.map_smul, smul_eq_mul, hv, mul_zero,
        zero_add, QuadraticMap.polar_smul_left, smul_eq_mul]
      ring
    rw [hexp] at hnonneg
    have hmul : t * QuadraticMap.polar h v w = -(h w + 1) := by
      dsimp only [t]; field_simp [hp]
    linarith
  rw [hpolar, mul_zero]

private lemma skewEnd_add {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (ω : SymplecticForm V) (f g : QuadraticForm ℝ V) :
    skewEnd ω (f + g) = skewEnd ω f + skewEnd ω g := by
  symm
  rw [eq_skewEnd_iff]
  intro v w
  rw [LinearMap.add_apply]
  change (ω.toBilinForm v) (skewEnd ω f w + skewEnd ω g w) = assocForm (f + g) v w
  rw [map_add]
  change ω v (skewEnd ω f w) + ω v (skewEnd ω g w) = assocForm (f + g) v w
  rw [apply_skewEnd, apply_skewEnd, assocForm_apply, assocForm_apply, assocForm_apply,
    add_apply, add_apply, add_apply]
  ring

/-- **Statement-discrepancy counterexample for nested-prefix indexing in Theorem `simul2`
(`L546–561`)**: on `Fin 2 ⊕ Fin 2 → ℝ` with `matrixSymplecticForm 2`, `f(q, p) = q₀^2 + p₀^2` and
`g(q, p) = q₁^2 + p₁^2` are positive semidefinite, satisfy `ker F ∩ ker G = ⊥` (symplectic) and
`{f, g} = 0`, yet NO Darboux basis simultaneously places the nonzero symplectic modes of `f` and
`g` in nested prefixes `Fin k` and `Fin l` starting at index `0`. -/
theorem simul2_nested_index_counterexample :
    let ω := matrixSymplecticForm 2
    let f : QuadraticForm ℝ (Fin 2 ⊕ Fin 2 → ℝ) :=
      (Matrix.williamsonDiag ![1, 0]).toBilin'.toQuadraticMap
    let g : QuadraticForm ℝ (Fin 2 ⊕ Fin 2 → ℝ) :=
      (Matrix.williamsonDiag ![0, 1]).toBilin'.toQuadraticMap
    (∀ v, 0 ≤ f v) ∧ (∀ v, 0 ≤ g v) ∧
      ω.IsSymplectic (LinearMap.ker (skewEnd ω f) ⊓ LinearMap.ker (skewEnd ω g)) ∧
      ω.quadraticPoissonBracket f g = 0 ∧
      ¬ ∃ (b : Basis (Fin 2 × Fin 2) ℝ (Fin 2 ⊕ Fin 2 → ℝ)) (k l : ℕ)
          (μ : Fin k → ℝ) (γ : Fin l → ℝ),
          ∃ (hk : k ≤ 2) (hl : l ≤ 2),
          ω.IsDarbouxBasis b ∧ (∀ j, 0 < μ j) ∧ (∀ j, 0 < γ j) ∧
          (∀ v, f v = ∑ j : Fin k, μ j * (b.repr v (Fin.castLE hk j, 0) ^ 2 +
            b.repr v (Fin.castLE hk j, 1) ^ 2)) ∧
          (∀ v, g v = ∑ j : Fin l, γ j * (b.repr v (Fin.castLE hl j, 0) ^ 2 +
            b.repr v (Fin.castLE hl j, 1) ^ 2)) := by
  intro ω f g
  have hf_val : ∀ v, f v = v (Sum.inl 0) ^ 2 + v (Sum.inr 0) ^ 2 := fun v ↦ by
    simp [f, Matrix.toBilin'_apply', Matrix.williamsonDiag_eq_diagonal_sumElim,
      Matrix.mulVec_diagonal, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, sq]
  have hg_val : ∀ v, g v = v (Sum.inl 1) ^ 2 + v (Sum.inr 1) ^ 2 := fun v ↦ by
    simp [g, Matrix.toBilin'_apply', Matrix.williamsonDiag_eq_diagonal_sumElim,
      Matrix.mulVec_diagonal, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, sq]
  have hf_nn : ∀ v, 0 ≤ f v := fun v ↦ by rw [hf_val]; positivity
  have hg_nn : ∀ v, 0 ≤ g v := fun v ↦ by rw [hg_val]; positivity
  have hker_eq : LinearMap.ker (skewEnd ω f) ⊓ LinearMap.ker (skewEnd ω g) = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    simp only [Submodule.mem_inf, ker_skewEnd, radical_eq_ker_assocForm, LinearMap.mem_ker] at hv
    have hfv0 : f v = 0 := by rw [← assocForm_self f v, hv.1]; rfl
    have hgv0 : g v = 0 := by rw [← assocForm_self g v, hv.2]; rfl
    rw [hf_val] at hfv0
    rw [hg_val] at hgv0
    have h0a : v (Sum.inl 0) = 0 := by
      nlinarith [sq_nonneg (v (Sum.inl 0)), sq_nonneg (v (Sum.inr 0))]
    have h0b : v (Sum.inr 0) = 0 := by
      nlinarith [sq_nonneg (v (Sum.inl 0)), sq_nonneg (v (Sum.inr 0))]
    have h1a : v (Sum.inl 1) = 0 := by
      nlinarith [sq_nonneg (v (Sum.inl 1)), sq_nonneg (v (Sum.inr 1))]
    have h1b : v (Sum.inr 1) = 0 := by
      nlinarith [sq_nonneg (v (Sum.inl 1)), sq_nonneg (v (Sum.inr 1))]
    change v = 0
    ext (i | i) <;> fin_cases i <;> assumption
  have hsymp : ω.IsSymplectic (LinearMap.ker (skewEnd ω f) ⊓ LinearMap.ker (skewEnd ω g)) := by
    rw [hker_eq]
    exact ω.isSymplectic_iff_disjoint.2 disjoint_bot_left
  have hcomm : ω.quadraticPoissonBracket f g = 0 := by
    refine (lem5_matrix_remark 2 (Matrix.williamsonDiag_transpose _)
      (Matrix.williamsonDiag_transpose _)).1 ?_
    have hprod :
        Matrix.williamsonDiag (![1, 0] : Fin 2 → ℝ) * Matrix.williamsonDiag ![0, 1] = 0 := by
      rw [Matrix.williamsonDiag_mul]
      have h0 : (fun i : Fin 2 ↦ (![1, 0] : Fin 2 → ℝ) i * (![0, 1] : Fin 2 → ℝ) i) = 0 := by
        ext i; fin_cases i <;> simp
      rw [h0]; ext (i | i) (j | j) <;> simp [Matrix.williamsonDiag_def]
    have hprod' :
        Matrix.williamsonDiag (![0, 1] : Fin 2 → ℝ) * Matrix.williamsonDiag ![1, 0] = 0 := by
      rw [Matrix.williamsonDiag_mul]
      have h0 : (fun i : Fin 2 ↦ (![0, 1] : Fin 2 → ℝ) i * (![1, 0] : Fin 2 → ℝ) i) = 0 := by
        ext i; fin_cases i <;> simp
      rw [h0]; ext (i | i) (j | j) <;> simp [Matrix.williamsonDiag_def]
    have hJ1 : (Matrix.symplecticJ 2 * Matrix.williamsonDiag ![1, 0]) *
        (Matrix.symplecticJ 2 * Matrix.williamsonDiag ![0, 1]) = 0 := by
      calc (Matrix.symplecticJ 2 * Matrix.williamsonDiag ![1, 0]) *
            (Matrix.symplecticJ 2 * Matrix.williamsonDiag ![0, 1])
          = Matrix.symplecticJ 2 * (Matrix.williamsonDiag ![1, 0] * Matrix.symplecticJ 2) *
              Matrix.williamsonDiag ![0, 1] := by simp only [Matrix.mul_assoc]
        _ = Matrix.symplecticJ 2 * Matrix.symplecticJ 2 *
              (Matrix.williamsonDiag ![1, 0] * Matrix.williamsonDiag ![0, 1]) := by
            rw [(Matrix.commute_williamsonDiag_symplecticJ (n := 2) _).eq]
            simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hprod, Matrix.mul_zero]
    have hJ2 : (Matrix.symplecticJ 2 * Matrix.williamsonDiag ![0, 1]) *
        (Matrix.symplecticJ 2 * Matrix.williamsonDiag ![1, 0]) = 0 := by
      calc (Matrix.symplecticJ 2 * Matrix.williamsonDiag ![0, 1]) *
            (Matrix.symplecticJ 2 * Matrix.williamsonDiag ![1, 0])
          = Matrix.symplecticJ 2 * (Matrix.williamsonDiag ![0, 1] * Matrix.symplecticJ 2) *
              Matrix.williamsonDiag ![1, 0] := by simp only [Matrix.mul_assoc]
        _ = Matrix.symplecticJ 2 * Matrix.symplecticJ 2 *
              (Matrix.williamsonDiag ![0, 1] * Matrix.williamsonDiag ![1, 0]) := by
            rw [(Matrix.commute_williamsonDiag_symplecticJ (n := 2) _).eq]
            simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hprod', Matrix.mul_zero]
    rw [Commute, SemiconjBy, hJ1, hJ2]
  refine ⟨hf_nn, hg_nn, hsymp, hcomm, ?_⟩
  rintro ⟨b, k, l, μ, γ, hk, hl, _, hμ, hγ, hfeq, hgeq⟩
  let u₀ : Fin 2 ⊕ Fin 2 → ℝ := Pi.single (Sum.inl 0) 1
  let v₁ : Fin 2 ⊕ Fin 2 → ℝ := Pi.single (Sum.inl 1) 1
  have hu₀ : f u₀ = 1 := by rw [hf_val]; simp [u₀]
  have hv₁_f : f v₁ = 0 := by rw [hf_val]; simp [v₁]
  have hv₁_g : g v₁ = 1 := by rw [hg_val]; simp [v₁]
  have hk_ne0 : k ≠ 0 := fun hk0 ↦ by subst hk0; simp [hfeq u₀] at hu₀
  have hk_ne2 : k ≠ 2 := fun hk2 ↦ by
    subst hk2
    have hsum : ∑ j : Fin 2, μ j * (b.repr v₁ (j, 0) ^ 2 + b.repr v₁ (j, 1) ^ 2) = 0 := by
      simpa [hfeq v₁] using hv₁_f
    have hterm : ∀ j : Fin 2, μ j * (b.repr v₁ (j, 0) ^ 2 + b.repr v₁ (j, 1) ^ 2) = 0 := fun j ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        mul_nonneg (hμ i).le (add_nonneg (sq_nonneg _) (sq_nonneg _))).mp hsum j
        (Finset.mem_univ j)
    have hrepr : ∀ p : Fin 2 × Fin 2, b.repr v₁ p = 0 := fun ⟨j, a⟩ ↦ by
      have hj := mul_eq_zero.mp (hterm j) |>.resolve_left (hμ j).ne'
      obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
      · nlinarith [sq_nonneg (b.repr v₁ (j, 0)), sq_nonneg (b.repr v₁ (j, 1))]
      · nlinarith [sq_nonneg (b.repr v₁ (j, 0)), sq_nonneg (b.repr v₁ (j, 1))]
    have hv₁0 : v₁ = 0 := b.repr.injective (Finsupp.ext fun p ↦ by rw [hrepr p, map_zero]; rfl)
    have : v₁ (Sum.inl 1) = 0 := by rw [hv₁0]; rfl
    simp [v₁] at this
  have hl_ne0 : l ≠ 0 := fun hl0 ↦ by subst hl0; simp [hgeq v₁] at hv₁_g
  have hl_ne2 : l ≠ 2 := fun hl2 ↦ by
    subst hl2
    have hsum : ∑ j : Fin 2, γ j * (b.repr u₀ (j, 0) ^ 2 + b.repr u₀ (j, 1) ^ 2) = 0 := by
      have hu₀g : g u₀ = 0 := by rw [hg_val]; simp [u₀]
      simpa [hgeq u₀] using hu₀g
    have hterm : ∀ j : Fin 2, γ j * (b.repr u₀ (j, 0) ^ 2 + b.repr u₀ (j, 1) ^ 2) = 0 := fun j ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        mul_nonneg (hγ i).le (add_nonneg (sq_nonneg _) (sq_nonneg _))).mp hsum j
        (Finset.mem_univ j)
    have hrepr : ∀ p : Fin 2 × Fin 2, b.repr u₀ p = 0 := fun ⟨j, a⟩ ↦ by
      have hj := mul_eq_zero.mp (hterm j) |>.resolve_left (hγ j).ne'
      obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
      · nlinarith [sq_nonneg (b.repr u₀ (j, 0)), sq_nonneg (b.repr u₀ (j, 1))]
      · nlinarith [sq_nonneg (b.repr u₀ (j, 0)), sq_nonneg (b.repr u₀ (j, 1))]
    have hu₀0 : u₀ = 0 := b.repr.injective (Finsupp.ext fun p ↦ by rw [hrepr p, map_zero]; rfl)
    have : u₀ (Sum.inl 0) = 0 := by rw [hu₀0]; rfl
    simp [u₀] at this
  obtain rfl : k = 1 := by omega
  obtain rfl : l = 1 := by omega
  have hf_v : μ 0 * (b.repr v₁ (0, 0) ^ 2 + b.repr v₁ (0, 1) ^ 2) = 0 := by
    simpa [hfeq v₁] using hv₁_f
  have hsq0 : b.repr v₁ (0, 0) ^ 2 + b.repr v₁ (0, 1) ^ 2 = 0 :=
    (mul_eq_zero.mp hf_v).resolve_left (hμ 0).ne'
  have hg_v : g v₁ = 0 := by
    simp [hgeq v₁, hsq0]
  linarith

/-- **Theorem `simul2` (`L546–561`, repaired ordering)**: two positive semidefinite quadratic forms
`f, g` on `(V, ω)` whose joint radical `ker (skewEnd ω f) ⊓ ker (skewEnd ω g)` is symplectic
Poisson-commute if and only if there exists a Darboux basis simultaneously Williamson-diagonalizing
both `f` and `g` with nonnegative symplectic eigenvalues `μ j, γ j ≥ 0`. -/
theorem simultaneous_williamson_posSemidef {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (ω : SymplecticForm V) {f g : QuadraticForm ℝ V}
    (hf : ∀ v, 0 ≤ f v) (hg : ∀ v, 0 ≤ g v)
    (hK : ω.IsSymplectic (LinearMap.ker (skewEnd ω f) ⊓ LinearMap.ker (skewEnd ω g))) :
    ω.quadraticPoissonBracket f g = 0 ↔
      ∃ (n : ℕ) (b : Basis (Fin n × Fin 2) ℝ V) (μ γ : Fin n → ℝ),
        ω.IsDarbouxBasis b ∧ (∀ j, 0 ≤ μ j) ∧ (∀ j, 0 ≤ γ j) ∧
        (∀ j,
          skewEnd ω f (b (j, 0)) = μ j • b (j, 1) ∧
          skewEnd ω f (b (j, 1)) = -μ j • b (j, 0) ∧
          skewEnd ω g (b (j, 0)) = γ j • b (j, 1) ∧
          skewEnd ω g (b (j, 1)) = -γ j • b (j, 0)) ∧
        (∀ v, f v = ∑ j, μ j * (b.repr v (j, 0) ^ 2 + b.repr v (j, 1) ^ 2)) ∧
        (∀ v, g v = ∑ j, γ j * (b.repr v (j, 0) ^ 2 + b.repr v (j, 1) ^ 2)) := by
  constructor
  · intro hcomm
    let K : Submodule ℝ V := LinearMap.ker (skewEnd ω f) ⊓ LinearMap.ker (skewEnd ω g)
    let W : Submodule ℝ V := ω.orthogonal K
    have hK_inv_f : ∀ x ∈ K, skewEnd ω f x ∈ K := fun x hx ↦ by
      rw [LinearMap.mem_ker.1 hx.1]; exact K.zero_mem
    have hK_inv_g : ∀ x ∈ K, skewEnd ω g x ∈ K := fun x hx ↦ by
      rw [LinearMap.mem_ker.1 hx.2]; exact K.zero_mem
    have hW_inv_f : ∀ z ∈ W, skewEnd ω f z ∈ W :=
      mapsTo_orthogonal_of_skewAdjoint ω (skewEnd_mem_skewAdjoint ω f) hK_inv_f
    have hW_inv_g : ∀ z ∈ W, skewEnd ω g z ∈ W :=
      mapsTo_orthogonal_of_skewAdjoint ω (skewEnd_mem_skewAdjoint ω g) hK_inv_g
    have hW_nd : (ω.toBilinForm.restrict W).Nondegenerate :=
      ω.nondegenerate_restrict_orthogonal_of_isCompl hK.isCompl
    let ωW : SymplecticForm W := ω.restrict W hW_nd
    let fW : QuadraticForm ℝ W := f.restrict W
    let gW : QuadraticForm ℝ W := g.restrict W
    let hW_q : QuadraticForm ℝ W := fW + gW
    have hhW_pos : hW_q.PosDef := by
      intro w hw
      have hnn : 0 ≤ hW_q w := add_nonneg (hf w.1) (hg w.1)
      refine lt_of_le_of_ne hnn fun h0 ↦ hw ?_
      have hsum0 : f w.1 + g w.1 = 0 := h0.symm
      have hf0 : f w.1 = 0 := by linarith [hf w.1, hg w.1, hsum0]
      have hg0 : g w.1 = 0 := by linarith [hf w.1, hg w.1, hsum0]
      have hwK : (w : V) ∈ K := by
        refine ⟨?_, ?_⟩
        · rw [ker_skewEnd]; exact mem_radical_of_nonneg_of_eq_zero hf hf0
        · rw [ker_skewEnd]; exact mem_radical_of_nonneg_of_eq_zero hg hg0
      exact Subtype.ext (Submodule.disjoint_def.1 hK.isCompl.disjoint _ hwK w.2)
    have hcomm_W : ωW.quadraticPoissonBracket fW gW = 0 := by
      rw [← lem5_quadratic ωW fW gW, Commute, SemiconjBy]
      refine LinearMap.ext fun w ↦ Subtype.ext ?_
      have hfg_comm := (lem5_quadratic ω f g).2 hcomm
      have hf_res : ∀ x : W, (skewEnd ωW fW x : V) = skewEnd ω f x :=
        skewEnd_restrict_apply ω f hW_nd hW_inv_f
      have hg_res : ∀ x : W, (skewEnd ωW gW x : V) = skewEnd ω g x :=
        skewEnd_restrict_apply ω g hW_nd hW_inv_g
      change (skewEnd ωW fW (skewEnd ωW gW w) : V) = (skewEnd ωW gW (skewEnd ωW fW w) : V)
      rw [hf_res, hg_res, hg_res, hf_res]
      simpa only [mul_apply_eq_comp] using LinearMap.congr_fun hfg_comm.eq w.1
    have hcomm_Wf : ωW.quadraticPoissonBracket hW_q fW = 0 := by
      rw [← lem5_quadratic ωW hW_q fW, skewEnd_add]
      exact (Commute.refl _).add_left ((lem5_quadratic ωW gW fW).2
        (by rw [← ωW.neg_quadraticPoissonBracket, hcomm_W, neg_zero]))
    have hcomm_Wg : ωW.quadraticPoissonBracket hW_q gW = 0 := by
      rw [← lem5_quadratic ωW hW_q gW, skewEnd_add]
      exact ((lem5_quadratic ωW fW gW).2 hcomm_W).add_left (Commute.refl _)
    let T : Bool → QuadraticForm ℝ W := fun b ↦ bif b then fW else gW
    have hcomm₀ : ∀ b, ωW.quadraticPoissonBracket hW_q (T b) = 0 := by
      rintro (_ | _)
      · exact hcomm_Wg
      · exact hcomm_Wf
    have hcommT : ∀ b₁ b₂, ωW.quadraticPoissonBracket (T b₁) (T b₂) = 0 := by
      rintro (_ | _) (_ | _)
      · exact ωW.quadraticPoissonBracket_eq_zero_iff.2 (Commute.refl _)
      · change ωW.quadraticPoissonBracket gW fW = 0
        rw [← ωW.neg_quadraticPoissonBracket, hcomm_W, neg_zero]
      · exact hcomm_W
      · exact ωW.quadraticPoissonBracket_eq_zero_iff.2 (Commute.refl _)
    obtain ⟨nW, bW, μW, hbW, hμW_eq, hactW, _⟩ :=
      simultaneous_williamson_of_posDef_commute ωW hhW_pos T hcomm₀ hcommT
    let ωK : SymplecticForm K := ω.restrict K hK.nondegenerate_restrict
    obtain ⟨nK, bK, hbK⟩ := TauCeti.SymplecticForm.exists_isDarbouxBasis ωK
    let b : Basis (Fin (nK + nW) × Fin 2) ℝ V := joinDarbouxBasis ω hK bK bW
    let μ : Fin (nK + nW) → ℝ := Fin.addCases (fun _ ↦ 0) (μW true)
    let γ : Fin (nK + nW) → ℝ := Fin.addCases (fun _ ↦ 0) (μW false)
    have hact : ∀ j : Fin (nK + nW),
        skewEnd ω f (b (j, 0)) = μ j • b (j, 1) ∧
        skewEnd ω f (b (j, 1)) = -μ j • b (j, 0) ∧
        skewEnd ω g (b (j, 0)) = γ j • b (j, 1) ∧
        skewEnd ω g (b (j, 1)) = -γ j • b (j, 0) := fun j ↦ by
      refine Fin.addCases (fun i ↦ ?_) (fun j' ↦ ?_) j
      · have h0K : (bK (i, 0) : V) ∈ K := (bK (i, 0)).2
        have h1K : (bK (i, 1) : V) ∈ K := (bK (i, 1)).2
        simp [b, μ, γ, LinearMap.mem_ker.1 h0K.1, LinearMap.mem_ker.1 h1K.1,
          LinearMap.mem_ker.1 h0K.2, LinearMap.mem_ker.1 h1K.2]
      · have hf_res : ∀ x : W, (skewEnd ωW fW x : V) = skewEnd ω f x :=
          skewEnd_restrict_apply ω f hW_nd hW_inv_f
        have hg_res : ∀ x : W, (skewEnd ωW gW x : V) = skewEnd ω g x :=
          skewEnd_restrict_apply ω g hW_nd hW_inv_g
        have hf0 := congrArg Subtype.val (hactW true j').1
        have hf1 := congrArg Subtype.val (hactW true j').2
        have hg0 := congrArg Subtype.val (hactW false j').1
        have hg1 := congrArg Subtype.val (hactW false j').2
        simp only [T, Bool.cond_true, Bool.cond_false, Submodule.coe_smul] at hf0 hf1 hg0 hg1
        rw [hf_res] at hf0 hf1
        rw [hg_res] at hg0 hg1
        simp only [b, μ, γ, joinDarbouxBasis_natAdd, Fin.addCases_right]
        exact ⟨hf0, hf1, hg0, hg1⟩
    have hb_symp : ω.IsDarbouxBasis b := isDarbouxBasis_joinDarbouxBasis ω hK hbK hbW
    refine ⟨nK + nW, b, μ, γ, hb_symp, ?_, ?_, hact,
      quadraticForm_eq_of_darbouxBasis_skewEnd hb_symp fun j ↦ ⟨(hact j).1, (hact j).2.1⟩,
      quadraticForm_eq_of_darbouxBasis_skewEnd hb_symp fun j ↦ ⟨(hact j).2.2.1, (hact j).2.2.2⟩⟩
    · refine Fin.addCases (fun i ↦ by simp [μ]) fun j' ↦ ?_
      simp only [μ, Fin.addCases_right, hμW_eq true j']
      exact hf _
    · refine Fin.addCases (fun i ↦ by simp [γ]) fun j' ↦ ?_
      simp only [γ, Fin.addCases_right, hμW_eq false j']
      exact hg _
  · rintro ⟨n, b, μ, γ, _, _, _, hact, _, _⟩
    rw [← lem5_quadratic ω f g, Commute, SemiconjBy]
    refine b.ext fun ⟨j, a⟩ ↦ ?_
    simp only [mul_apply_eq_comp]
    obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
    · rw [(hact j).1, (hact j).2.2.1, map_smul, map_smul, (hact j).2.2.2, (hact j).2.1,
        smul_smul, smul_smul]; congr 1; ring
    · rw [(hact j).2.1, (hact j).2.2.2, map_smul, map_smul, (hact j).2.2.1, (hact j).1,
        smul_smul, smul_smul]; congr 1; ring

/-- Under the hypotheses of Theorem `simul2`, both `LinearMap.ker (skewEnd ω f)` and
`LinearMap.ker (skewEnd ω g)` are individually symplectic subspaces. -/
theorem ker_skewEnd_isSymplectic_of_posSemidef_commute {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (ω : SymplecticForm V) {f g : QuadraticForm ℝ V}
    (hf : ∀ v, 0 ≤ f v) (hg : ∀ v, 0 ≤ g v)
    (hK : ω.IsSymplectic (LinearMap.ker (skewEnd ω f) ⊓ LinearMap.ker (skewEnd ω g)))
    (hcomm : ω.quadraticPoissonBracket f g = 0) :
    ω.IsSymplectic (LinearMap.ker (skewEnd ω f)) ∧
      ω.IsSymplectic (LinearMap.ker (skewEnd ω g)) := by
  obtain ⟨n, b, μ, γ, hb, _, _, hact, _, _⟩ :=
    (simultaneous_williamson_posSemidef ω hf hg hK).1 hcomm
  have hsymp_of : ∀ (h : QuadraticForm ℝ V) (d : Fin n → ℝ),
      (∀ j, skewEnd ω h (b (j, 0)) = d j • b (j, 1) ∧
        skewEnd ω h (b (j, 1)) = -d j • b (j, 0)) →
      ω.IsSymplectic (LinearMap.ker (skewEnd ω h)) := fun h d hd ↦ by
    rw [ω.isSymplectic_iff_disjoint, Submodule.disjoint_def]
    intro v hvK hvO
    have hv_zero : skewEnd ω h v = 0 := LinearMap.mem_ker.1 hvK
    have hv_exp : skewEnd ω h v =
        ∑ j : Fin n, ((b.repr v (j, 0) * d j) • b (j, 1) +
          (b.repr v (j, 1) * -d j) • b (j, 0)) := by
      conv_lhs => rw [← b.sum_repr v]
      rw [Fintype.sum_prod_type, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Fin.sum_univ_two, map_add, map_smul, map_smul, (hd j).1, (hd j).2,
        smul_smul, smul_smul]
    rw [hv_exp] at hv_zero
    have hcoord : ∀ j : Fin n, b.repr v (j, 0) * d j = 0 ∧ b.repr v (j, 1) * d j = 0 := fun j ↦ by
      have h0 : b.coord (j, 1) (∑ k : Fin n, ((b.repr v (k, 0) * d k) • b (k, 1) +
          (b.repr v (k, 1) * -d k) • b (k, 0))) = 0 := by rw [hv_zero, map_zero]
      have h1 : b.coord (j, 0) (∑ k : Fin n, ((b.repr v (k, 0) * d k) • b (k, 1) +
          (b.repr v (k, 1) * -d k) • b (k, 0))) = 0 := by rw [hv_zero, map_zero]
      have hterm_val : ∀ (a : Fin 2) (k : Fin n),
          b.coord (j, a) ((b.repr v (k, 0) * d k) • b (k, 1) +
            (b.repr v (k, 1) * -d k) • b (k, 0)) =
          if k = j then (if a = 1 then b.repr v (j, 0) * d j else -(b.repr v (j, 1) * d j))
          else 0 := fun a k ↦ by
        by_cases hkj : k = j
        · subst hkj
          obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
          · simp [map_add, map_smul, Basis.coord_apply]
          · simp [map_add, map_smul, Basis.coord_apply]
        · simp [map_add, map_smul, Basis.coord_apply, hkj]
      rw [map_sum] at h0 h1
      simp only [hterm_val 1, hterm_val 0, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h0 h1
      simp only [Fin.zero_eq_one_iff, Nat.reduceEqDiff, ↓reduceIte, neg_eq_zero] at h1
      exact ⟨h0, h1⟩
    have hv_orth : ∀ j : Fin n, d j = 0 → b.repr v (j, 0) = 0 ∧ b.repr v (j, 1) = 0 :=
      fun j hdj ↦ by
        have hb0 : b (j, 0) ∈ LinearMap.ker (skewEnd ω h) := by
          rw [LinearMap.mem_ker, (hd j).1, hdj, zero_smul]
        have hb1 : b (j, 1) ∈ LinearMap.ker (skewEnd ω h) := by
          rw [LinearMap.mem_ker, (hd j).2, hdj, neg_zero, zero_smul]
        have hw1 : ω v (b (j, 1)) = 0 := ω.mem_orthogonal_iff'.1 hvO (b (j, 1)) hb1
        have hw0 : ω (b (j, 0)) v = 0 := ω.mem_orthogonal_iff.1 hvO (b (j, 0)) hb0
        have hv1 : ω v (b (j, 1)) = b.repr v (j, 0) := by
          conv_lhs => rw [← b.sum_repr v]
          rw [Fintype.sum_prod_type]
          change ω.toBilinForm (∑ k : Fin n, ∑ a : Fin 2, b.repr v (k, a) • b (k, a))
            (b (j, 1)) = b.repr v (j, 0)
          rw [LinearMap.map_sum₂]
          simp only [Fin.sum_univ_two, map_add, LinearMap.add_apply, LinearMap.map_smul₂,
            smul_eq_mul]
          have hpair : ∀ k : Fin n,
              b.repr v (k, 0) * ω.toBilinForm (b (k, 0)) (b (j, 1)) +
              b.repr v (k, 1) * ω.toBilinForm (b (k, 1)) (b (j, 1)) =
              if k = j then b.repr v (j, 0) else 0 := fun k ↦ by
            have h1 : ω.toBilinForm (b (k, 0)) (b (j, 1)) = if k = j then 1 else 0 :=
              hb.apply_fst_snd k j
            have h2 : ω.toBilinForm (b (k, 1)) (b (j, 1)) = 0 := hb.apply_snd_snd k j
            rw [h1, h2]
            by_cases hkj : k = j
            · subst hkj; simp
            · simp [hkj]
          simp_rw [hpair]
          simp
        have hv0 : ω (b (j, 0)) v = b.repr v (j, 1) := by
          conv_lhs => rw [← b.sum_repr v]
          rw [Fintype.sum_prod_type]
          change ω.toBilinForm (b (j, 0))
            (∑ k : Fin n, ∑ a : Fin 2, b.repr v (k, a) • b (k, a)) = b.repr v (j, 1)
          rw [map_sum]
          simp only [Fin.sum_univ_two, map_add, map_smul, smul_eq_mul]
          have hpair : ∀ k : Fin n,
              b.repr v (k, 0) * ω.toBilinForm (b (j, 0)) (b (k, 0)) +
              b.repr v (k, 1) * ω.toBilinForm (b (j, 0)) (b (k, 1)) =
              if k = j then b.repr v (j, 1) else 0 := fun k ↦ by
            have h1 : ω.toBilinForm (b (j, 0)) (b (k, 0)) = 0 := hb.apply_fst_fst j k
            have h2 : ω.toBilinForm (b (j, 0)) (b (k, 1)) = if j = k then 1 else 0 :=
              hb.apply_fst_snd j k
            rw [h1, h2]
            by_cases hkj : k = j
            · subst hkj; simp
            · simp [hkj, Ne.symm hkj]
          simp_rw [hpair]
          simp
        exact ⟨hv1.symm.trans hw1, hv0.symm.trans hw0⟩
    refine b.repr.injective (Finsupp.ext fun ⟨j, a⟩ ↦ ?_)
    rw [map_zero]
    by_cases hdj : d j = 0
    · obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
      · exact (hv_orth j hdj).1
      · exact (hv_orth j hdj).2
    · obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
      · exact (mul_eq_zero.mp (hcoord j).1).resolve_right hdj
      · exact (mul_eq_zero.mp (hcoord j).2).resolve_right hdj
  exact ⟨hsymp_of f μ fun j ↦ ⟨(hact j).1, (hact j).2.1⟩,
    hsymp_of g γ fun j ↦ ⟨(hact j).2.2.1, (hact j).2.2.2⟩⟩

/-- Matrix congruence version of Theorem `simul2` (`L546–561`): two positive semidefinite
`2n × 2n` real matrices `M_A, M_B` whose joint kernel `ker M_A ⊓ ker M_B` is symplectic satisfy
`[J M_A, J M_B] = 0` iff there exists `S ∈ symplecticGroup (Fin n) ℝ` simultaneously reducing
`M_A` and `M_B` to Williamson diagonal matrices with nonnegative diagonal entries. -/
theorem simultaneous_williamson_posSemidef_matrix (n : ℕ)
    {M_A M_B : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hA : M_A.PosSemidef) (hB : M_B.PosSemidef)
    (hK : (matrixSymplecticForm n).IsSymplectic
      (LinearMap.ker M_A.mulVecLin ⊓ LinearMap.ker M_B.mulVecLin)) :
    Commute (Matrix.symplecticJ n * M_A) (Matrix.symplecticJ n * M_B) ↔
      ∃ S ∈ Matrix.symplecticGroup (Fin n) ℝ, ∃ μ γ : Fin n → ℝ,
        (∀ j, 0 ≤ μ j) ∧ (∀ j, 0 ≤ γ j) ∧
        Sᵀ * M_A * S = Matrix.williamsonDiag μ ∧ Sᵀ * M_B * S = Matrix.williamsonDiag γ := by
  have hAsymm : M_A.IsSymm := hA.isHermitian.isSymm
  have hBsymm : M_B.IsSymm := hB.isHermitian.isSymm
  let f := M_A.toBilin'.toQuadraticMap
  let g := M_B.toBilin'.toQuadraticMap
  have hf_nn : ∀ v, 0 ≤ f v := fun v ↦ by
    rw [LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toBilin'_apply']
    simpa using hA.dotProduct_mulVec_nonneg v
  have hg_nn : ∀ v, 0 ≤ g v := fun v ↦ by
    rw [LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toBilin'_apply']
    simpa using hB.dotProduct_mulVec_nonneg v
  have hker_eq : ∀ {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}, M.IsSymm →
      LinearMap.ker (skewEnd (matrixSymplecticForm n) M.toBilin'.toQuadraticMap) =
        LinearMap.ker M.mulVecLin := fun {M} hM ↦ by
    ext v
    rw [skewEnd_toMatrix_eq n hM, LinearMap.mem_ker, LinearMap.mem_ker, Matrix.mulVecLin_apply,
      Matrix.mulVecLin_apply, Matrix.neg_mulVec, neg_eq_zero, ← Matrix.mulVec_mulVec]
    constructor
    · intro hv
      have := congrArg (fun x ↦ (-Matrix.symplecticJ n) *ᵥ x) hv
      simpa [Matrix.mulVec_mulVec, ← Matrix.mul_assoc] using this
    · intro hv; rw [hv, Matrix.mulVec_zero]
  have hKq : (matrixSymplecticForm n).IsSymplectic
      (LinearMap.ker (skewEnd (matrixSymplecticForm n) f) ⊓
        LinearMap.ker (skewEnd (matrixSymplecticForm n) g)) := by
    rw [hker_eq hAsymm, hker_eq hBsymm]; exact hK
  constructor
  · intro hcomm
    obtain ⟨m, b, μ, γ, hb, hμ, hγ, _, hf_eq, hg_eq⟩ :=
      (simultaneous_williamson_posSemidef (matrixSymplecticForm n) hf_nn hg_nn hKq).1
        ((lem5_matrix_remark n hAsymm hBsymm).1 hcomm)
    obtain ⟨rfl, hS_symp, hS_eq⟩ := symplecticMatrix_of_darbouxBasis b hb
    exact ⟨_, hS_symp, μ, γ, hμ, hγ, hS_eq M_A μ hAsymm hf_eq, hS_eq M_B γ hBsymm hg_eq⟩
  · rintro ⟨S, hS, μ, γ, _, _, hSA, hSB⟩
    exact commute_symplecticJ_mul_of_williamsonDiag hS hSA hSB

end SimultaneousPosSemidef

/-! ### 5. Jordan Block Counterexample (`L565–582`) -/

section JordanBlockCounterexample

private lemma upperJordanBlock_eq_jordanFormBlock (r : ℕ) (μ : ℝ) :
    Matrix.upperJordanBlock r μ = Matrix.jordanFormBlock μ r := by
  ext i j
  simp [Matrix.upperJordanBlock_apply, Matrix.jordanFormBlock_apply]

/-- **Example (`L565–582`)**: for `n ≥ 3`, the nilpotent Jordan block `J = upperJordanBlock n 0`
commutes with `J ^ 2`, yet `J` and `J ^ 2` are NOT simultaneously Jordanizable by any invertible
matrix `P : (Matrix (Fin n) (Fin n) ℝ)ˣ`. -/
theorem jordanBlock_not_simultaneously_jordanizable {n : ℕ} (hn : 3 ≤ n) :
    let J : Matrix (Fin n) (Fin n) ℝ := Matrix.upperJordanBlock n 0
    Commute J (J ^ 2) ∧
      ¬ ∃ (P : (Matrix (Fin n) (Fin n) ℝ)ˣ) (p₁ p₂ : ℕ)
          (r₁ : Fin p₁ → ℕ) (μ₁ : Fin p₁ → ℝ) (hsum₁ : ∑ i, r₁ i = n)
          (r₂ : Fin p₂ → ℕ) (μ₂ : Fin p₂ → ℝ) (hsum₂ : ∑ i, r₂ i = n),
          (∀ i, 0 < r₁ i) ∧ (∀ i, 0 < r₂ i) ∧
          (P⁻¹ : Matrix (Fin n) (Fin n) ℝ) * J * (P : Matrix (Fin n) (Fin n) ℝ) =
            Matrix.jordanNormalMatrix r₁ μ₁ hsum₁ ∧
          (P⁻¹ : Matrix (Fin n) (Fin n) ℝ) * (J ^ 2) * (P : Matrix (Fin n) (Fin n) ℝ) =
            Matrix.jordanNormalMatrix r₂ μ₂ hsum₂ := by
  intro J
  refine ⟨Commute.pow_right (Commute.refl J) 2, ?_⟩
  rintro ⟨P, p₁, p₂, r₁, μ₁, hsum₁, r₂, μ₂, hsum₂, hr₁, hr₂, hJ1, hJ2⟩
  have hsim1 : Matrix.IsSimilar J (Matrix.jordanNormalMatrix r₁ μ₁ hsum₁) :=
    Matrix.isSimilar_iff.2 ⟨P⁻¹, by simpa using hJ1⟩
  obtain ⟨e, he⟩ := Matrix.IsSimilar.linearEquiv_conj.1 hsim1
  have hjb_eq : Module.End.jordanBlocks
      (Matrix.toLin' (Matrix.jordanNormalMatrix r₁ μ₁ hsum₁)) =
      Module.End.jordanBlocks (Matrix.toLin' J) := by
    change Module.End.jordanBlocks (Matrix.jordanNormalMatrix r₁ μ₁ hsum₁).mulVecLin =
      Module.End.jordanBlocks J.mulVecLin
    rw [← he, Module.End.jordanBlocks_conj]
  have hjb_J : Module.End.jordanBlocks (Matrix.toLin' J) = {(0, n)} := by
    rw [show J = Matrix.jordanFormBlock (0 : ℝ) n from upperJordanBlock_eq_jordanFormBlock n 0]
    exact Matrix.jordanBlocks_toLin'_jordanFormBlock_of_pos 0 (by omega)
  have hjb_nf : ∀ {p : ℕ} (r : Fin p → ℕ) (μ : Fin p → ℝ) (hsum : ∑ i, r i = n),
      (∀ i, 0 < r i) →
      Module.End.jordanBlocks (Matrix.toLin' (Matrix.jordanNormalMatrix r μ hsum)) =
        ∑ i : Fin p, {(μ i, r i)} := fun {p} r μ hsum hr ↦ by
    let eIdx := finSigmaFinEquiv.trans (finCongr hsum)
    have hreidx : Matrix.jordanNormalMatrix r μ hsum =
        (Matrix.blockDiagonal' fun i ↦ Matrix.jordanFormBlock (μ i) (r i)).reindex eIdx eIdx := by
      rw [Matrix.jordanNormalMatrix_def, Matrix.sigmaBlockDiag_def]
      simp_rw [upperJordanBlock_eq_jordanFormBlock]
      rfl
    have htoLin : Matrix.toLin' (Matrix.jordanNormalMatrix r μ hsum) =
        (LinearEquiv.funCongrLeft ℝ ℝ eIdx.symm).conj
          (Matrix.toLin' (Matrix.blockDiagonal' fun i ↦ Matrix.jordanFormBlock (μ i) (r i))) := by
      rw [hreidx, Matrix.toLin'_reindex]
      ext x i
      rfl
    rw [htoLin, Module.End.jordanBlocks_conj, Matrix.jordanBlocks_blockDiagonal']
    exact Finset.sum_congr rfl fun i _ ↦
      Matrix.jordanBlocks_toLin'_jordanFormBlock_of_pos (μ i) (hr i)
  have hms : (∑ i : Fin p₁, ({(μ₁ i, r₁ i)} : Multiset (ℝ × ℕ))) = {(0, n)} := by
    rw [← hjb_nf r₁ μ₁ hsum₁ hr₁, hjb_eq, hjb_J]
  have hp₁ : p₁ = 1 := by
    have hcard := congrArg Multiset.card hms
    simp only [Multiset.card_sum, Multiset.card_singleton, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one] at hcard
    exact hcard
  subst hp₁
  have hpair_eq : ({(μ₁ 0, r₁ 0)} : Multiset (ℝ × ℕ)) = {(0, n)} := by
    simpa [Finset.univ_unique] using hms
  have h0_mem : (μ₁ 0, r₁ 0) ∈ ({(0, n)} : Multiset (ℝ × ℕ)) :=
    hpair_eq ▸ Multiset.mem_singleton_self _
  have hμ0 : μ₁ 0 = 0 := congrArg Prod.fst (Multiset.mem_singleton.1 h0_mem)
  have hnf_eq : Matrix.jordanNormalMatrix r₁ μ₁ hsum₁ = J := by
    rw [Matrix.jordanNormalMatrix_fin_one, hμ0]
  rw [hnf_eq] at hJ1
  have hJ2_eq : Matrix.jordanNormalMatrix r₂ μ₂ hsum₂ = J ^ 2 := by
    have hsq : ((P⁻¹ : Matrix (Fin n) (Fin n) ℝ) * J * (P : Matrix (Fin n) (Fin n) ℝ)) ^ 2 =
        (P⁻¹ : Matrix (Fin n) (Fin n) ℝ) * (J ^ 2) * (P : Matrix (Fin n) (Fin n) ℝ) := by
      have hPP : (P : Matrix (Fin n) (Fin n) ℝ) * (P⁻¹ : Matrix (Fin n) (Fin n) ℝ) = 1 :=
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp P.isUnit)
      calc ((P⁻¹ : Matrix (Fin n) (Fin n) ℝ) * J * (P : Matrix (Fin n) (Fin n) ℝ)) ^ 2
          = ((P⁻¹ : Matrix (Fin n) (Fin n) ℝ) * J * (P : Matrix (Fin n) (Fin n) ℝ)) *
              ((P⁻¹ : Matrix (Fin n) (Fin n) ℝ) * J * (P : Matrix (Fin n) (Fin n) ℝ)) := sq _
        _ = (P⁻¹ : Matrix (Fin n) (Fin n) ℝ) * J *
              ((P : Matrix (Fin n) (Fin n) ℝ) * (P⁻¹ : Matrix (Fin n) (Fin n) ℝ)) * J *
              (P : Matrix (Fin n) (Fin n) ℝ) := by simp only [Matrix.mul_assoc]
        _ = (P⁻¹ : Matrix (Fin n) (Fin n) ℝ) * (J ^ 2) * (P : Matrix (Fin n) (Fin n) ℝ) := by
            rw [hPP, Matrix.mul_one, sq]; simp only [Matrix.mul_assoc]
    rw [hJ1] at hsq
    rw [← hJ2, ← hsq]
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨2, by omega⟩
  have hJ2_entry : (J ^ 2) a b = 1 := by
    rw [show J = Matrix.upperJordanBlock n 0 from rfl, Matrix.upperJordanBlock_pow_apply]
    simp [a, b]
  have hnf_entry : Matrix.jordanNormalMatrix r₂ μ₂ hsum₂ a b = 0 := by
    rw [Matrix.jordanNormalMatrix_apply]
    dsimp only
    set e := finSigmaFinEquiv.trans (finCongr hsum₂)
    split_ifs with hblock
    · have ha_val : (a : ℕ) =
          ∑ t : Fin (e.symm a).1, r₂ (Fin.castLE (e.symm a).1.2.le t) + ((e.symm a).2 : ℕ) := by
        conv_lhs => rw [← e.apply_symm_apply a]
        exact finSigmaFinEquiv_apply _
      have hb_val : (b : ℕ) =
          ∑ t : Fin (e.symm b).1, r₂ (Fin.castLE (e.symm b).1.2.le t) + ((e.symm b).2 : ℕ) := by
        conv_lhs => rw [← e.apply_symm_apply b]
        exact finSigmaFinEquiv_apply _
      have hpref : ∀ {x y : Fin p₂}, x = y →
          ∑ t : Fin x, r₂ (Fin.castLE x.2.le t) = ∑ t : Fin y, r₂ (Fin.castLE y.2.le t) := by
        rintro x y rfl; rfl
      have hdiff : ((e.symm b).2 : ℕ) = ((e.symm a).2 : ℕ) + 2 := by
        have hsum_eq := hpref hblock
        have ha0 : (a : ℕ) = 0 := rfl
        have hb2 : (b : ℕ) = 2 := rfl
        omega
      refine Matrix.upperJordanBlock_apply_of_ne (r₂ (e.symm a).1) (μ₂ (e.symm a).1) ?_ ?_
      · intro heq
        have hval := congrArg Fin.val heq
        dsimp only [Fin.val_cast] at hval
        omega
      · simp only [Fin.val_cast]
        omega
    · rfl
  rw [hJ2_eq, hJ2_entry] at hnf_entry
  exact one_ne_zero hnf_entry

end JordanBlockCounterexample

/-! ### 6. Orthosymplectic Williamson Characterization (Corollary `3.4`, `L585–590`) -/

section Orthosymplectic

/-- **Corollary `3.4` (`L585–590`)**: a symmetric positive definite `2n × 2n` real matrix `M`
commutes with `Matrix.symplecticJ n` if and only if it is diagonalized by an orthosymplectic
matrix `K ∈ Matrix.symplecticGroup (Fin n) ℝ` and `K ∈ Matrix.orthogonalGroup (Fin n ⊕ Fin n) ℝ`. -/
theorem orthosymplectic_williamson_iff_commute_symplecticJ (n : ℕ)
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM : M.PosDef) :
    Commute (Matrix.symplecticJ n) M ↔
      ∃ K, K ∈ Matrix.symplecticGroup (Fin n) ℝ ∧
        K ∈ Matrix.orthogonalGroup (Fin n ⊕ Fin n) ℝ ∧
        ∃ d : Fin n → ℝ, (∀ i, 0 < d i) ∧ Kᵀ * M * K = Matrix.williamsonDiag d := by
  constructor
  · intro hcomm
    have hJ1 : Commute (Matrix.symplecticJ n * M) (Matrix.symplecticJ n * 1) := by
      rw [Matrix.mul_one, Commute, SemiconjBy, Matrix.mul_assoc, ← hcomm.eq]
    obtain ⟨K, hK_symp, μ, γ, hμ, hγ, hKM, hK1⟩ :=
      (simultaneous_williamson_posDef_matrix n hM Matrix.PosDef.one).1 hJ1
    have hK_mul : K * Matrix.symplecticJ n * Kᵀ = Matrix.symplecticJ n :=
      Matrix.mem_symplecticGroup_iff_mul_symplecticJ_mul_transpose.mp hK_symp
    have hKT_symp : Kᵀ * Matrix.symplecticJ n * K = Matrix.symplecticJ n :=
      Matrix.mem_symplecticGroup_iff_transpose_mul_symplecticJ_mul.mp hK_symp
    have hKK_eq : Kᵀ * K = Matrix.williamsonDiag γ := by simpa using hK1
    have hW_symp : (Matrix.williamsonDiag γ)ᵀ * Matrix.symplecticJ n *
        Matrix.williamsonDiag γ = Matrix.symplecticJ n := by
      rw [← hKK_eq, Matrix.transpose_mul, Matrix.transpose_transpose]
      calc (Kᵀ * K) * Matrix.symplecticJ n * (Kᵀ * K)
          = Kᵀ * (K * Matrix.symplecticJ n * Kᵀ) * K := by simp only [Matrix.mul_assoc]
        _ = Kᵀ * Matrix.symplecticJ n * K := by rw [hK_mul]
        _ = Matrix.symplecticJ n := hKT_symp
    have hW_sq : Matrix.williamsonDiag (fun i ↦ γ i * γ i) = 1 := by
      have h1 : Matrix.williamsonDiag γ * Matrix.williamsonDiag γ * Matrix.symplecticJ n =
          Matrix.symplecticJ n := by
        rw [Matrix.williamsonDiag_transpose] at hW_symp
        rwa [Matrix.mul_assoc, ← (Matrix.commute_williamsonDiag_symplecticJ γ).eq,
          ← Matrix.mul_assoc] at hW_symp
      have h2 := congrArg (fun X ↦ X * (-Matrix.symplecticJ n)) h1
      simpa [Matrix.mul_assoc, Matrix.williamsonDiag_mul] using h2
    have hγ_one : ∀ i, γ i = 1 := fun i ↦ by
      have hi := congr_fun₂ hW_sq (Sum.inl i) (Sum.inl i)
      simp only [Matrix.williamsonDiag_eq_diagonal_sumElim, Matrix.diagonal_apply_eq,
        Sum.elim_inl, Matrix.one_apply_eq] at hi
      nlinarith [hγ i]
    have hK_orth : K ∈ Matrix.orthogonalGroup (Fin n ⊕ Fin n) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff', hKK_eq, show γ = fun _ ↦ 1 from funext hγ_one,
        Matrix.williamsonDiag_one]
    exact ⟨K, hK_symp, hK_orth, μ, hμ, hKM⟩
  · rintro ⟨K, hK_symp, hK_orth, d, _, hKM⟩
    have hK_comm : Commute K (Matrix.symplecticJ n) :=
      Matrix.commute_symplecticJ_of_mem_symplecticGroup_of_mem_orthogonalGroup hK_symp hK_orth
    have hKKT : K * Kᵀ = 1 := by
      rw [Matrix.mem_orthogonalGroup_iff] at hK_orth; exact hK_orth
    have hKTK : Kᵀ * K = 1 := by
      rw [Matrix.mem_orthogonalGroup_iff'] at hK_orth; exact hK_orth
    have hM_eq : M = K * Matrix.williamsonDiag d * Kᵀ := by
      rw [← hKM, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hKKT, Matrix.one_mul, Matrix.mul_assoc,
        hKKT, Matrix.mul_one]
    have hKT_comm : Commute Kᵀ (Matrix.symplecticJ n) := by
      rw [Commute, SemiconjBy]
      calc Kᵀ * Matrix.symplecticJ n
          = Kᵀ * Matrix.symplecticJ n * (K * Kᵀ) := by rw [hKKT, Matrix.mul_one]
        _ = Kᵀ * (Matrix.symplecticJ n * K) * Kᵀ := by simp only [Matrix.mul_assoc]
        _ = (Kᵀ * K) * Matrix.symplecticJ n * Kᵀ := by
            rw [← hK_comm.eq]; simp only [Matrix.mul_assoc]
        _ = Matrix.symplecticJ n * Kᵀ := by rw [hKTK, Matrix.one_mul]
    rw [hM_eq, Commute, SemiconjBy]
    calc Matrix.symplecticJ n * (K * Matrix.williamsonDiag d * Kᵀ)
        = (Matrix.symplecticJ n * K) * Matrix.williamsonDiag d * Kᵀ := by
          simp only [Matrix.mul_assoc]
      _ = K * (Matrix.symplecticJ n * Matrix.williamsonDiag d) * Kᵀ := by
          rw [← hK_comm.eq]; simp only [Matrix.mul_assoc]
      _ = K * Matrix.williamsonDiag d * (Matrix.symplecticJ n * Kᵀ) := by
          rw [← (Matrix.commute_williamsonDiag_symplecticJ d).eq]; simp only [Matrix.mul_assoc]
      _ = (K * Matrix.williamsonDiag d * Kᵀ) * Matrix.symplecticJ n := by
          rw [← hKT_comm.eq]; simp only [Matrix.mul_assoc]

/-- Canonical `hM.symplecticEigenvalues` formulation of Corollary `3.4` from `PaperLib`. -/
theorem orthosymplectic_williamson_symplecticEigenvalues_iff (n : ℕ)
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM : M.PosDef) :
    Commute (Matrix.symplecticJ n) M ↔
      ∃ K, K ∈ Matrix.symplecticGroup (Fin n) ℝ ∧
        K ∈ Matrix.orthogonalGroup (Fin n ⊕ Fin n) ℝ ∧
        Kᵀ * M * K = Matrix.williamsonDiag hM.symplecticEigenvalues := by
  rw [Commute.symm_iff, Matrix.PosDef.commute_symplecticJ_iff_exists_orthosymplectic hM]

end Orthosymplectic

/-! ### 7. Commutator of Symplectic Fractional Powers (`L596–603`) -/

section FractionalPowers

private lemma exists_simultaneous_orthogonal_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef) (hAB : Commute A B) :
    ∃ U ∈ Matrix.unitaryGroup ι ℝ, ∃ α β : ι → ℝ,
      (∀ i, 0 < α i) ∧ (∀ i, 0 < β i) ∧
      A = U * Matrix.diagonal α * star U ∧ B = U * Matrix.diagonal β * star U := by
  let E := EuclideanSpace ℝ ι
  let TA := Matrix.toEuclideanLin A
  let TB := Matrix.toEuclideanLin B
  have hTA : TA.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian
  have hTB : TB.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hB.isHermitian
  have hTAB : Commute TA TB := by
    rw [Commute, SemiconjBy, Module.End.mul_eq_comp, Module.End.mul_eq_comp]
    dsimp only [TA, TB]
    simpa only [← Matrix.toLpLin_mul_same] using congrArg Matrix.toEuclideanLin hAB.eq
  let V : ℝ × ℝ → Submodule ℝ E :=
    fun p ↦ Module.End.eigenspace TA p.2 ⊓ Module.End.eigenspace TB p.1
  have hV : DirectSum.IsInternal V := hTA.directSum_isInternal_of_commute hTB hTAB
  have hO := LinearMap.IsSymmetric.orthogonalFamily_eigenspace_inf_eigenspace hTA hTB
  let J := {p : ℝ × ℝ // V p ≠ ⊥}
  let _ : Fintype J := hV.submodule_iSupIndep.fintypeNeBotOfFiniteDimensional
  have hVJ : DirectSum.IsInternal fun p : J ↦ V p.1 := DirectSum.isInternal_ne_bot_iff.mpr hV
  have hOJ := hO.comp (Subtype.val_injective (p := fun p : ℝ × ℝ ↦ V p ≠ ⊥))
  have hfin : Module.finrank ℝ E = Fintype.card ι := finrank_euclideanSpace
  let b0 := hVJ.subordinateOrthonormalBasis hfin hOJ
  let eFin := Fintype.equivFin ι
  let b : OrthonormalBasis ι ℝ E := b0.reindex eFin.symm
  let idx : ι → J := fun i ↦ hVJ.subordinateOrthonormalBasisIndex hfin (eFin i) hOJ
  let α : ι → ℝ := fun i ↦ (idx i).1.2
  let β : ι → ℝ := fun i ↦ (idx i).1.1
  have hEigA : ∀ i : ι, TA (b i) = α i • b i := fun i ↦ by
    have hmem := hVJ.subordinateOrthonormalBasis_subordinate hfin (eFin i) hOJ
    change b0 (eFin i) ∈ V (idx i).1 at hmem
    have hmem' : b i ∈ Module.End.eigenspace TA (α i) := by
      rw [OrthonormalBasis.reindex_apply, Equiv.symm_symm]
      exact hmem.1
    exact Module.End.mem_eigenspace_iff.1 hmem'
  have hEigB : ∀ i : ι, TB (b i) = β i • b i := fun i ↦ by
    have hmem := hVJ.subordinateOrthonormalBasis_subordinate hfin (eFin i) hOJ
    change b0 (eFin i) ∈ V (idx i).1 at hmem
    have hmem' : b i ∈ Module.End.eigenspace TB (β i) := by
      rw [OrthonormalBasis.reindex_apply, Equiv.symm_symm]
      exact hmem.2
    exact Module.End.mem_eigenspace_iff.1 hmem'
  have hα_pos : ∀ i, 0 < α i := fun i ↦ by
    have hpos : 0 < ⟪b i, TA (b i)⟫_ℝ := by
      have hne : (b i).ofLp ≠ 0 := fun h0 ↦ b.toBasis.ne_zero i (PiLp.ext fun j ↦ congr_fun h0 j)
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      simpa only [TA, Matrix.toLpLin_apply, WithLp.ofLp_toLp, star_trivial] using
        hA.dotProduct_mulVec_pos hne
    rw [hEigA i, inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one,
      one_pow, mul_one] at hpos
    exact hpos
  have hβ_pos : ∀ i, 0 < β i := fun i ↦ by
    have hpos : 0 < ⟪b i, TB (b i)⟫_ℝ := by
      have hne : (b i).ofLp ≠ 0 := fun h0 ↦ b.toBasis.ne_zero i (PiLp.ext fun j ↦ congr_fun h0 j)
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      simpa only [TB, Matrix.toLpLin_apply, WithLp.ofLp_toLp, star_trivial] using
        hB.dotProduct_mulVec_pos hne
    rw [hEigB i, inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one,
      one_pow, mul_one] at hpos
    exact hpos
  let s := (EuclideanSpace.basisFun ι ℝ).toBasis
  let U := s.toMatrix b.toBasis
  have hU : U ∈ Matrix.unitaryGroup ι ℝ :=
    (EuclideanSpace.basisFun ι ℝ).toMatrix_orthonormalBasis_mem_unitary b
  have hU_star : star U = b.toBasis.toMatrix s := by
    rw [← Matrix.mul_one (star U), ← s.toMatrix_mul_toMatrix_flip b.toBasis, ← Matrix.mul_assoc,
      Matrix.mem_unitaryGroup_iff'.mp hU, Matrix.one_mul]
  have hUU : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hdiag : ∀ (M : Matrix ι ι ℝ) (T : Module.End ℝ E) (d : ι → ℝ),
      T = Matrix.toEuclideanLin M → (∀ i, T (b i) = d i • b i) →
      M = U * Matrix.diagonal d * star U := fun M T d hTM hTd ↦ by
    have hM_eq : M = LinearMap.toMatrix s s T := by
      rw [hTM, Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]
    have hconj : star U * M * U = Matrix.diagonal d := by
      rw [hU_star, hM_eq, basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix]
      ext i j
      by_cases hij : i = j <;> simp [LinearMap.toMatrix_apply, hTd, hij]
    calc M = (U * star U) * M * (U * star U) := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
      _ = U * (star U * M * U) * star U := by simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal d * star U := by rw [hconj]
  exact ⟨U, hU, α, β, hα_pos, hβ_pos, hdiag A TA α rfl hEigA, hdiag B TB β rfl hEigB⟩

private lemma rpow_diagonal_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) (t : ℝ) :
    (Matrix.diagonal d) ^ t = Matrix.diagonal (fun i ↦ d i ^ t) := by
  simpa only [RCLike.ofReal_real_eq_id, id_eq] using Matrix.rpow_diagonal_ofReal (𝕜 := ℝ) hd t

/-- **Theorem (`L596–603`)**: if `A, B` are `2n × 2n` real symmetric positive definite matrices
satisfying `[A, B] = 0` and `[J A, J B] = 0`, then `[J A ^ s, J B ^ s] = 0` for all `s : ℝ`. -/
theorem commute_symplecticJ_rpow (n : ℕ)
    {A B : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) (hAB : Commute A B)
    (hJAB : Commute (Matrix.symplecticJ n * A) (Matrix.symplecticJ n * B)) (s : ℝ) :
    Commute (Matrix.symplecticJ n * A ^ s) (Matrix.symplecticJ n * B ^ s) := by
  obtain ⟨U, hU, α, β, hα, hβ, hA_eq, hB_eq⟩ :=
    exists_simultaneous_orthogonal_diag hA hB hAB
  have hU' : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hUU : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hBinv_eq : B⁻¹ = U * Matrix.diagonal (fun i ↦ (β i)⁻¹) * star U := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hB_eq]
    calc (U * Matrix.diagonal β * star U) * (U * Matrix.diagonal (fun i ↦ (β i)⁻¹) * star U)
        = U * (Matrix.diagonal β * (star U * U) * Matrix.diagonal (fun i ↦ (β i)⁻¹)) *
            star U := by simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i ↦ β i * (β i)⁻¹)) * star U := by
          rw [hU', Matrix.mul_one, Matrix.diagonal_mul_diagonal]
      _ = U * 1 * star U := by
          rw [← Matrix.diagonal_one]; congr 2
          exact congrArg Matrix.diagonal (funext fun i ↦ mul_inv_cancel₀ (hβ i).ne')
      _ = 1 := by rw [Matrix.mul_one, hUU]
  have hABinv_eq : A * B⁻¹ = U * Matrix.diagonal (fun i ↦ α i * (β i)⁻¹) * star U := by
    rw [hA_eq, hBinv_eq]
    calc (U * Matrix.diagonal α * star U) * (U * Matrix.diagonal (fun i ↦ (β i)⁻¹) * star U)
        = U * (Matrix.diagonal α * (star U * U) * Matrix.diagonal (fun i ↦ (β i)⁻¹)) *
            star U := by simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i ↦ α i * (β i)⁻¹) * star U := by
          rw [hU', Matrix.mul_one, Matrix.diagonal_mul_diagonal]
  have hABinv_pos : (A * B⁻¹).PosDef := by
    rw [hABinv_eq]
    have hd_pos : (Matrix.diagonal (fun i ↦ α i * (β i)⁻¹)).PosDef :=
      Matrix.PosDef.diagonal fun i ↦ mul_pos (hα i) (inv_pos.2 (hβ i))
    have hUstar : IsUnit Uᴴ := by
      refine ⟨⟨Uᴴ, U, ?_, ?_⟩, rfl⟩
      · simpa [Matrix.star_eq_conjTranspose] using hU'
      · simpa [Matrix.star_eq_conjTranspose] using hUU
    have heq : U * Matrix.diagonal (fun i ↦ α i * (β i)⁻¹) * star U =
        (Uᴴ)ᴴ * Matrix.diagonal (fun i ↦ α i * (β i)⁻¹) * Uᴴ := by
      rw [Matrix.conjTranspose_conjTranspose, Matrix.star_eq_conjTranspose]
    rw [heq]
    exact hd_pos.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hUstar)
  have hB_unit : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit
  have hBB : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B hB_unit
  have hB'B : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B hB_unit
  have hcomm_A_Binv : Commute A B⁻¹ := by
    rw [Commute, SemiconjBy]
    calc A * B⁻¹ = (B⁻¹ * B) * A * B⁻¹ := by rw [hB'B, Matrix.one_mul]
      _ = B⁻¹ * (B * A) * B⁻¹ := by simp only [Matrix.mul_assoc]
      _ = B⁻¹ * (A * B) * B⁻¹ := by rw [hAB.eq]
      _ = B⁻¹ * A * (B * B⁻¹) := by simp only [Matrix.mul_assoc]
      _ = B⁻¹ * A := by rw [hBB, Matrix.mul_one]
  have hcomm_ABinv_J : Commute (Matrix.symplecticJ n) (A * B⁻¹) := by
    have hAJB : A * Matrix.symplecticJ n * B = B * Matrix.symplecticJ n * A := by
      have h0 := congrArg (fun X ↦ Matrix.symplecticJ n * X) hJAB.eq
      simpa only [← Matrix.mul_assoc, Matrix.symplecticJ_mul_symplecticJ,
        Matrix.neg_mul, Matrix.one_mul, neg_inj] using h0
    have h1 : B⁻¹ * A * Matrix.symplecticJ n = Matrix.symplecticJ n * A * B⁻¹ := by
      calc B⁻¹ * A * Matrix.symplecticJ n
          = B⁻¹ * (A * Matrix.symplecticJ n * (B * B⁻¹)) := by
            rw [hBB, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = B⁻¹ * (B * Matrix.symplecticJ n * A) * B⁻¹ := by
            simp only [Matrix.mul_assoc, ← hAJB]
        _ = (B⁻¹ * B) * Matrix.symplecticJ n * A * B⁻¹ := by simp only [Matrix.mul_assoc]
        _ = Matrix.symplecticJ n * A * B⁻¹ := by rw [hB'B, Matrix.one_mul]
    rw [Commute, SemiconjBy, ← Matrix.mul_assoc, ← h1, ← hcomm_A_Binv.eq]
  have hAs_eq : A ^ s = U * Matrix.diagonal (fun i ↦ α i ^ s) * star U := by
    have hd_nn : (Matrix.diagonal α).PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ (hα i).le
    have hr := hd_nn.rpow_unitary_conj hU s
    rw [← Matrix.star_eq_conjTranspose] at hr
    rw [hA_eq, hr, rpow_diagonal_real (fun i ↦ (hα i).le) s]
  have hBs_eq : B ^ s = U * Matrix.diagonal (fun i ↦ β i ^ s) * star U := by
    have hd_nn : (Matrix.diagonal β).PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ (hβ i).le
    have hr := hd_nn.rpow_unitary_conj hU s
    rw [← Matrix.star_eq_conjTranspose] at hr
    rw [hB_eq, hr, rpow_diagonal_real (fun i ↦ (hβ i).le) s]
  have hBns_eq : B ^ (-s) = U * Matrix.diagonal (fun i ↦ β i ^ (-s)) * star U := by
    have hd_nn : (Matrix.diagonal β).PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ (hβ i).le
    have hr := hd_nn.rpow_unitary_conj hU (-s)
    rw [← Matrix.star_eq_conjTranspose] at hr
    rw [hB_eq, hr, rpow_diagonal_real (fun i ↦ (hβ i).le) (-s)]
  have hABinv_s : (A * B⁻¹) ^ s = A ^ s * B ^ (-s) := by
    have hd_nn : (Matrix.diagonal (fun i ↦ α i * (β i)⁻¹)).PosSemidef :=
      Matrix.PosSemidef.diagonal fun i ↦ mul_nonneg (hα i).le (inv_nonneg.2 (hβ i).le)
    have hr := hd_nn.rpow_unitary_conj hU s
    rw [← Matrix.star_eq_conjTranspose] at hr
    rw [hABinv_eq, hr,
      rpow_diagonal_real (fun i ↦ mul_nonneg (hα i).le (inv_nonneg.2 (hβ i).le)) s,
      hAs_eq, hBns_eq]
    calc U * Matrix.diagonal (fun i ↦ (α i * (β i)⁻¹) ^ s) * star U
        = U * Matrix.diagonal (fun i ↦ α i ^ s * β i ^ (-s)) * star U := by
          congr 2; ext i j; by_cases hij : i = j
          · subst hij
            simp only [Matrix.diagonal_apply_eq]
            rw [Real.mul_rpow (hα i).le (inv_nonneg.2 (hβ i).le), Real.inv_rpow (hβ i).le,
              ← Real.rpow_neg (hβ i).le]
          · simp [hij]
      _ = (U * Matrix.diagonal (fun i ↦ α i ^ s) * star U) *
            (U * Matrix.diagonal (fun i ↦ β i ^ (-s)) * star U) := by
          calc U * Matrix.diagonal (fun i ↦ α i ^ s * β i ^ (-s)) * star U
              = U * (Matrix.diagonal (fun i ↦ α i ^ s) * (star U * U) *
                  Matrix.diagonal (fun i ↦ β i ^ (-s))) * star U := by
                rw [hU', Matrix.mul_one, Matrix.diagonal_mul_diagonal]
            _ = _ := by simp only [Matrix.mul_assoc]
  have hcomm_As_Bns : Commute (A ^ s) (B ^ (-s)) := by
    rw [hAs_eq, hBns_eq, Commute, SemiconjBy]
    have hdm : Matrix.diagonal (fun i ↦ α i ^ s) * Matrix.diagonal (fun i ↦ β i ^ (-s)) =
        Matrix.diagonal (fun i ↦ β i ^ (-s)) * Matrix.diagonal (fun i ↦ α i ^ s) := by
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1; ext i; exact mul_comm _ _
    calc (U * Matrix.diagonal (fun i ↦ α i ^ s) * star U) *
          (U * Matrix.diagonal (fun i ↦ β i ^ (-s)) * star U)
        = U * (Matrix.diagonal (fun i ↦ α i ^ s) * (star U * U) *
            Matrix.diagonal (fun i ↦ β i ^ (-s))) * star U := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i ↦ β i ^ (-s)) * (star U * U) *
            Matrix.diagonal (fun i ↦ α i ^ s)) * star U := by
          simp_rw [hU', Matrix.mul_one]; rw [hdm]
      _ = (U * Matrix.diagonal (fun i ↦ β i ^ (-s)) * star U) *
            (U * Matrix.diagonal (fun i ↦ α i ^ s) * star U) := by
          simp only [Matrix.mul_assoc]
  have hBs_Bns : B ^ s * B ^ (-s) = 1 := by
    rw [hBs_eq, hBns_eq]
    calc (U * Matrix.diagonal (fun i ↦ β i ^ s) * star U) *
          (U * Matrix.diagonal (fun i ↦ β i ^ (-s)) * star U)
        = U * (Matrix.diagonal (fun i ↦ β i ^ s) * (star U * U) *
            Matrix.diagonal (fun i ↦ β i ^ (-s))) * star U := by
          simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i ↦ β i ^ s * β i ^ (-s)) * star U := by
          rw [hU', Matrix.mul_one, Matrix.diagonal_mul_diagonal]
      _ = U * 1 * star U := by
          rw [← Matrix.diagonal_one]; congr 2
          exact congrArg Matrix.diagonal (funext fun i ↦ by
            rw [← Real.rpow_add (hβ i), add_neg_cancel, Real.rpow_zero])
      _ = 1 := by rw [Matrix.mul_one, hUU]
  have hBns_Bs : B ^ (-s) * B ^ s = 1 := by
    rw [hBs_eq, hBns_eq]
    calc (U * Matrix.diagonal (fun i ↦ β i ^ (-s)) * star U) *
          (U * Matrix.diagonal (fun i ↦ β i ^ s) * star U)
        = U * (Matrix.diagonal (fun i ↦ β i ^ (-s)) * (star U * U) *
            Matrix.diagonal (fun i ↦ β i ^ s)) * star U := by
          simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i ↦ β i ^ (-s) * β i ^ s) * star U := by
          rw [hU', Matrix.mul_one, Matrix.diagonal_mul_diagonal]
      _ = U * 1 * star U := by
          rw [← Matrix.diagonal_one]; congr 2
          exact congrArg Matrix.diagonal (funext fun i ↦ by
            rw [← Real.rpow_add (hβ i), neg_add_cancel, Real.rpow_zero])
      _ = 1 := by rw [Matrix.mul_one, hUU]
  obtain ⟨K, hK_symp, hK_orth, d, hd_pos, hKAB⟩ :=
    (orthosymplectic_williamson_iff_commute_symplecticJ n hABinv_pos).1 hcomm_ABinv_J
  have hK_unit : K ∈ Matrix.unitaryGroup (Fin n ⊕ Fin n) ℝ := hK_orth
  have hKKT : K * Kᵀ = 1 := by
    rw [Matrix.mem_orthogonalGroup_iff] at hK_orth; exact hK_orth
  have hKTK : Kᵀ * K = 1 := by
    rw [Matrix.mem_orthogonalGroup_iff'] at hK_orth; exact hK_orth
  have hABinv_K : A * B⁻¹ = K * Matrix.williamsonDiag d * Kᴴ := by
    have : Kᴴ = Kᵀ := rfl
    rw [this, ← hKAB, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hKKT, Matrix.one_mul,
      Matrix.mul_assoc, hKKT, Matrix.mul_one]
  have hABinv_s_K : Kᵀ * ((A * B⁻¹) ^ s) * K =
      Matrix.williamsonDiag (fun i ↦ d i ^ s) := by
    have hW_nn : (Matrix.williamsonDiag d).PosSemidef := by
      rw [Matrix.williamsonDiag_eq_diagonal_sumElim, Matrix.posSemidef_diagonal_iff]
      rintro (i | i) <;> exact (hd_pos i).le
    rw [hABinv_K, hW_nn.rpow_unitary_conj hK_unit s,
      Matrix.rpow_williamsonDiag (fun i ↦ (hd_pos i).le) s]
    have hK_star : Kᴴ = Kᵀ := rfl
    rw [hK_star]
    calc Kᵀ * (K * Matrix.williamsonDiag (fun i ↦ d i ^ s) * Kᵀ) * K
        = (Kᵀ * K) * Matrix.williamsonDiag (fun i ↦ d i ^ s) * (Kᵀ * K) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.williamsonDiag (fun i ↦ d i ^ s) := by
          rw [hKTK, Matrix.one_mul, Matrix.mul_one]
  have hcomm_ABinvs_J : Commute (Matrix.symplecticJ n) ((A * B⁻¹) ^ s) :=
    (orthosymplectic_williamson_iff_commute_symplecticJ n (hABinv_pos.rpow_posDef s)).2
      ⟨K, hK_symp, hK_orth, fun i ↦ d i ^ s, fun i ↦ Real.rpow_pos_of_pos (hd_pos i) s,
        hABinv_s_K⟩
  have hJ_As_Bns : Matrix.symplecticJ n * (A ^ s * B ^ (-s)) =
      (B ^ (-s) * A ^ s) * Matrix.symplecticJ n := by
    rw [← hABinv_s, hcomm_ABinvs_J.eq, hABinv_s, hcomm_As_Bns.eq]
  have hAs_J_Bs : A ^ s * Matrix.symplecticJ n * B ^ s = B ^ s * Matrix.symplecticJ n * A ^ s := by
    calc A ^ s * Matrix.symplecticJ n * B ^ s
        = (B ^ s * B ^ (-s)) * A ^ s * Matrix.symplecticJ n * B ^ s := by
          rw [hBs_Bns, Matrix.one_mul]
      _ = B ^ s * ((B ^ (-s) * A ^ s) * Matrix.symplecticJ n) * B ^ s := by
          simp only [Matrix.mul_assoc]
      _ = B ^ s * (Matrix.symplecticJ n * (A ^ s * B ^ (-s))) * B ^ s := by rw [← hJ_As_Bns]
      _ = B ^ s * Matrix.symplecticJ n * A ^ s * (B ^ (-s) * B ^ s) := by
          simp only [Matrix.mul_assoc]
      _ = B ^ s * Matrix.symplecticJ n * A ^ s := by rw [hBns_Bs, Matrix.mul_one]
  rw [Commute, SemiconjBy]
  calc (Matrix.symplecticJ n * A ^ s) * (Matrix.symplecticJ n * B ^ s)
      = Matrix.symplecticJ n * (A ^ s * Matrix.symplecticJ n * B ^ s) := by
        simp only [Matrix.mul_assoc]
    _ = Matrix.symplecticJ n * (B ^ s * Matrix.symplecticJ n * A ^ s) := by rw [hAs_J_Bs]
    _ = (Matrix.symplecticJ n * B ^ s) * (Matrix.symplecticJ n * A ^ s) := by
        simp only [Matrix.mul_assoc]

end FractionalPowers

/-! ### 8. Weighted Geometric Mean Family (`L605–612`) -/

section GeometricMean

/-- **Geometric Mean Corollary (`L605–612`)**: if `A, B` are `2n × 2n` positive definite matrices
simultaneously Williamson-diagonalized by a symplectic matrix `S`, then `S` simultaneously
Williamson-diagonalizes every weighted geometric mean `Matrix.weightedGeometricMean t A B`
(`t ∈ Set.Icc 0 1`) with eigenvalues `i ↦ μ i ^ (1 - t) * γ i ^ t`, and consequently all
matrices in `{A #_t B | t ∈ [0, 1]}` pairwise satisfy `[J _, J _] = 0`. -/
theorem simultaneous_williamson_weightedGeometricMean (n : ℕ)
    {A B S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} {μ γ : Fin n → ℝ}
    (hA : A.PosDef) (hB : B.PosDef) (hS : S ∈ Matrix.symplecticGroup (Fin n) ℝ)
    (hμ : ∀ i, 0 < μ i) (hγ : ∀ i, 0 < γ i)
    (hSA : Sᵀ * A * S = Matrix.williamsonDiag μ)
    (hSB : Sᵀ * B * S = Matrix.williamsonDiag γ) :
    (∀ t : ℝ, (Matrix.weightedGeometricMean t A B).PosDef ∧
      (∀ i, 0 < μ i ^ (1 - t) * γ i ^ t) ∧
      Sᵀ * Matrix.weightedGeometricMean t A B * S =
        Matrix.williamsonDiag (fun i ↦ μ i ^ (1 - t) * γ i ^ t)) ∧
    (∀ t₁ ∈ Set.Icc (0 : ℝ) 1, ∀ t₂ ∈ Set.Icc (0 : ℝ) 1,
      Commute (Matrix.symplecticJ n * Matrix.weightedGeometricMean t₁ A B)
        (Matrix.symplecticJ n * Matrix.weightedGeometricMean t₂ A B)) := by
  have hdiag : ∀ t : ℝ, Sᵀ * Matrix.weightedGeometricMean t A B * S =
      Matrix.williamsonDiag (fun i ↦ μ i ^ (1 - t) * γ i ^ t) := fun t ↦ by
    have hST_unit : IsUnit Sᵀ := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
      exact SymplecticGroup.symplectic_det hS
    have hcong := Matrix.PosDef.weightedGeometricMean_congruence hA hB hST_unit t
    have hS_conj : (Sᵀ)ᴴ = S := by ext i j; simp
    rw [hS_conj, hSA, hSB] at hcong
    rw [hcong, Matrix.weightedGeometricMean_def]
    have hμ_nn : ∀ i, 0 ≤ μ i := fun i ↦ (hμ i).le
    have hγ_nn : ∀ i, 0 ≤ γ i := fun i ↦ (hγ i).le
    have hmid_nn : ∀ i, 0 ≤ μ i ^ (-(1 : ℝ) / 2) * γ i * μ i ^ (-(1 : ℝ) / 2) := fun i ↦
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (hμ_nn i) _) (hγ_nn i))
        (Real.rpow_nonneg (hμ_nn i) _)
    rw [Matrix.rpow_williamsonDiag hμ_nn ((1 : ℝ) / 2),
      Matrix.rpow_williamsonDiag hμ_nn (-(1 : ℝ) / 2),
      Matrix.williamsonDiag_mul, Matrix.williamsonDiag_mul,
      Matrix.rpow_williamsonDiag hmid_nn t,
      Matrix.williamsonDiag_mul, Matrix.williamsonDiag_mul]
    congr 1
    ext i
    have h1 : μ i ^ (-(1 : ℝ) / 2) * γ i * μ i ^ (-(1 : ℝ) / 2) = (μ i)⁻¹ * γ i := by
      calc μ i ^ (-(1 : ℝ) / 2) * γ i * μ i ^ (-(1 : ℝ) / 2)
          = (μ i ^ (-(1 : ℝ) / 2) * μ i ^ (-(1 : ℝ) / 2)) * γ i := by ring
        _ = μ i ^ (-(1 : ℝ) / 2 + -(1 : ℝ) / 2) * γ i := by rw [← Real.rpow_add (hμ i)]
        _ = μ i ^ (-1 : ℝ) * γ i := by norm_num
        _ = (μ i)⁻¹ * γ i := by rw [Real.rpow_neg_one]
    rw [h1, Real.mul_rpow (inv_nonneg.2 (hμ_nn i)) (hγ_nn i), Real.inv_rpow (hμ_nn i),
      ← Real.rpow_neg (hμ_nn i)]
    calc μ i ^ ((1 : ℝ) / 2) * ((μ i) ^ (-t) * γ i ^ t) * μ i ^ ((1 : ℝ) / 2)
        = (μ i ^ ((1 : ℝ) / 2) * μ i ^ ((1 : ℝ) / 2)) * μ i ^ (-t) * γ i ^ t := by ring
      _ = μ i ^ ((1 : ℝ) / 2 + (1 : ℝ) / 2) * μ i ^ (-t) * γ i ^ t := by
          rw [← Real.rpow_add (hμ i)]
      _ = μ i ^ (1 : ℝ) * μ i ^ (-t) * γ i ^ t := by norm_num
      _ = μ i ^ (1 - t) * γ i ^ t := by
          rw [← Real.rpow_add (hμ i), sub_eq_add_neg]
  refine ⟨fun t ↦ ⟨hA.weightedGeometricMean_posDef hB t,
    fun i ↦ mul_pos (Real.rpow_pos_of_pos (hμ i) _) (Real.rpow_pos_of_pos (hγ i) _),
    hdiag t⟩, fun t₁ _ t₂ _ ↦ commute_symplecticJ_mul_of_williamsonDiag hS (hdiag t₁) (hdiag t₂)⟩

end GeometricMean

end Papers.arxiv_2308_00601
