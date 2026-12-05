module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soňa Pavlíková, Daniel Ševčovič, Jozef
   Širáň, "Extreme and statistical properties of eigenvalue indices of simple connected graphs",
   arXiv:2306.06860, https://arxiv.org/abs/2306.06860, DOI:
   https://doi.org/10.1016/j.disc.2023.113635. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_06860.SpectralPowerInertia

import PaperLib.Analysis.Matrix.Interlacing
import PaperLib.Analysis.Matrix.SymmetricAdjoint
import PaperLib.Analysis.Matrix.TridiagonalSpectrum
import PaperLib.Combinatorics.SimpleGraph.Energetic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.InnerProductSpace.CourantFischer

/-!
# Orthogonal-Complement Interlacing and Complement Weyl Bounds

Isometric projection onto the `(m - 1)`-dimensional subspace `(ℝ ∙ 1)ᗮ`, Poincare separation
between `G` and `Gᶜ`, Frobenius trace identity for `(Gᶜ)|_{1^⊥}`, and the `p = 2` Weyl bound
`(S + 1) ^ 2 ≤ e(Gᶜ)`, supporting Proposition 2(b) (`paper-clean.tex:232-233, 607`) under
standard Lean axioms.

## Main declarations

- `perp_compl_interlacing_bound`: combined Frobenius trace inequality on `(Gᶜ)|_{1^⊥}` and the
  `p = 2` rank-one Weyl inequality `(S + 1) ^ 2 ≤ Gᶜ.edgeFinset.card`.

## Source correspondence

- `paper-clean.tex:232-233, 607`: Proposition 2(b) extreme spectral power on `m ≤ 7` vertices.
-/

@[expose] public section

open scoped Finset Matrix InnerProductSpace

namespace Papers.arxiv_2306_06860

/-! ### Orthogonal-Complement Compression and Complement Interlacing -/

section ComplementInterlacing

private lemma perp_isometry_matrix {m : ℕ} (hm : 2 ≤ m) :
    ∃ U : Matrix (Fin m) (Fin (m - 1)) ℝ,
      Uᵀ * U = 1 ∧ Uᵀ *ᵥ (1 : Fin m → ℝ) = 0 ∧
      U * Uᵀ = 1 - (m : ℝ)⁻¹ • Matrix.of (fun _ _ : Fin m ↦ (1 : ℝ)) := by
  let ones : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (1 : Fin m → ℝ)
  have hones_ne : ones ≠ 0 := by
    intro h
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin m) ↦ x.ofLp ⟨0, by omega⟩) h
    simp [ones] at h0
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin m)) := (Submodule.span ℝ {ones})ᗮ
  have hdim_sum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {ones})
  have hdim1 : Module.finrank ℝ (Submodule.span ℝ {ones}) = 1 :=
    finrank_span_singleton hones_ne
  have hdimE : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = m := finrank_euclideanSpace_fin
  have hdimK : Module.finrank ℝ K = m - 1 := by dsimp [K]; omega
  let b : OrthonormalBasis (Fin (m - 1)) ℝ K :=
    (stdOrthonormalBasis ℝ K).reindex (finCongr hdimK)
  let U : Matrix (Fin m) (Fin (m - 1)) ℝ := Matrix.of fun i j ↦ (b j).1.ofLp i
  have hUtU : Uᵀ * U = 1 := by
    ext j₁ j₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, U, Matrix.of_apply]
    have hinner : ∑ i : Fin m, (b j₁).1.ofLp i * (b j₂).1.ofLp i = ⟪(b j₂).1, (b j₁).1⟫_ℝ := by
      simp [PiLp.inner_apply]
    rw [hinner]
    change ⟪b j₂, b j₁⟫_ℝ = _
    by_cases h : j₁ = j₂
    · subst h
      have hnorm : ‖b j₁‖ = 1 := b.orthonormal.1 j₁
      simp only [real_inner_self_eq_norm_sq, hnorm, one_pow, ↓reduceIte]
    · have horth := b.orthonormal.2 (Ne.symm h)
      simp only [horth, h, ↓reduceIte]
  have hUt1 : Uᵀ *ᵥ (1 : Fin m → ℝ) = 0 := by
    ext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.one_apply, mul_one,
      Pi.zero_apply, U, Matrix.of_apply]
    have horth := (Submodule.mem_orthogonal (K := Submodule.span ℝ {ones}) (b j).1).mp
      (b j).2 ones (Submodule.mem_span_singleton_self _)
    simpa [ones, PiLp.inner_apply] using horth
  let c : ℝ := (Real.sqrt m)⁻¹
  have hc2 : c * c = (m : ℝ)⁻¹ := by
    dsimp [c]
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg m)]
  let Q : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of fun i r ↦ if hr : r.1 = 0 then c else U i ⟨r.1 - 1, by omega⟩
  have hQtQ : Qᵀ * Q = 1 := by
    ext r₁ r₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Q, Matrix.of_apply]
    by_cases h1 : r₁.1 = 0 <;> by_cases h2 : r₂.1 = 0
    · have hreq : r₁ = r₂ := Fin.ext (h1.trans h2.symm)
      simp only [h2, ↓reduceDIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, hc2, hreq, ↓reduceIte]
      exact mul_inv_cancel₀ (by positivity)
    · have hrne : r₁ ≠ r₂ := fun h ↦ h2 (h ▸ h1)
      simp only [h1, h2, ↓reduceDIte, hrne, ↓reduceIte]
      have h0 : ∑ i : Fin m, c * U i ⟨r₂.1 - 1, by omega⟩ =
          c * (Uᵀ *ᵥ (1 : Fin m → ℝ)) ⟨r₂.1 - 1, by omega⟩ := by
        simp [Matrix.mulVec, dotProduct, Finset.mul_sum]
      rw [h0, hUt1]; simp
    · have hrne : r₁ ≠ r₂ := fun h ↦ h1 (h ▸ h2)
      simp only [h1, h2, ↓reduceDIte, hrne, ↓reduceIte]
      have h0 : ∑ i : Fin m, U i ⟨r₁.1 - 1, by omega⟩ * c =
          c * (Uᵀ *ᵥ (1 : Fin m → ℝ)) ⟨r₁.1 - 1, by omega⟩ := by
        simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_comm]
      rw [h0, hUt1]; simp
    · let j₁ : Fin (m - 1) := ⟨r₁.1 - 1, by omega⟩
      let j₂ : Fin (m - 1) := ⟨r₂.1 - 1, by omega⟩
      have heq_iff : r₁ = r₂ ↔ j₁ = j₂ := by
        simp only [Fin.ext_iff, j₁, j₂]; omega
      simp only [h1, h2, ↓reduceDIte, heq_iff]
      have hentry : ∑ i : Fin m, U i j₁ * U i j₂ = (Uᵀ * U) j₁ j₂ := by
        simp [Matrix.mul_apply]
      rw [hentry, hUtU, Matrix.one_apply]
  have hQQt : Q * Qᵀ = 1 := _root_.mul_eq_one_comm.mp hQtQ
  have hUUt : U * Uᵀ = 1 - (m : ℝ)⁻¹ • Matrix.of (fun _ _ : Fin m ↦ (1 : ℝ)) := by
    ext i₁ i₂
    have hq_entry : ∑ r : Fin m, Q i₁ r * Q i₂ r = if i₁ = i₂ then 1 else 0 := by
      have h := congrFun (congrFun hQQt i₁) i₂
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
    let r0 : Fin m := ⟨0, by omega⟩
    have h0_term : Q i₁ r0 * Q i₂ r0 = c * c := by simp [Q, r0]
    have htail : ∑ r ∈ Finset.univ.erase r0, Q i₁ r * Q i₂ r =
        ∑ j : Fin (m - 1), U i₁ j * U i₂ j := by
      refine Finset.sum_bij (fun r _ ↦ (⟨r.1 - 1, by omega⟩ : Fin (m - 1)))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a ha b hb h ↦ by
          simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq,
            Fin.ext_iff, r0] at ha hb h ⊢
          omega)
        (fun j _ ↦ ⟨⟨j.1 + 1, by omega⟩, by simp [r0], by simp⟩)
        (fun r hr ↦ by
          have hr0 : r.1 ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hr).1 (Fin.ext h0)
          simp only [Q, Matrix.of_apply, hr0, ↓reduceDIte])
    have hsplit : ∑ r : Fin m, Q i₁ r * Q i₂ r =
        c * c + ∑ j : Fin (m - 1), U i₁ j * U i₂ j := by
      rw [← Finset.add_sum_erase Finset.univ (fun r ↦ Q i₁ r * Q i₂ r) (Finset.mem_univ r0),
        h0_term, htail]
    have huu : (U * Uᵀ) i₁ i₂ = ∑ j : Fin (m - 1), U i₁ j * U i₂ j := by
      simp [Matrix.mul_apply]
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, mul_one]
    linarith [hc2, hq_entry, hsplit, huu]
  exact ⟨U, hUtU, hUt1, hUUt⟩

/-- Orthogonal-complement `(ℝ ∙ 1)ᗮ` interlacing bound relating `S = G.energy / 2 - λ₁(G)` to the
complement edges `ec = e(Gᶜ)` and complement degree-square sum `∑ d_c(v)^2`, together with the
rank-one Weyl bound `(S + 1)^2 ≤ ec` when `G` has exactly two positive eigenvalues. -/
theorem perp_compl_interlacing_bound {m : ℕ} (hm : 4 ≤ m) (G : SimpleGraph (Fin m))
    [DecidableRel G.Adj]
    (hp2 : 2 ≤ (Finset.univ.filter
      (fun i : Fin (Fintype.card (Fin m)) ↦ 0 < G.adjEigenvalues i)).card)
    (hq2 : 2 ≤ (Finset.univ.filter
      (fun i : Fin (Fintype.card (Fin m)) ↦ G.adjEigenvalues i < 0)).card) :
    let P := Finset.univ.filter (fun i : Fin (Fintype.card (Fin m)) ↦ 0 < G.adjEigenvalues i)
    let k := P.card - 1
    let r := m - 1 - k
    let ec := Gᶜ.edgeFinset.card
    let sd2 := ∑ v : Fin m, Gᶜ.degree v ^ 2
    let S := G.energy / 2 - G.adjSpectralRadius
    (r : ℝ) * ((m : ℝ) * (k + S)) ^ 2 +
        (if (2 * ec : ℝ) ≤ (m : ℝ) * (k + S) then
          (k : ℝ) * ((m : ℝ) * (k + S) - 2 * ec) ^ 2 else 0) ≤
      (k : ℝ) * (r : ℝ) *
        (2 * (ec : ℝ) * (m : ℝ) ^ 2 + 4 * (ec : ℝ) ^ 2 - 2 * (m : ℝ) * (sd2 : ℝ)) ∧
    (P.card = 2 → (S + 1) ^ 2 ≤ (ec : ℝ)) := by
  classical
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hm_card : Fintype.card (Fin m) = m := Fintype.card_fin m
  have hm1_card_eq : Fintype.card (Fin (m - 1)) = m - 1 := Fintype.card_fin (m - 1)
  let P := Finset.univ.filter (fun i : Fin (Fintype.card (Fin m)) ↦ 0 < G.adjEigenvalues i)
  let N := Finset.univ.filter (fun i : Fin (Fintype.card (Fin m)) ↦ G.adjEigenvalues i < 0)
  have hP2' : 2 ≤ P.card := by convert hp2
  have hQ2' : 2 ≤ N.card := by convert hq2
  have hdisj_PN : Disjoint P N := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1.not_gt h2
  have hPN_le : P.card + N.card ≤ m := by
    rw [← Finset.card_union_of_disjoint hdisj_PN]
    simpa only [Fintype.card_fin] using Finset.card_le_univ (P ∪ N)
  let k := P.card - 1
  let r := m - 1 - k
  have hk_def : k = P.card - 1 := rfl
  have hr_def : r = m - 1 - k := rfl
  have hk_pos : 1 ≤ k := by omega
  have hkr : k + r = m - 1 := by omega
  have hr_pos : 1 ≤ r := by omega
  obtain ⟨U, hUtU, hUt1, hUUt⟩ := perp_isometry_matrix (by omega : 2 ≤ m)
  let A_G := G.adjMatrix ℝ
  let A_c := Gᶜ.adjMatrix ℝ
  let J : Matrix (Fin m) (Fin m) ℝ := Matrix.of (fun _ _ ↦ (1 : ℝ))
  have hAG_plus_Ac : A_G + A_c = J - 1 := by
    ext u v
    simp only [A_G, A_c, J, Matrix.add_apply, Matrix.sub_apply, Matrix.of_apply,
      Matrix.one_apply, SimpleGraph.adjMatrix_apply, SimpleGraph.compl_adj]
    by_cases huv : u = v
    · subst huv; simp
    · by_cases hadj : G.Adj u v
      · simp [huv, hadj]
      · simp [huv, hadj]
  have hJU : J * U = 0 := by
    ext i j
    simp only [Matrix.mul_apply, J, Matrix.of_apply, one_mul, Matrix.zero_apply]
    simpa [Matrix.mulVec, dotProduct] using congrFun hUt1 j
  let B_G := Uᵀ * A_G * U
  let B_c := Uᵀ * A_c * U
  have hBG_eq : B_G = -1 - B_c := by
    have hsum : B_G + B_c = Uᵀ * (A_G + A_c) * U := by
      dsimp [B_G, B_c]; rw [Matrix.mul_add, Matrix.add_mul]
    rw [hAG_plus_Ac, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc Uᵀ J U, hJU,
      Matrix.mul_zero, zero_sub, Matrix.mul_one, hUtU] at hsum
    exact eq_sub_of_add_eq hsum
  have hAG_herm : A_G.IsHermitian := G.isHermitian_adjMatrix_real
  have hAc_herm : A_c.IsHermitian := Gᶜ.isHermitian_adjMatrix_real
  have hUtU' : Uᴴ * U = 1 := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hUtU
  have hBG_herm : B_G.IsHermitian := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_conjTranspose_mul_mul U hAG_herm
  have hBc_herm : B_c.IsHermitian := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_conjTranspose_mul_mul U hAc_herm
  have heig_BG : ∀ j : Fin (Fintype.card (Fin (m - 1))),
      hBG_herm.eigenvalues₀ j = -1 - hBc_herm.eigenvalues₀ j.rev := by
    have hTc := Matrix.isSymmetric_toEuclideanLin_iff.mpr hBc_herm
    have hTG := Matrix.isSymmetric_toEuclideanLin_iff.mpr hBG_herm
    let w := (hTc.eigenvectorBasis finrank_euclideanSpace).reindex Fin.revPerm
    let μ : Fin (Fintype.card (Fin (m - 1))) → ℝ := fun j ↦ -1 - hBc_herm.eigenvalues₀ j.rev
    have hanti : Antitone μ := fun a b hab ↦ by
      have h1 : b.rev ≤ a.rev := Fin.rev_le_rev.mpr hab
      dsimp [μ]; linarith [hBc_herm.eigenvalues₀_antitone h1]
    have hw : ∀ j : Fin (Fintype.card (Fin (m - 1))),
        B_G.toEuclideanLin (w j) = (μ j : ℝ) • w j := fun j ↦ by
      have hsub : B_G.toEuclideanLin =
          -(1 : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ).toEuclideanLin - B_c.toEuclideanLin := by
        rw [hBG_eq]
        dsimp [Matrix.toEuclideanLin]
        rw [map_sub, map_neg]
      have hev := hTc.apply_eigenvectorBasis finrank_euclideanSpace j.rev
      simp only [w, OrthonormalBasis.reindex_apply, Fin.revPerm_symm, Fin.revPerm_apply]
      rw [hsub]
      dsimp [Matrix.toEuclideanLin]
      simp only [Matrix.toLpLin_one, LinearMap.id_apply, hev, μ, Matrix.IsHermitian.eigenvalues₀]
      module
    have heq := hTG.eigenvalues_eq_of_eigenbasis finrank_euclideanSpace w hanti hw
    intro j
    change hTG.eigenvalues finrank_euclideanSpace j = μ j
    rw [heq]
  have hinter_G : Matrix.Interlaces hBG_herm hAG_herm :=
    Matrix.Interlaces.conjTranspose_mul_mul hAG_herm hUtU'
  have hinter_c : Matrix.Interlaces hBc_herm hAc_herm :=
    Matrix.Interlaces.conjTranspose_mul_mul hAc_herm hUtU'
  have hle_eig : ∀ j : Fin (Fintype.card (Fin (m - 1))),
      G.adjEigenvalues ⟨j.1 + 1, by have := j.2; omega⟩ ≤
        -1 - hBc_herm.eigenvalues₀ j.rev := by
    intro j
    have h1 := hinter_G.le_eigenvaluesInc j.rev
    rw [Matrix.IsHermitian.eigenvaluesInc_rev_eq_eigenvalues₀, heig_BG j] at h1
    have h2 : hAG_herm.eigenvaluesInc (Fin.castLE hinter_G.card_le j.rev) =
        G.adjEigenvalues ⟨j.1 + 1, by have := j.2; omega⟩ := by
      rw [Matrix.IsHermitian.eigenvaluesInc_def, SimpleGraph.adjEigenvalues_def]
      congr 1
      ext
      simp only [Fin.val_rev, Fin.val_castLE, hm1_card_eq]
      have hj := j.2
      omega
    linarith
  have hS_eq : G.energy / 2 - G.adjSpectralRadius =
      ∑ j : Fin (Fintype.card (Fin (m - 1))),
        if j.1 < k then
          G.adjEigenvalues ⟨j.1 + 1, by have := j.2; omega⟩
        else 0 := by
    have hPk1 : (Finset.univ.filter
        (fun i : Fin (Fintype.card (Fin m)) ↦ 0 < G.adjEigenvalues i)).card = k + 1 := by
      have h : (Finset.univ.filter
          (fun i : Fin (Fintype.card (Fin m)) ↦ 0 < G.adjEigenvalues i)).card = P.card := by
        convert rfl
      omega
    have hP_eq : P = Finset.univ.filter
        (fun i : Fin (Fintype.card (Fin m)) ↦ i.1 < k + 1) := by
      convert posEigFinset_eq_range G hPk1
    have hP_sum : ∑ i ∈ P, G.adjEigenvalues i = G.energy / 2 := by
      convert posEigFinset_energy_half G
    have hcard_pos : 0 < Fintype.card (Fin m) := by omega
    have hrad : G.adjSpectralRadius = G.adjEigenvalues ⟨0, hcard_pos⟩ :=
      G.adjSpectralRadius_eq_adjEigenvalues_zero
    have hfilt : ∑ i ∈ Finset.univ.filter
          (fun i : Fin (Fintype.card (Fin m)) ↦ i.1 < k + 1), G.adjEigenvalues i =
        G.adjEigenvalues ⟨0, hcard_pos⟩ +
          ∑ j : Fin (Fintype.card (Fin (m - 1))),
            if j.1 < k then
              G.adjEigenvalues ⟨j.1 + 1, by have := j.2; omega⟩
            else 0 := by
      rw [← Finset.add_sum_erase _ _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ ⟨0, hcard_pos⟩, Nat.zero_lt_succ k⟩)]
      congr 1
      rw [← Finset.sum_filter]
      refine Finset.sum_bij
        (fun (i : Fin (Fintype.card (Fin m))) _ ↦
          (⟨i.1 - 1, by have := i.2; omega⟩ : Fin (Fintype.card (Fin (m - 1)))))
        (fun i hi ↦ by
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
            Fin.ext_iff] at hi ⊢
          omega)
        (fun a ha b hb h ↦ by
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
            Fin.ext_iff] at ha hb h ⊢
          omega)
        (fun j hj ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have hj2 := j.2
          refine ⟨⟨j.1 + 1, by omega⟩, ?_, by simp⟩
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
            Fin.ext_iff]
          omega)
        (fun i hi ↦ by
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
            Fin.ext_iff] at hi
          congr 1; ext; dsimp at hi ⊢; omega)
    rw [← hP_sum, hrad, hP_eq, hfilt]; ring
  let topK := Finset.univ.filter (fun j : Fin (Fintype.card (Fin (m - 1))) ↦ j.1 < k)
  let botR := Finset.univ.filter (fun j : Fin (Fintype.card (Fin (m - 1))) ↦ k ≤ j.1)
  have htopK_card : topK.card = k := by
    let f : Fin k ↪ Fin (Fintype.card (Fin (m - 1))) :=
      ⟨fun j ↦ ⟨j.1, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
    have hbij : topK = (Finset.univ : Finset (Fin k)).map f := by
      ext j
      simp only [topK, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, Fin.ext rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.2⟩
    rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hdisj_KB : Disjoint topK botR :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hunion_KB : topK ∪ botR = Finset.univ := by
    ext j; simp only [topK, botR, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and]; exact iff_true_intro (Nat.lt_or_ge _ _)
  have hbotR_card : botR.card = r := by
    have hsum := Finset.card_union_of_disjoint hdisj_KB
    rw [hunion_KB, Finset.card_univ] at hsum
    have hcf : Fintype.card (Fin (Fintype.card (Fin (m - 1)))) = m - 1 := by simp [hm1_card_eq]
    omega
  have hS_le_top : (k : ℝ) + (G.energy / 2 - G.adjSpectralRadius) ≤
      ∑ j ∈ topK, (-hBc_herm.eigenvalues₀ j.rev) := by
    rw [hS_eq, ← Finset.sum_filter]
    have h1 : ∑ j ∈ topK,
          G.adjEigenvalues ⟨j.1 + 1, by have := j.2; omega⟩ ≤
        ∑ j ∈ topK, (-1 - hBc_herm.eigenvalues₀ j.rev) :=
      Finset.sum_le_sum fun j _ ↦ hle_eig j
    have h2 : ∑ j ∈ topK, (-1 - hBc_herm.eigenvalues₀ j.rev) =
        -(k : ℝ) + ∑ j ∈ topK, (-hBc_herm.eigenvalues₀ j.rev) := by
      calc ∑ j ∈ topK, (-1 - hBc_herm.eigenvalues₀ j.rev)
            = ∑ j ∈ topK, ((-1 : ℝ) + -hBc_herm.eigenvalues₀ j.rev) :=
              Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = (∑ _j ∈ topK, (-1 : ℝ)) + ∑ j ∈ topK, (-hBc_herm.eigenvalues₀ j.rev) :=
              Finset.sum_add_distrib
        _ = -(k : ℝ) + ∑ j ∈ topK, (-hBc_herm.eigenvalues₀ j.rev) := by
              rw [Finset.sum_const, htopK_card, nsmul_eq_mul]; ring
    linarith
  have hBc_tr : B_c.trace = -(2 * (Gᶜ.edgeFinset.card : ℝ) / (m : ℝ)) := by
    have hcyc : B_c.trace = (A_c * (U * Uᵀ)).trace := by
      dsimp [B_c]
      rw [Matrix.mul_assoc Uᵀ A_c U, Matrix.trace_mul_comm Uᵀ (A_c * U),
        ← Matrix.mul_assoc A_c U Uᵀ]
    rw [hcyc, hUUt, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.trace_sub,
      Matrix.trace_smul, smul_eq_mul]
    have hAc_tr : A_c.trace = 0 := by
      simp [A_c, Matrix.trace, SimpleGraph.adjMatrix_apply]
    have hAcJ_tr : (A_c * J).trace = 2 * (Gᶜ.edgeFinset.card : ℝ) := by
      have hdeg : ∀ v : Fin m, (A_c * J) v v = (Gᶜ.degree v : ℝ) := fun v ↦ by
        simp [A_c, J, Matrix.mul_apply, SimpleGraph.adjMatrix_apply, SimpleGraph.degree,
          SimpleGraph.neighborFinset_def]
      calc (A_c * J).trace = ∑ v : Fin m, (A_c * J) v v := rfl
        _ = ∑ v : Fin m, (Gᶜ.degree v : ℝ) := Finset.sum_congr rfl fun v _ ↦ hdeg v
        _ = 2 * (Gᶜ.edgeFinset.card : ℝ) := by
              exact_mod_cast Gᶜ.sum_degrees_eq_twice_card_edges
    rw [hAc_tr, hAcJ_tr]
    ring
  have hBc_sq_tr : (B_c * B_c).trace =
      2 * (Gᶜ.edgeFinset.card : ℝ) + 4 * (Gᶜ.edgeFinset.card : ℝ) ^ 2 / (m : ℝ) ^ 2 -
        2 * (∑ v : Fin m, (Gᶜ.degree v : ℝ) ^ 2) / (m : ℝ) := by
    have hcyc : (B_c * B_c).trace = (A_c * (U * Uᵀ) * A_c * (U * Uᵀ)).trace := by
      dsimp [B_c]
      calc ((Uᵀ * A_c * U) * (Uᵀ * A_c * U)).trace
            = (Uᵀ * (A_c * (U * Uᵀ) * A_c * U)).trace := by
              congr 1; simp only [Matrix.mul_assoc]
        _ = (A_c * (U * Uᵀ) * A_c * U * Uᵀ).trace := by
              rw [Matrix.trace_mul_comm Uᵀ]
        _ = (A_c * (U * Uᵀ) * A_c * (U * Uᵀ)).trace := by
              congr 1; simp only [Matrix.mul_assoc]
    rw [hcyc, hUUt]
    have hexp : A_c * (1 - (m : ℝ)⁻¹ • J) * A_c * (1 - (m : ℝ)⁻¹ • J) =
        A_c * A_c - (m : ℝ)⁻¹ • (A_c * J * A_c) - (m : ℝ)⁻¹ • (A_c * A_c * J) +
          ((m : ℝ)⁻¹ * (m : ℝ)⁻¹) • (A_c * J * A_c * J) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul,
        Matrix.smul_mul, smul_sub, smul_smul]
      abel
    rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul,
      Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have hAc2 : (A_c * A_c).trace = 2 * (Gᶜ.edgeFinset.card : ℝ) := by
      rw [← sq]; exact Gᶜ.trace_adjMatrix_sq_eq_two_mul_card_edgeFinset ℝ
    have hAcJAc : (A_c * J * A_c).trace = ∑ v : Fin m, (Gᶜ.degree v : ℝ) ^ 2 := by
      have hent : ∀ v : Fin m, (A_c * J * A_c) v v = (Gᶜ.degree v : ℝ) ^ 2 := fun v ↦ by
        simp only [Matrix.mul_apply, J, Matrix.of_apply, mul_one, A_c, SimpleGraph.adjMatrix_apply]
        have hr : ∑ x : Fin m, (if Gᶜ.Adj v x then (1 : ℝ) else 0) = (Gᶜ.degree v : ℝ) := by
          simp [SimpleGraph.degree, SimpleGraph.neighborFinset_def]
        have hc : ∑ x : Fin m, (if Gᶜ.Adj x v then (1 : ℝ) else 0) = (Gᶜ.degree v : ℝ) := by
          simp_rw [Gᶜ.adj_comm]; exact hr
        calc ∑ x : Fin m, (∑ y : Fin m, (if Gᶜ.Adj v y then (1 : ℝ) else 0)) *
              (if Gᶜ.Adj x v then (1 : ℝ) else 0)
              = (∑ y : Fin m, (if Gᶜ.Adj v y then (1 : ℝ) else 0)) *
                  ∑ x : Fin m, (if Gᶜ.Adj x v then (1 : ℝ) else 0) := by
                rw [← Finset.mul_sum]
          _ = (Gᶜ.degree v : ℝ) ^ 2 := by rw [hr, hc, sq]
      exact Finset.sum_congr rfl fun v _ ↦ hent v
    have hAc2J : (A_c * A_c * J).trace = (A_c * J * A_c).trace := by
      rw [Matrix.mul_assoc A_c A_c J, Matrix.trace_mul_comm A_c]
    have hAcJAcJ : (A_c * J * A_c * J).trace = 4 * (Gᶜ.edgeFinset.card : ℝ) ^ 2 := by
      have hsum_deg : ∑ v : Fin m, (Gᶜ.degree v : ℝ) = 2 * (Gᶜ.edgeFinset.card : ℝ) := by
        exact_mod_cast Gᶜ.sum_degrees_eq_twice_card_edges
      have h1 : ∀ u v : Fin m, (A_c * J) u v = (Gᶜ.degree u : ℝ) := fun u v ↦ by
        simp [A_c, J, Matrix.mul_apply, SimpleGraph.adjMatrix_apply, SimpleGraph.degree,
          SimpleGraph.neighborFinset_def]
      calc (A_c * J * A_c * J).trace
            = ((A_c * J) * (A_c * J)).trace := by congr 1; simp only [Matrix.mul_assoc]
        _ = ∑ u : Fin m, ∑ v : Fin m, (A_c * J) u v * (A_c * J) v u := by
              simp [Matrix.trace, Matrix.mul_apply]
        _ = ∑ u : Fin m, ∑ v : Fin m, (Gᶜ.degree u : ℝ) * (Gᶜ.degree v : ℝ) := by
              refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
              rw [h1 u v, h1 v u]
        _ = (∑ u : Fin m, (Gᶜ.degree u : ℝ)) ^ 2 := by
              rw [sq, Finset.sum_mul_sum]
        _ = 4 * (Gᶜ.edgeFinset.card : ℝ) ^ 2 := by rw [hsum_deg]; ring
    rw [hAc2, hAc2J, hAcJAc, hAcJAcJ]
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    field_simp [hm_ne]
    ring
  have hsum_ev :
      ∑ j : Fin (Fintype.card (Fin (m - 1))), hBc_herm.eigenvalues₀ j.rev = B_c.trace := by
    have h1 := Matrix.sum_eigenvalues₀_eq_trace hBc_herm
    rw [← h1]
    exact Equiv.sum_comp Fin.revPerm _
  have hsum_sq_ev :
      ∑ j : Fin (Fintype.card (Fin (m - 1))), hBc_herm.eigenvalues₀ j.rev ^ 2 =
        (B_c * B_c).trace := by
    have h1 := hBc_herm.trace_mul_self_eq_sum_sq_eigenvalues₀
    rw [h1]
    exact Equiv.sum_comp Fin.revPerm (fun x ↦ hBc_herm.eigenvalues₀ x ^ 2)
  have hbot_ge : (k : ℝ) + (G.energy / 2 - G.adjSpectralRadius) -
      2 * (Gᶜ.edgeFinset.card : ℝ) / (m : ℝ) ≤
      ∑ j ∈ botR, hBc_herm.eigenvalues₀ j.rev := by
    have hsplit : ∑ j : Fin (Fintype.card (Fin (m - 1))), hBc_herm.eigenvalues₀ j.rev =
        (∑ j ∈ topK, hBc_herm.eigenvalues₀ j.rev) +
        (∑ j ∈ botR, hBc_herm.eigenvalues₀ j.rev) := by
      rw [← Finset.sum_union hdisj_KB, hunion_KB]
    rw [hsum_ev, hBc_tr] at hsplit
    have htop_neg : ∑ j ∈ topK, hBc_herm.eigenvalues₀ j.rev =
        - ∑ j ∈ topK, (-hBc_herm.eigenvalues₀ j.rev) := by
      rw [Finset.sum_neg_distrib]; ring
    linarith
  have hS_nn : 0 ≤ G.energy / 2 - G.adjSpectralRadius :=
    (inertia_koolenMoulton_bound hm G hp2 hq2).1
  have hcs_top : ((k : ℝ) + (G.energy / 2 - G.adjSpectralRadius)) ^ 2 ≤
      (k : ℝ) * ∑ j ∈ topK, hBc_herm.eigenvalues₀ j.rev ^ 2 := by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) + (G.energy / 2 - G.adjSpectralRadius) := by positivity
    have hsq := sq_le_sq' (by linarith) hS_le_top
    have hcs := _root_.sq_sum_le_card_mul_sum_sq (s := topK)
      (f := fun j ↦ -hBc_herm.eigenvalues₀ j.rev)
    rw [htopK_card] at hcs
    simp_rw [neg_sq] at hcs
    linarith
  have hcs_bot : (if (2 * (Gᶜ.edgeFinset.card : ℝ)) ≤
      (m : ℝ) * ((k : ℝ) + (G.energy / 2 - G.adjSpectralRadius)) then
        ((k : ℝ) + (G.energy / 2 - G.adjSpectralRadius) -
          2 * (Gᶜ.edgeFinset.card : ℝ) / (m : ℝ)) ^ 2 else 0) ≤
      (r : ℝ) * ∑ j ∈ botR, hBc_herm.eigenvalues₀ j.rev ^ 2 := by
    split_ifs with hcond
    · have hm_pos : (0 : ℝ) < m := by positivity
      have h0 : 0 ≤ (k : ℝ) + (G.energy / 2 - G.adjSpectralRadius) -
          2 * (Gᶜ.edgeFinset.card : ℝ) / (m : ℝ) := by
        rw [sub_nonneg, div_le_iff₀ hm_pos]; linarith
      have hsq := sq_le_sq' (by linarith) hbot_ge
      have hcs := _root_.sq_sum_le_card_mul_sum_sq (s := botR)
        (f := fun j ↦ hBc_herm.eigenvalues₀ j.rev)
      rw [hbotR_card] at hcs
      linarith
    · exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hcomb : (r : ℝ) * ((k : ℝ) + (G.energy / 2 - G.adjSpectralRadius)) ^ 2 +
      (k : ℝ) * (if (2 * (Gᶜ.edgeFinset.card : ℝ)) ≤
          (m : ℝ) * ((k : ℝ) + (G.energy / 2 - G.adjSpectralRadius)) then
        ((k : ℝ) + (G.energy / 2 - G.adjSpectralRadius) -
          2 * (Gᶜ.edgeFinset.card : ℝ) / (m : ℝ)) ^ 2 else 0) ≤
      (k : ℝ) * (r : ℝ) * (B_c * B_c).trace := by
    have hsplit2 : (B_c * B_c).trace =
        (∑ j ∈ topK, hBc_herm.eigenvalues₀ j.rev ^ 2) +
        (∑ j ∈ botR, hBc_herm.eigenvalues₀ j.rev ^ 2) := by
      rw [← hsum_sq_ev, ← Finset.sum_union hdisj_KB, hunion_KB]
    have h1 := mul_le_mul_of_nonneg_left hcs_top (Nat.cast_nonneg r)
    have h2 := mul_le_mul_of_nonneg_left hcs_bot (Nat.cast_nonneg k)
    have hring : (r : ℝ) * ((k : ℝ) * ∑ j ∈ topK, hBc_herm.eigenvalues₀ j.rev ^ 2) +
        (k : ℝ) * ((r : ℝ) * ∑ j ∈ botR, hBc_herm.eigenvalues₀ j.rev ^ 2) =
        (k : ℝ) * (r : ℝ) * (B_c * B_c).trace := by
      rw [hsplit2]; ring
    linarith
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  have hmain_perp : (r : ℝ) * ((m : ℝ) * (k + (G.energy / 2 - G.adjSpectralRadius))) ^ 2 +
      (if (2 * Gᶜ.edgeFinset.card : ℝ) ≤
          (m : ℝ) * (k + (G.energy / 2 - G.adjSpectralRadius)) then
        (k : ℝ) * ((m : ℝ) * (k + (G.energy / 2 - G.adjSpectralRadius)) -
          2 * Gᶜ.edgeFinset.card) ^ 2 else 0) ≤
      (k : ℝ) * (r : ℝ) *
        (2 * (Gᶜ.edgeFinset.card : ℝ) * (m : ℝ) ^ 2 + 4 * (Gᶜ.edgeFinset.card : ℝ) ^ 2 -
          2 * (m : ℝ) * ((∑ v : Fin m, Gᶜ.degree v ^ 2 : ℕ) : ℝ)) := by
    have hm2_pos : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hcomb hm2_pos.le
    have hl : (m : ℝ) ^ 2 * ((r : ℝ) * ((k : ℝ) + (G.energy / 2 - G.adjSpectralRadius)) ^ 2 +
        (k : ℝ) * (if (2 * (Gᶜ.edgeFinset.card : ℝ)) ≤
            (m : ℝ) * ((k : ℝ) + (G.energy / 2 - G.adjSpectralRadius)) then
          ((k : ℝ) + (G.energy / 2 - G.adjSpectralRadius) -
            2 * (Gᶜ.edgeFinset.card : ℝ) / (m : ℝ)) ^ 2 else 0)) =
        (r : ℝ) * ((m : ℝ) * (k + (G.energy / 2 - G.adjSpectralRadius))) ^ 2 +
        (if (2 * (Gᶜ.edgeFinset.card : ℝ)) ≤
            (m : ℝ) * (k + (G.energy / 2 - G.adjSpectralRadius)) then
          (k : ℝ) * ((m : ℝ) * (k + (G.energy / 2 - G.adjSpectralRadius)) -
            2 * Gᶜ.edgeFinset.card) ^ 2 else 0) := by
      (split_ifs <;> field_simp [hm_ne]); ring
    have hr : (m : ℝ) ^ 2 * ((k : ℝ) * (r : ℝ) * (B_c * B_c).trace) =
        (k : ℝ) * (r : ℝ) *
          (2 * (Gᶜ.edgeFinset.card : ℝ) * (m : ℝ) ^ 2 + 4 * (Gᶜ.edgeFinset.card : ℝ) ^ 2 -
            2 * (m : ℝ) * ((∑ v : Fin m, Gᶜ.degree v ^ 2 : ℕ) : ℝ)) := by
      rw [hBc_sq_tr]
      have hcast :
          ((∑ v : Fin m, Gᶜ.degree v ^ 2 : ℕ) : ℝ) = ∑ v : Fin m, (Gᶜ.degree v : ℝ) ^ 2 := by
        push_cast; rfl
      rw [hcast]
      field_simp [hm_ne]
    linarith
  refine ⟨hmain_perp, fun hp2_eq ↦ ?_⟩
  have hk1 : k = 1 := by
    have hP2eq : P.card = 2 := by convert hp2_eq
    omega
  have hm1_card : 0 < Fintype.card (Fin (m - 1)) := by omega
  have hm_card1 : 1 < Fintype.card (Fin m) := by omega
  have hS_single : G.energy / 2 - G.adjSpectralRadius =
      G.adjEigenvalues ⟨1, hm_card1⟩ := by
    rw [hS_eq, hk1]
    have : ∑ j : Fin (Fintype.card (Fin (m - 1))),
          (if j.1 < 1 then
            G.adjEigenvalues ⟨j.1 + 1, by have := j.2; omega⟩
          else 0) =
        G.adjEigenvalues ⟨1, hm_card1⟩ := by
      rw [← Finset.sum_filter]
      have hf : Finset.univ.filter (fun j : Fin (Fintype.card (Fin (m - 1))) ↦ j.1 < 1) =
          {(⟨0, hm1_card⟩ : Fin (Fintype.card (Fin (m - 1))))} := by
        ext j; simp [Fin.ext_iff]
      rw [hf, Finset.sum_singleton]
    exact this
  have hinter_c0 := hinter_c.le_eigenvaluesInc ⟨0, hm1_card⟩
  have hm_card_pos : 0 < Fintype.card (Fin m) := by omega
  have hm_card_last : m - 1 < Fintype.card (Fin m) := by omega
  have hc_min_le : Gᶜ.adjEigenvalues ⟨m - 1, hm_card_last⟩ ≤
      hBc_herm.eigenvalues₀ ⟨m - 2, by omega⟩ := by
    have h1 : hAc_herm.eigenvaluesInc (Fin.castLE hinter_c.card_le ⟨0, hm1_card⟩) =
        Gᶜ.adjEigenvalues ⟨m - 1, hm_card_last⟩ := by
      rw [Matrix.IsHermitian.eigenvaluesInc_def, SimpleGraph.adjEigenvalues_def]
      congr 1; ext; simp [hm_card]
    have h2 : hBc_herm.eigenvaluesInc ⟨0, hm1_card⟩ =
        hBc_herm.eigenvalues₀ ⟨m - 2, by omega⟩ := by
      rw [Matrix.IsHermitian.eigenvaluesInc_def]
      congr 1; ext; simp [hm1_card_eq]; omega
    linarith
  have hrev0 : (⟨0, hm1_card⟩ : Fin (Fintype.card (Fin (m - 1)))).rev =
      ⟨m - 2, by omega⟩ := by
    ext; simp [hm1_card_eq]; omega
  have hlam1_le : G.adjEigenvalues ⟨1, hm_card1⟩ ≤
      -1 - Gᶜ.adjEigenvalues ⟨m - 1, hm_card_last⟩ := by
    have h0 := hle_eig ⟨0, hm1_card⟩
    rw [hrev0] at h0
    linarith
  have hmin_sq : 2 * Gᶜ.adjEigenvalues ⟨m - 1, hm_card_last⟩ ^ 2 ≤
      2 * (Gᶜ.edgeFinset.card : ℝ) := by
    have hrad_c : |Gᶜ.adjEigenvalues ⟨m - 1, hm_card_last⟩| ≤ Gᶜ.adjSpectralRadius := by
      rw [← SimpleGraph.spectralRadius_eq_adjSpectralRadius Gᶜ]
      exact Gᶜ.abs_adjEigenvalues_le_spectralRadius ⟨m - 1, hm_card_last⟩
    have hrad0 : Gᶜ.adjSpectralRadius = Gᶜ.adjEigenvalues ⟨0, hm_card_pos⟩ :=
      Gᶜ.adjSpectralRadius_eq_adjEigenvalues_zero
    have hsq_le : Gᶜ.adjEigenvalues ⟨m - 1, hm_card_last⟩ ^ 2 ≤
        Gᶜ.adjEigenvalues ⟨0, hm_card_pos⟩ ^ 2 := by
      rw [← sq_abs, ← hrad0]
      exact sq_le_sq' (by linarith [abs_nonneg (Gᶜ.adjEigenvalues ⟨m - 1, hm_card_last⟩),
        Gᶜ.adjSpectralRadius_nonneg]) hrad_c
    have hne : (⟨0, hm_card_pos⟩ : Fin (Fintype.card (Fin m))) ≠
        ⟨m - 1, hm_card_last⟩ := by simp [Fin.ext_iff]; omega
    have hpair : Gᶜ.adjEigenvalues ⟨0, hm_card_pos⟩ ^ 2 +
        Gᶜ.adjEigenvalues ⟨m - 1, hm_card_last⟩ ^ 2 ≤
        ∑ i : Fin (Fintype.card (Fin m)), Gᶜ.adjEigenvalues i ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, hm_card_pos⟩),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩)]
      have hrest : 0 ≤ ∑ i ∈ (Finset.univ.erase ⟨0, hm_card_pos⟩).erase ⟨m - 1, hm_card_last⟩,
          Gᶜ.adjEigenvalues i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith
    have htot_c := Gᶜ.sum_adjEigenvalues_sq_eq_two_mul_card_edgeFinset
    linarith
  have hS1_le : G.energy / 2 - G.adjSpectralRadius + 1 ≤
      -Gᶜ.adjEigenvalues ⟨m - 1, hm_card_last⟩ := by
    linarith
  have hsq1 : (G.energy / 2 - G.adjSpectralRadius + 1) ^ 2 ≤
      Gᶜ.adjEigenvalues ⟨m - 1, hm_card_last⟩ ^ 2 := by
    have : 0 ≤ G.energy / 2 - G.adjSpectralRadius + 1 := by linarith
    simpa [neg_sq] using sq_le_sq' (by linarith) hS1_le
  linarith

end ComplementInterlacing

end Papers.arxiv_2306_06860
