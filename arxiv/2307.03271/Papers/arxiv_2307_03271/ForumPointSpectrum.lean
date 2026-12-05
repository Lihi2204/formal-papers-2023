module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. R. Mirotin, "On the spectra of
   multidimensional normal discrete Hausdorff operators", arXiv:2307.03271,
   https://arxiv.org/abs/2307.03271. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03271.ForumSpectral

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-!
# Point Spectrum Characterization of Matrix-Symbol Multiplication (`[Forum]` Thm 1 `σ_p`)

This module formalizes the `[Forum, Theorem 1]` point-spectrum characterization (Mirotin,
*Forum Math.* 32, 2020) under standard Lean axioms via finite measurable minor-rank
partitioning and Cramer–adjugate eigenvectors:

`lam ∈ pointSpectrum ℂ (discreteHausdorffOp 2 c A hc hA) ↔`
`0 < volume {s : EuclideanSpace ℝ (Fin d) | (lam • 1 - matrixSymbolMatrix c a s).det = 0}`.
-/

public section

open Filter MeasureTheory Set ContinuousLinearMap
open scoped ENNReal NNReal Topology InnerProductSpace Matrix ComplexConjugate

namespace Papers.arxiv_2307_03271

section PointSpectrumCofactors

private def shiftToZero {k : ℕ} (p : Fin k) : Equiv.Perm (Fin k) where
  toFun t :=
    if t = p then ⟨0, p.pos⟩ else if h : t.1 < p.1 then ⟨t.1 + 1, by have := p.2; omega⟩ else t
  invFun t :=
    if t = ⟨0, p.pos⟩ then p
    else if t.1 ≤ p.1 then ⟨t.1 - 1, by have := t.2; omega⟩ else t
  left_inv t := by
    by_cases h1 : t = p
    · subst h1; simp
    · by_cases h2 : t.1 < p.1
      · have hne0 : (⟨t.1 + 1, by have := p.2; omega⟩ : Fin k) ≠ ⟨0, p.pos⟩ := by
          intro h
          have hv : t.1 + 1 = 0 := by simpa using congrArg Fin.val h
          omega
        have hle : t.1 + 1 ≤ p.1 := h2
        simp [h1, h2, hne0, hle]
      · have hne0 : t ≠ ⟨0, p.pos⟩ := by
          intro h
          have hv : t.1 = 0 := by simpa using congrArg Fin.val h
          have hp0 : p.1 ≠ 0 := fun hp ↦ h1 (Fin.ext (by omega))
          omega
        have hnle : ¬ t.1 ≤ p.1 := fun hle ↦ h1 (Fin.ext (by omega))
        simp [h1, h2, hne0, hnle]
  right_inv t := by
    by_cases h1 : t = ⟨0, p.pos⟩
    · subst h1; simp
    · have ht0 : t.1 ≠ 0 := fun h ↦ h1 (Fin.ext h)
      by_cases h2 : t.1 ≤ p.1
      · have hnep : (⟨t.1 - 1, by have := p.2; omega⟩ : Fin k) ≠ p := by
          intro h
          have hv : t.1 - 1 = p.1 := by simpa using congrArg Fin.val h
          omega
        have hlt : t.1 - 1 < p.1 := by omega
        simp only [h1, ↓reduceIte, h2, hnep, hlt, ↓reduceDIte]
        ext
        dsimp only
        omega
      · have hnep : t ≠ p := fun h ↦ h2 (by rw [h])
        have hnlt : ¬ t.1 < p.1 := fun hlt ↦ h2 hlt.le
        simp [h1, h2, hnep, hnlt]

private lemma sign_shiftToZero_aux :
    ∀ (k m : ℕ) (hm : m < k), Equiv.Perm.sign (shiftToZero ⟨m, hm⟩) = (-1) ^ m
  | k, 0, hm => by
    have hid : shiftToZero ⟨0, hm⟩ = 1 := by
      ext t
      by_cases ht : t = ⟨0, hm⟩
      · subst ht; simp [shiftToZero]
      · simp [shiftToZero, ht]
    rw [hid, map_one, pow_zero]
  | k, m + 1, hm => by
    have hm' : m < k := Nat.lt_of_succ_lt hm
    let p : Fin k := ⟨m, hm'⟩
    let p' : Fin k := ⟨m + 1, hm⟩
    have hne : p ≠ p' := by
      intro h
      have hv : m = m + 1 := by simpa [p, p'] using congrArg Fin.val h
      omega
    have hcomp : shiftToZero p' = shiftToZero p * Equiv.swap p p' := by
      ext t
      rw [Equiv.Perm.mul_apply]
      by_cases ht' : t = p'
      · subst ht'
        simp [shiftToZero, Equiv.swap_apply_right, p, p']
      · by_cases ht : t = p
        · subst ht
          simp [shiftToZero, Equiv.swap_apply_left, p, p']
        · have hsw : Equiv.swap p p' t = t := Equiv.swap_apply_of_ne_of_ne ht ht'
          rw [hsw]
          have htm : t.1 ≠ m := fun h ↦ ht (Fin.ext h)
          have h1 : t.1 < m + 1 ↔ t.1 < m := by omega
          simp only [shiftToZero, Equiv.coe_fn_mk, p, p', ht', ht, ↓reduceIte]
          by_cases hlt : t.1 < m
          · have hlt' : t.1 < m + 1 := by omega
            simp only [hlt, hlt', ↓reduceDIte]
          · have hlt' : ¬ t.1 < m + 1 := by omega
            simp only [hlt, hlt', ↓reduceDIte]
    rw [hcomp, map_mul, Equiv.Perm.sign_swap hne, sign_shiftToZero_aux k m hm', pow_succ]

private lemma sign_shiftToZero {k : ℕ} (p : Fin k) :
    ((Equiv.Perm.sign (shiftToZero p) : ℤ) : ℂ) = (-1) ^ (p : ℕ) := by
  have h := sign_shiftToZero_aux k p.1 p.2
  rw [Fin.eta] at h
  rw [h]
  push_cast
  rfl

private lemma submatrix_shiftToZero_eq_updateRow {m k : ℕ} (B : Matrix (Fin m) (Fin m) ℂ)
    (f₀ g₀ : Fin k → Fin m) (i₀ j₀ : Fin m) (p : Fin k) :
    ((B.submatrix (Fin.cons i₀ f₀) (Fin.cons j₀ g₀)).submatrix
        p.succ.succAbove Fin.succ).submatrix (shiftToZero p) id =
      (B.submatrix f₀ g₀).updateRow p (fun q ↦ B i₀ (g₀ q)) := by
  ext t q
  simp only [Matrix.submatrix_apply, id_eq, Fin.cons_succ]
  by_cases htp : t = p
  · subst htp
    have hsz : shiftToZero t t = ⟨0, t.pos⟩ := by simp [shiftToZero]
    have hlt0 : (⟨0, t.pos⟩ : Fin k).castSucc < t.succ := by
      change 0 < t.1 + 1
      omega
    have hsa : t.succ.succAbove ⟨0, t.pos⟩ = 0 := by
      rw [Fin.succAbove_of_castSucc_lt _ _ hlt0]
      exact Fin.ext rfl
    rw [hsz, hsa, Fin.cons_zero, Matrix.updateRow_self]
  · simp only [Matrix.updateRow_apply, htp, ↓reduceIte]
    by_cases hlt : t.1 < p.1
    · have hsz : shiftToZero p t = ⟨t.1 + 1, by have := p.2; omega⟩ := by
        simp only [shiftToZero, Equiv.coe_fn_mk, htp, ↓reduceIte, hlt, ↓reduceDIte]
      have hlt' : (⟨t.1 + 1, by have := p.2; omega⟩ : Fin k).castSucc < p.succ := by
        change t.1 + 1 < p.1 + 1
        omega
      have hsa : p.succ.succAbove ⟨t.1 + 1, by have := p.2; omega⟩ = t.succ := by
        rw [Fin.succAbove_of_castSucc_lt _ _ hlt']
        exact Fin.ext rfl
      rw [hsz, hsa, Fin.cons_succ]
      rfl
    · have hsz : shiftToZero p t = t := by
        simp only [shiftToZero, Equiv.coe_fn_mk, htp, ↓reduceIte, hlt, ↓reduceDIte]
      have hgt : p.1 < t.1 := lt_of_le_of_ne (not_lt.mp hlt) fun heq ↦ htp (Fin.ext heq.symm)
      have hle' : p.succ ≤ t.castSucc := by
        change p.1 + 1 ≤ t.1
        omega
      have hsa : p.succ.succAbove t = t.succ :=
        Fin.succAbove_of_le_castSucc _ _ hle'
      rw [hsz, hsa, Fin.cons_succ]
      rfl

private lemma det_submatrix_cons_eq_dotProduct {m k : ℕ} (B : Matrix (Fin m) (Fin m) ℂ)
    (f₀ g₀ : Fin k → Fin m) (i₀ j₀ : Fin m) :
    let M : Matrix (Fin k) (Fin k) ℂ := B.submatrix f₀ g₀
    let b : Fin k → ℂ := fun p ↦ -(B (f₀ p) j₀)
    let u : Fin k → ℂ := M.adjugate *ᵥ b
    (B.submatrix (Fin.cons i₀ f₀) (Fin.cons j₀ g₀)).det =
      B i₀ j₀ * M.det + ∑ q : Fin k, B i₀ (g₀ q) * u q := by
  intro M b u
  let N := B.submatrix (Fin.cons i₀ f₀) (Fin.cons j₀ g₀)
  rw [Matrix.det_succ_column_zero N, Fin.sum_univ_succ]
  congr 1
  · simp [N, M]
  · let row : Fin k → ℂ := fun q ↦ B i₀ (g₀ q)
    have hterm : ∀ p : Fin k,
        (-1 : ℂ) ^ (p.succ : ℕ) * N p.succ 0 * (N.submatrix p.succ.succAbove Fin.succ).det =
          b p * (M.updateRow p row).det := by
      intro p
      have hupd := congrArg Matrix.det (submatrix_shiftToZero_eq_updateRow B f₀ g₀ i₀ j₀ p)
      rw [Matrix.det_permute, sign_shiftToZero] at hupd
      have hsub_det : (N.submatrix p.succ.succAbove Fin.succ).det =
          (-1 : ℂ) ^ (p : ℕ) * (M.updateRow p row).det := by
        calc (N.submatrix p.succ.succAbove Fin.succ).det
            = ((-1 : ℂ) ^ (p : ℕ) * (-1 : ℂ) ^ (p : ℕ)) *
                (N.submatrix p.succ.succAbove Fin.succ).det := by
                rw [← mul_pow]; norm_num
          _ = (-1 : ℂ) ^ (p : ℕ) *
                ((-1 : ℂ) ^ (p : ℕ) * (N.submatrix p.succ.succAbove Fin.succ).det) := by ring
          _ = (-1 : ℂ) ^ (p : ℕ) * (M.updateRow p row).det := by
                rw [← hupd]
      rw [hsub_det]
      have hNp : N p.succ 0 = B (f₀ p) j₀ := rfl
      rw [hNp]
      have hpow : (-1 : ℂ) ^ (p.succ : ℕ) * (-1 : ℂ) ^ (p : ℕ) = -1 := by
        rw [Fin.val_succ, pow_add, pow_one]
        calc (-1 : ℂ) ^ (p : ℕ) * (-1) * (-1 : ℂ) ^ (p : ℕ)
            = (-1) * ((-1 : ℂ) ^ (p : ℕ) * (-1 : ℂ) ^ (p : ℕ)) := by ring
          _ = (-1) * 1 := by rw [← mul_pow]; norm_num
          _ = -1 := mul_one _
      calc (-1 : ℂ) ^ (p.succ : ℕ) * B (f₀ p) j₀ *
            ((-1 : ℂ) ^ (p : ℕ) * (M.updateRow p row).det)
          = ((-1 : ℂ) ^ (p.succ : ℕ) * (-1 : ℂ) ^ (p : ℕ)) * B (f₀ p) j₀ *
              (M.updateRow p row).det := by ring
        _ = b p * (M.updateRow p row).det := by
              rw [hpow]
              dsimp only [b]
              ring
    simp_rw [hterm]
    have hupd_eq : ∀ p : Fin k,
        (M.updateRow p row).det = ((M.adjugate)ᵀ *ᵥ row) p := fun p ↦ by
      rw [← Matrix.det_transpose, ← Matrix.updateCol_transpose, ← Matrix.cramer_apply,
        Matrix.cramer_eq_adjugate_mulVec, Matrix.adjugate_transpose]
    simp_rw [hupd_eq]
    change b ⬝ᵥ (M.adjugateᵀ *ᵥ row) = ∑ q : Fin k, row q * (M.adjugate *ᵥ b) q
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct]
    refine Finset.sum_congr rfl fun q _ ↦ mul_comm _ _

end PointSpectrumCofactors

section ForumPointSpectrum

private def cons_embedding {k m : ℕ} (i₀ : Fin m) (f₀ : Fin k ↪ Fin m) (hi₀ : i₀ ∉ Set.range f₀) :
    Fin (k + 1) ↪ Fin m :=
  ⟨Fin.cons i₀ f₀, fun a b hab ↦ by
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
    · rfl
    · simp only [Fin.cons_zero, Fin.cons_succ] at hab
      exact absurd ⟨b', hab.symm⟩ hi₀
    · simp only [Fin.cons_succ, Fin.cons_zero] at hab
      exact absurd ⟨a', hab⟩ hi₀
    · simp only [Fin.cons_succ] at hab
      exact congrArg Fin.succ (f₀.injective hab)⟩

private lemma det_submatrix_eq_zero_of_full {m : ℕ} (B : Matrix (Fin m) (Fin m) ℂ)
    (hB : B.det = 0) (f g : Fin m ↪ Fin m) :
    (B.submatrix f g).det = 0 := by
  let ef : Fin m ≃ Fin m := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨f.injective, rfl⟩)
  let eg : Fin m ≃ Fin m := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr
    ⟨g.injective, rfl⟩)
  have hsub : B.submatrix f g = (B.submatrix id (ef.symm.trans eg)).submatrix ef ef := by
    ext i j
    simp [ef, eg]
  rw [hsub, Matrix.det_submatrix_equiv_self, Matrix.det_permute', hB, mul_zero]

/-- **`[Forum]` Theorem 1 (`σ_p`) for matrix-symbol multiplication**:
`lam ∈ pointSpectrum ℂ (decomposableOp volume (matrixSymbol c a) _)` if and only if
`{s | (lam • 1 - matrixSymbolMatrix c a s).det = 0}` has positive Lebesgue measure. -/
theorem mem_pointSpectrum_decomposable_matrixSymbol_iff {d : ℕ} {c : ℤ → ℂ} {a : ℤ → Fin d → ℝ}
    (hc : HasFiniteHausdorffNorm 2 c (fun k ↦ Matrix.diagonal (a k))) (lam : ℂ) :
    lam ∈ pointSpectrum ℂ (decomposableOp volume (matrixSymbol c a) (memLp_top_matrixSymbol hc)) ↔
      0 < (volume : Measure (EuclideanSpace ℝ (Fin d)))
        {s : EuclideanSpace ℝ (Fin d) |
          (lam • (1 : Matrix (Octant d) (Octant d) ℂ) - matrixSymbolMatrix c a s).det = 0} := by
  let Φ := matrixSymbol c a
  let hΦ := memLp_top_matrixSymbol hc
  let T := decomposableOp volume Φ hΦ
  let Bmat : EuclideanSpace ℝ (Fin d) → Matrix (Octant d) (Octant d) ℂ :=
    fun s ↦ lam • 1 - matrixSymbolMatrix c a s
  let E : Set (EuclideanSpace ℝ (Fin d)) := {s | (Bmat s).det = 0}
  have hE_cl : IsClosed E :=
    (isClosed_singleton (x := (0 : ℂ))).preimage (continuous_det_sub_matrixSymbolMatrix hc lam)
  have hE_meas : MeasurableSet E := hE_cl.measurableSet
  constructor
  · intro hlam
    rw [mem_pointSpectrum_iff] at hlam
    have hex : ∃ G : DirectIntegral (volume : Measure (EuclideanSpace ℝ (Fin d)))
        (EuclideanSpace ℂ (Octant d)), G ≠ 0 ∧ (T - lam • 1) G = 0 := by
      by_contra hall
      push Not at hall
      apply hlam
      rw [Submodule.eq_bot_iff _]
      intro G hG
      by_contra hG0
      exact hall G hG0 (LinearMap.mem_ker.mp hG)
    obtain ⟨G, hG_ne, hTG⟩ := hex
    have hTG_ae : ∀ᵐ s ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
        Matrix.toEuclideanLin (Bmat s) (G s) = 0 := by
      have hsub : T G = lam • G := sub_eq_zero.mp (by simpa [sub_apply, smul_apply] using hTG)
      filter_upwards [decomposableOp_apply_ae Φ hΦ G, Lp.coeFn_smul lam G] with s hs1 hs2
      have hG_eq : Φ s (G s) = lam • G s := by
        have hcoe : (T G : EuclideanSpace ℝ (Fin d) → _) s = (lam • G : _ → _) s := by rw [hsub]
        rw [hs1, hs2, Pi.smul_apply] at hcoe
        exact hcoe
      have hB_eq : (Matrix.toEuclideanLin (Bmat s) :
          EuclideanSpace ℂ (Octant d) →ₗ[ℂ] _).toContinuousLinearMap (G s) =
          (lam • 1 - Φ s) (G s) :=
        DFunLike.congr_fun (toEuclideanLin_sub_smul_matrixSymbolMatrix c a lam s) (G s)
      change (Matrix.toEuclideanLin (Bmat s) :
          EuclideanSpace ℂ (Octant d) →ₗ[ℂ] _).toContinuousLinearMap (G s) = 0
      rw [hB_eq]
      simp [hG_eq]
    have hpos_supp : ¬ (∀ᵐ s ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), G s = 0) := by
      intro hae0
      apply hG_ne
      refine Lp.ext ?_
      filter_upwards [hae0, Lp.coeFn_zero (EuclideanSpace ℂ (Octant d)) 2 volume] with s h1 h2
      rw [h1, h2]
      rfl
    have hE_pos : (volume : Measure (EuclideanSpace ℝ (Fin d))) E ≠ 0 := by
      intro hE0
      apply hpos_supp
      have hE_ae : ∀ᵐ s ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), s ∉ E :=
        ae_iff.mpr (by simpa using hE0)
      filter_upwards [hTG_ae, hE_ae] with s hBs hsE
      by_contra hGs0
      apply hsE
      change (Bmat s).det = 0
      refine Matrix.exists_mulVec_eq_zero_iff.mp ?_
      refine ⟨(G s).ofLp, fun h0 ↦ hGs0 (EuclideanSpace.equiv (Octant d) ℂ |>.injective h0), ?_⟩
      simpa [Matrix.toLpLin_apply] using congrArg WithLp.ofLp hBs
    exact pos_iff_ne_zero.mpr hE_pos
  · intro hE_pos
    have hcover_E : E = ⋃ R : ℕ, E ∩ Metric.ball 0 ((R : ℝ) + 1) := by
      ext s
      refine ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
      · obtain ⟨R, hR⟩ := exists_nat_gt ‖s‖
        exact Set.mem_iUnion.mpr ⟨R, hs, by
          rw [Metric.mem_ball, dist_zero_right]
          linarith⟩
      · obtain ⟨R, hs, _⟩ := Set.mem_iUnion.mp hs
        exact hs
    have hexR : ∃ R : ℕ, 0 < (volume : Measure (EuclideanSpace ℝ (Fin d)))
        (E ∩ Metric.ball 0 ((R : ℝ) + 1)) := by
      by_contra hnot
      push Not at hnot
      have h0 : (volume : Measure (EuclideanSpace ℝ (Fin d))) E = 0 := by
        rw [hcover_E]
        exact measure_iUnion_null fun R ↦ nonpos_iff_eq_zero.mp (hnot R)
      exact hE_pos.ne' h0
    obtain ⟨R, hER_pos⟩ := hexR
    let E₀ : Set (EuclideanSpace ℝ (Fin d)) := E ∩ Metric.ball 0 ((R : ℝ) + 1)
    have hE₀_meas : MeasurableSet E₀ := hE_meas.inter Metric.isOpen_ball.measurableSet
    have hE₀_top : (volume : Measure (EuclideanSpace ℝ (Fin d))) E₀ ≠ ⊤ :=
      (measure_mono Set.inter_subset_right |>.trans_lt
        (MeasureTheory.measure_ball_lt_top (x := (0 : EuclideanSpace ℝ (Fin d)))
          (r := (R : ℝ) + 1))).ne
    let m : ℕ := Fintype.card (Octant d)
    have hm_pos : 0 < m := Fintype.card_pos
    let e : Fin m ≃ Octant d := (Fintype.equivFin (Octant d)).symm
    let B' : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℂ :=
      fun s ↦ (Bmat s).submatrix e e
    let W (k : Fin m) (f₀ g₀ : Fin k.1 ↪ Fin m) : Set (EuclideanSpace ℝ (Fin d)) :=
      {s ∈ E₀ | ((B' s).submatrix f₀ g₀).det ≠ 0 ∧
        ∀ f' g' : Fin (k.1 + 1) ↪ Fin m, ((B' s).submatrix f' g').det = 0}
    have hW_cover : E₀ ⊆ ⋃ (p : Σ k : Fin m, (Fin k.1 ↪ Fin m) × (Fin k.1 ↪ Fin m)),
        W p.1 p.2.1 p.2.2 := by
      intro s hsE₀
      classical
      let S_fin : Finset (Fin m) := Finset.univ.filter fun k : Fin m ↦
        ∃ f₀ g₀ : Fin k.1 ↪ Fin m, ((B' s).submatrix f₀ g₀).det ≠ 0
      have h0_mem : (⟨0, hm_pos⟩ : Fin m) ∈ S_fin := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ⟨⟨Fin.elim0, fun a ↦ a.elim0⟩,
          ⟨Fin.elim0, fun a ↦ a.elim0⟩, ?_⟩⟩
        simp
      obtain ⟨k₀, hk₀_mem, hk₀_max⟩ := S_fin.exists_max_image id ⟨⟨0, hm_pos⟩, h0_mem⟩
      rw [Finset.mem_filter] at hk₀_mem
      obtain ⟨f₀, g₀, hdet0⟩ := hk₀_mem.2
      refine Set.mem_iUnion.mpr ⟨⟨k₀, f₀, g₀⟩, hsE₀, hdet0, fun f' g' ↦ ?_⟩
      by_cases hfull : k₀.1 + 1 = m
      · let eq_m : Fin m ≃ Fin (k₀.1 + 1) := finCongr hfull.symm
        have hB'_det : (B' s).det = 0 := by
          rw [show B' s = (Bmat s).submatrix e e from rfl, Matrix.det_submatrix_equiv_self]
          exact hsE₀.1
        have hdet_eq := det_submatrix_eq_zero_of_full (B' s) hB'_det (eq_m.toEmbedding.trans f')
          (eq_m.toEmbedding.trans g')
        have hrel : (B' s).submatrix (eq_m.toEmbedding.trans f') (eq_m.toEmbedding.trans g') =
            ((B' s).submatrix f' g').submatrix eq_m eq_m := by
          ext i j; rfl
        rwa [hrel, Matrix.det_submatrix_equiv_self] at hdet_eq
      · have hlt : k₀.1 + 1 < m := by omega
        by_contra hne0
        have hk1_mem : (⟨k₀.1 + 1, hlt⟩ : Fin m) ∈ S_fin := by
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, f', g', hne0⟩
        have hle := hk₀_max ⟨k₀.1 + 1, hlt⟩ hk1_mem
        change k₀.1 + 1 ≤ k₀.1 at hle
        omega
    have hexW : ∃ (k : Fin m) (f₀ g₀ : Fin k.1 ↪ Fin m),
        0 < (volume : Measure (EuclideanSpace ℝ (Fin d))) (W k f₀ g₀) := by
      by_contra hnot
      push Not at hnot
      have h0 : (volume : Measure (EuclideanSpace ℝ (Fin d))) E₀ = 0 :=
        measure_mono_null hW_cover (measure_iUnion_null fun p ↦ nonpos_iff_eq_zero.mp
          (hnot p.1 p.2.1 p.2.2))
      exact hER_pos.ne' h0
    obtain ⟨k₀, f₀, g₀, hW_pos⟩ := hexW
    have hW_meas : MeasurableSet (W k₀ f₀ g₀) := by
      have hcont_minor : ∀ {r : ℕ} (f g : Fin r ↪ Fin m),
          Continuous fun s ↦ ((B' s).submatrix f g).det := fun {r} f g ↦ by
        have hdet : (fun s ↦ ((B' s).submatrix f g).det) =
            fun s ↦ ∑ π : Equiv.Perm (Fin r),
              (Equiv.Perm.sign π : ℂ) * ∏ p : Fin r,
                (Bmat s) (e (f (π p))) (e (g p)) := by
          ext s
          rw [Matrix.det_apply]
          refine Finset.sum_congr rfl fun π _ ↦ ?_
          simp [Units.smul_def, zsmul_eq_mul, B']
        rw [hdet]
        refine continuous_finsetSum _ fun π _ ↦ continuous_const.mul
          (continuous_finsetProd _ fun p _ ↦ ?_)
        exact continuous_const.sub (continuous_matrixSymbolMatrix_entry hc _ _)
      have hopen0 : MeasurableSet
          {s : EuclideanSpace ℝ (Fin d) | ((B' s).submatrix f₀ g₀).det ≠ 0} :=
        (isClosed_singleton (x := (0 : ℂ))).isOpen_compl.preimage
          (hcont_minor f₀ g₀) |>.measurableSet
      have hcl_all : MeasurableSet
          (⋂ (p : (Fin (k₀.1 + 1) ↪ Fin m) × (Fin (k₀.1 + 1) ↪ Fin m)),
            {s : EuclideanSpace ℝ (Fin d) | ((B' s).submatrix p.1 p.2).det = 0}) :=
        MeasurableSet.iInter fun p ↦
          ((isClosed_singleton (x := (0 : ℂ))).preimage (hcont_minor p.1 p.2)).measurableSet
      have heq : W k₀ f₀ g₀ = E₀ ∩ ({s | ((B' s).submatrix f₀ g₀).det ≠ 0} ∩
          ⋂ (p : (Fin (k₀.1 + 1) ↪ Fin m) × (Fin (k₀.1 + 1) ↪ Fin m)),
            {s | ((B' s).submatrix p.1 p.2).det = 0}) := by
        ext s
        simp only [W, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, Prod.forall]
      rw [heq]
      exact hE₀_meas.inter (hopen0.inter hcl_all)
    have hW_top : (volume : Measure (EuclideanSpace ℝ (Fin d))) (W k₀ f₀ g₀) ≠ ⊤ :=
      (measure_mono (fun _ (hs : _ ∈ W k₀ f₀ g₀) ↦ hs.1) |>.trans_lt
        (lt_top_iff_ne_top.mpr hE₀_top)).ne
    have hj₀ : ∃ j₀ : Fin m, j₀ ∉ Set.range g₀ := by
      by_contra hall
      push Not at hall
      have hsurj : Function.Surjective g₀ := fun j ↦ hall j
      have hcard := Fintype.card_le_of_surjective g₀ hsurj
      rw [Fintype.card_fin, Fintype.card_fin] at hcard
      omega
    obtain ⟨j₀, hj₀⟩ := hj₀
    let invg : Fin m → Option (Fin k₀.1) := fun j ↦
      if h : ∃ q : Fin k₀.1, g₀ q = j then some (Classical.choose h) else none
    have hinvg_some : ∀ q : Fin k₀.1, invg (g₀ q) = some q := fun q ↦ by
      dsimp only [invg]
      split_ifs with h
      · exact congrArg some (g₀.injective (Classical.choose_spec h))
      · exact absurd ⟨q, rfl⟩ h
    have hinvg_j₀ : invg j₀ = none := by
      have h : ¬ ∃ q : Fin k₀.1, g₀ q = j₀ := fun ⟨q, hq⟩ ↦ hj₀ ⟨q, hq⟩
      simp [invg, h]
    let Mmat : EuclideanSpace ℝ (Fin d) → Matrix (Fin k₀.1) (Fin k₀.1) ℂ :=
      fun s ↦ (B' s).submatrix f₀ g₀
    let bvec : EuclideanSpace ℝ (Fin d) → Fin k₀.1 → ℂ :=
      fun s p ↦ -(B' s (f₀ p) j₀)
    let uvec : EuclideanSpace ℝ (Fin d) → Fin k₀.1 → ℂ :=
      fun s ↦ (Mmat s).adjugate *ᵥ (bvec s)
    let w' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Octant d) := fun s ↦
      (EuclideanSpace.equiv (Octant d) ℂ).symm fun σ ↦
        let j := e.symm σ
        match invg j with
        | some q => uvec s q
        | none => if j = j₀ then (Mmat s).det else 0
    have hw'_apply : ∀ (s : EuclideanSpace ℝ (Fin d)) (j : Fin m),
        w' s (e j) = match invg j with
          | some q => uvec s q
          | none => if j = j₀ then (Mmat s).det else 0 := fun s j ↦ by
      change (match invg (e.symm (e j)) with | some q => uvec s q | none => _) = _
      rw [e.symm_apply_apply]
    have hw'_cont : Continuous w' := by
      have hB'_cont : ∀ i j : Fin m, Continuous fun s ↦ B' s i j := fun i j ↦
        continuous_const.sub (continuous_matrixSymbolMatrix_entry hc (e i) (e j))
      have hM_det_cont : Continuous fun s ↦ (Mmat s).det := by
        have hdet : (fun s ↦ (Mmat s).det) =
            fun s ↦ ∑ π : Equiv.Perm (Fin k₀.1),
              (Equiv.Perm.sign π : ℂ) * ∏ p : Fin k₀.1, B' s (f₀ (π p)) (g₀ p) := by
          ext s; rw [Matrix.det_apply]
          refine Finset.sum_congr rfl fun π _ ↦ ?_
          simp [Units.smul_def, zsmul_eq_mul, Mmat]
        rw [hdet]
        exact continuous_finsetSum _ fun π _ ↦ continuous_const.mul
          (continuous_finsetProd _ fun p _ ↦ hB'_cont _ _)
      have hu_cont : ∀ q : Fin k₀.1, Continuous fun s ↦ uvec s q := fun q ↦ by
        have hadj_cont : ∀ i p : Fin k₀.1, Continuous fun s ↦ (Mmat s).adjugate i p :=
          fun i p ↦ by
            have hadj_eq : (fun s ↦ (Mmat s).adjugate i p) =
                fun s ↦ ((Mmat s).updateRow p (Pi.single i 1)).det :=
              funext fun s ↦ Matrix.adjugate_apply (Mmat s) i p
            rw [hadj_eq]
            have hdet : (fun s ↦ ((Mmat s).updateRow p (Pi.single i 1)).det) =
                fun s ↦ ∑ π : Equiv.Perm (Fin k₀.1),
                  (Equiv.Perm.sign π : ℂ) * ∏ t : Fin k₀.1,
                    ((Mmat s).updateRow p (Pi.single i 1)) (π t) t := by
              ext s; rw [Matrix.det_apply]
              refine Finset.sum_congr rfl fun π _ ↦ ?_
              simp [Units.smul_def, zsmul_eq_mul]
            rw [hdet]
            refine continuous_finsetSum _ fun π _ ↦ continuous_const.mul
              (continuous_finsetProd _ fun t _ ↦ ?_)
            by_cases hrow : π t = p
            · simp [Matrix.updateRow_apply, hrow, continuous_const]
            · simp only [Matrix.updateRow_apply, hrow, ↓reduceIte, Mmat, Matrix.submatrix_apply]
              exact hB'_cont _ _
        have hueq : (fun s ↦ uvec s q) =
            fun s ↦ ∑ p : Fin k₀.1, (Mmat s).adjugate q p * bvec s p := rfl
        rw [hueq]
        exact continuous_finsetSum _ fun p _ ↦ (hadj_cont q p).mul (hB'_cont _ _).neg
      refine (EuclideanSpace.equiv (Octant d) ℂ).symm.continuous.comp (continuous_pi fun σ ↦ ?_)
      dsimp only
      cases h : invg (e.symm σ) with
      | some q =>
          dsimp only
          exact hu_cont q
      | none =>
          dsimp only
          by_cases hj : e.symm σ = j₀
          · simp only [hj, ↓reduceIte]
            exact hM_det_cont
          · simp only [hj, ↓reduceIte]
            exact continuous_const
    let C₂ : ℝ := max 1 (‖lam‖ + hausdorffNorm 2 c (fun k ↦ Matrix.diagonal (a k)))
    have hC₂ : 0 ≤ C₂ := le_trans zero_le_one (le_max_left _ _)
    have hB'_bound : ∀ s i j, ‖B' s i j‖ ≤ C₂ := fun s i j ↦ by
      dsimp only [B', Bmat]
      rw [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
      refine (norm_sub_le _ _).trans ?_
      have h1 : ‖lam • (if e i = e j then (1 : ℂ) else 0)‖ ≤ ‖lam‖ := by
        by_cases hij : e i = e j <;> simp [hij]
      have h2 : ‖matrixSymbolMatrix c a s (e i) (e j)‖ ≤
          hausdorffNorm 2 c (fun k ↦ Matrix.diagonal (a k)) := by
        rw [matrixSymbolMatrix_apply]
        exact norm_matrixSymbolEntry_le hc (e i) (e j) s
      exact (add_le_add h1 h2).trans (le_max_right _ _)
    let Cdet : ℝ := ((Nat.factorial k₀.1 : ℕ) : ℝ) * C₂ ^ k₀.1
    have hCdet : 0 ≤ Cdet := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hC₂ _)
    have hM_det_bound : ∀ s, ‖(Mmat s).det‖ ≤ Cdet := fun s ↦
      (norm_det_le_of_entry_le (C := C₂) (Mmat s) fun i j ↦ hB'_bound s _ _).trans_eq
        (by simp [Cdet])
    have hu_bound : ∀ s q, ‖uvec s q‖ ≤ (k₀.1 : ℝ) * Cdet * C₂ := fun s q ↦ by
      dsimp only [uvec]
      rw [Matrix.mulVec]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ p : Fin k₀.1, ‖(Mmat s).adjugate q p * bvec s p‖
          = ∑ p : Fin k₀.1, ‖(Mmat s).adjugate q p‖ * ‖bvec s p‖ := by simp_rw [norm_mul]
        _ ≤ ∑ _p : Fin k₀.1, Cdet * C₂ := by
            refine Finset.sum_le_sum fun p _ ↦ mul_le_mul ?_ ?_ (norm_nonneg _) hCdet
            · rw [Matrix.adjugate_apply]
              refine (norm_det_le_of_entry_le (C := C₂) _ fun i j ↦ ?_).trans_eq
                (by simp [Cdet])
              by_cases hrow : i = p
              · simp only [Matrix.updateRow_apply, hrow, ↓reduceIte]
                by_cases hj : j = q
                · simp only [hj, Pi.single_eq_same, norm_one]
                  exact le_max_left 1 _
                · simp only [Pi.single_apply, hj, ↓reduceIte, norm_zero]
                  exact hC₂
              · simp only [Matrix.updateRow_apply, hrow, ↓reduceIte]
                exact hB'_bound s _ _
            · dsimp only [bvec]; rw [norm_neg]; exact hB'_bound s _ _
        _ = (k₀.1 : ℝ) * Cdet * C₂ := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
    let Ccoord : ℝ := max Cdet ((k₀.1 : ℝ) * Cdet * C₂)
    have hCcoord : 0 ≤ Ccoord := le_trans hCdet (le_max_left _ _)
    have hw'_bound : ∀ s, ‖w' s‖ ≤ Real.sqrt m * Ccoord := fun s ↦ by
      rw [EuclideanSpace.norm_eq]
      have hsq : ∑ σ : Octant d, ‖w' s σ‖ ^ 2 ≤ m * Ccoord ^ 2 := by
        calc ∑ σ : Octant d, ‖w' s σ‖ ^ 2 ≤ ∑ _σ : Octant d, Ccoord ^ 2 := by
              refine Finset.sum_le_sum fun σ _ ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ 2
              change ‖match invg (e.symm σ) with | some q => uvec s q | none => _‖ ≤ Ccoord
              cases h : invg (e.symm σ) with
              | some q => exact (hu_bound s q).trans (le_max_right _ _)
              | none =>
                  by_cases hj : e.symm σ = j₀
                  · simp only [hj, ↓reduceIte]
                    exact (hM_det_bound s).trans (le_max_left _ _)
                  · simp only [hj, ↓reduceIte, norm_zero]
                    exact hCcoord
          _ = m * Ccoord ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      calc Real.sqrt (∑ σ : Octant d, ‖w' s σ‖ ^ 2)
          ≤ Real.sqrt ((m : ℝ) * Ccoord ^ 2) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt m * Ccoord := by
            rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hCcoord]
    let g_fun : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Octant d) :=
      (W k₀ f₀ g₀).indicator w'
    have hg_mem : MemLp g_fun 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
      change eLpNorm ((W k₀ f₀ g₀).indicator w') 2 volume < ∞
      rw [eLpNorm_indicator_eq_eLpNorm_restrict hW_meas.nullMeasurableSet]
      have : IsFiniteMeasure
          ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (W k₀ f₀ g₀)) :=
        ⟨by simpa using hW_top.lt_top⟩
      exact (MemLp.of_bound hw'_cont.aestronglyMeasurable (Real.sqrt m * Ccoord)
        (.of_forall hw'_bound) |>.mono_exponent le_top).eLpNorm_lt_top
    let G : DirectIntegral (volume : Measure (EuclideanSpace ℝ (Fin d)))
        (EuclideanSpace ℂ (Octant d)) := hg_mem.toLp g_fun
    have hG_ne : G ≠ 0 := by
      intro hG0
      have hG_coe : (G : EuclideanSpace ℝ (Fin d) → _) =ᵐ[volume]
          (0 : EuclideanSpace ℝ (Fin d) → _) := by
        rw [hG0]
        exact Lp.coeFn_zero (EuclideanSpace ℂ (Octant d)) 2 volume
      have hae : (W k₀ f₀ g₀).indicator w' =ᵐ[volume] (0 : EuclideanSpace ℝ (Fin d) → _) :=
        hg_mem.coeFn_toLp.symm.trans hG_coe
      have hae_res : ∀ᵐ s ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (W k₀ f₀ g₀)),
          w' s = 0 := by
        filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem hW_meas] with s hs1 hsW
        simpa [Set.indicator_of_mem hsW] using hs1
      have hneBot : (ae ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
          (W k₀ f₀ g₀))).NeBot := ae_neBot.mpr (by simpa using hW_pos.ne')
      have hae_all := hae_res.and (ae_restrict_mem hW_meas)
      obtain ⟨s, hs0, hsW⟩ := hae_all.exists
      have h0j : w' s (e j₀) = 0 := congrArg (fun v : EuclideanSpace ℂ (Octant d) ↦ v (e j₀)) hs0
      rw [hw'_apply, hinvg_j₀] at h0j
      simp only [↓reduceIte] at h0j
      exact hsW.2.1 h0j
    have hTG : T G = lam • G := by
      refine Lp.ext ?_
      filter_upwards [decomposableOp_apply_ae Φ hΦ G, Lp.coeFn_smul lam G,
        hg_mem.coeFn_toLp] with s hsT hslam hsG
      rw [hsT, hslam, Pi.smul_apply, hsG]
      by_cases hsW : s ∈ W k₀ f₀ g₀
      · dsimp only [g_fun]
        rw [Set.indicator_of_mem hsW]
        have hsub0 :
            (lam • (1 : EuclideanSpace ℂ (Octant d) →L[ℂ] EuclideanSpace ℂ (Octant d)) - Φ s)
              (w' s) = 0 := by
          rw [← toEuclideanLin_sub_smul_matrixSymbolMatrix c a lam s]
          ext σ
          change (Bmat s *ᵥ (w' s).ofLp) σ = 0
          obtain ⟨i, rfl⟩ := e.surjective σ
          have hdot : (Bmat s *ᵥ (w' s).ofLp) (e i) = ∑ j : Fin m, B' s i j * w' s (e j) := by
            rw [Matrix.mulVec, dotProduct]
            exact Fintype.sum_equiv e.symm _ _ fun σ' ↦ by
              simp [B', e.apply_symm_apply]
          rw [hdot]
          have hcol_split : ∑ j : Fin m, B' s i j * w' s (e j) =
              B' s i j₀ * (Mmat s).det + ∑ q : Fin k₀.1, B' s i (g₀ q) * uvec s q := by
            have hterm_mem : ∀ q : Fin k₀.1, B' s i (g₀ q) * w' s (e (g₀ q)) =
                B' s i (g₀ q) * uvec s q := fun q ↦ by
              rw [hw'_apply, hinvg_some q]
            have hj₀_term : B' s i j₀ * w' s (e j₀) = B' s i j₀ * (Mmat s).det := by
              rw [hw'_apply, hinvg_j₀]
              simp
            have hother : ∀ j : Fin m, j ≠ j₀ → j ∉ Set.range g₀ →
                B' s i j * w' s (e j) = 0 := fun j hne hnot ↦ by
              rw [hw'_apply]
              have hnone : invg j = none := by
                have hn : ¬ ∃ q : Fin k₀.1, g₀ q = j := fun ⟨q, hq⟩ ↦ hnot ⟨q, hq⟩
                simp [invg, hn]
              rw [hnone]
              simp [hne]
            let S : Finset (Fin m) := insert j₀ (Finset.univ.image g₀)
            have hj₀_not_img : j₀ ∉ Finset.univ.image g₀ := by
              simp only [Finset.mem_image, Finset.mem_univ, true_and]
              exact hj₀
            rw [← Finset.sum_subset (Finset.subset_univ S) (fun j _ hjS ↦ by
              refine hother j ?_ ?_
              · exact fun h ↦ hjS (h ▸ Finset.mem_insert_self j₀ _)
              · rintro ⟨q, rfl⟩
                exact hjS (Finset.mem_insert_of_mem
                  (Finset.mem_image_of_mem g₀ (Finset.mem_univ q))))]
            rw [Finset.sum_insert hj₀_not_img, hj₀_term,
              Finset.sum_image (fun q₁ _ q₂ _ h ↦ g₀.injective h)]
            congr 1
            exact Finset.sum_congr rfl fun q _ ↦ hterm_mem q
          rw [hcol_split]
          by_cases hi : ∃ p : Fin k₀.1, f₀ p = i
          · obtain ⟨p, rfl⟩ := hi
            have hrow : ∑ q : Fin k₀.1, B' s (f₀ p) (g₀ q) * uvec s q =
                ((Mmat s) *ᵥ uvec s) p := rfl
            have hmul : Mmat s *ᵥ uvec s = (Mmat s).det • bvec s := by
              dsimp only [uvec]
              rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
            rw [hrow, hmul, Pi.smul_apply, smul_eq_mul]
            dsimp only [bvec]
            ring
          · let f' := cons_embedding i f₀ hi
            let g' := cons_embedding j₀ g₀ hj₀
            have hdet_zero := hsW.2.2 f' g'
            have hdet_eq := det_submatrix_cons_eq_dotProduct (B' s) f₀ g₀ i j₀
            change ((B' s).submatrix (Fin.cons i f₀) (Fin.cons j₀ g₀)).det = _ at hdet_eq
            change ((B' s).submatrix (Fin.cons i f₀) (Fin.cons j₀ g₀)).det = 0 at hdet_zero
            rw [← hdet_eq]
            exact hdet_zero
        rw [sub_apply, smul_apply, one_apply_eq_self] at hsub0
        exact (sub_eq_zero.mp hsub0).symm
      · simp [Set.indicator_of_notMem hsW, g_fun]
    rw [mem_pointSpectrum_iff]
    intro hbot
    apply hG_ne
    have hker : G ∈ (T - lam • (1 : DirectIntegral volume (EuclideanSpace ℂ (Octant d)) →L[ℂ]
        _)).ker := by
      rw [LinearMap.mem_ker]
      change T G - lam • G = 0
      rw [hTG, sub_self]
    exact (Submodule.mem_bot ℂ).mp (hbot ▸ hker)

/-- **`[Forum]` Theorem 1 (`σ_p`) for normal discrete Hausdorff operators**
`discreteHausdorffOp 2 c A` simultaneously orthogonally diagonalized to `a`. -/
theorem mem_pointSpectrum_discreteHausdorffOp_iff {d : ℕ} (c : ℤ → ℂ)
    (A : ℤ → Matrix (Fin d) (Fin d) ℝ)
    (hc : HasFiniteHausdorffNorm 2 c A) (hA : ∀ k : ℤ, (A k).det ≠ 0)
    (Q : Matrix (Fin d) (Fin d) ℝ) (a : ℤ → Fin d → ℝ)
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hdiag : ∀ k : ℤ, Qᵀ * A k * Q = Matrix.diagonal (a k)) (lam : ℂ) :
    lam ∈ pointSpectrum ℂ (discreteHausdorffOp 2 c A hc hA) ↔
      0 < (volume : Measure (EuclideanSpace ℝ (Fin d)))
        {s : EuclideanSpace ℝ (Fin d) |
          (lam • (1 : Matrix (Octant d) (Octant d) ℂ) - matrixSymbolMatrix c a s).det = 0} := by
  have hconj := conj_discreteHausdorffOp_eq_decomposableOp_of_orthogonal_diag c A hc hA Q a hQ hdiag
  let W := (orthogonalPrecompEquiv Q hQ).trans (hyperoctantMellinFourier d)
  let hc' := hasFiniteHausdorffNorm_diagonal_of_orthogonal hQ hdiag hc
  rw [pointSpectrum_eq_of_unitary_conj W hconj]
  exact mem_pointSpectrum_decomposable_matrixSymbol_iff hc' lam

end ForumPointSpectrum

end Papers.arxiv_2307_03271
