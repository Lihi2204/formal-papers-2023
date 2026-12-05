module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia Ferrandi, Michiel E. Hochstenbach,
   "Limited memory gradient methods for unconstrained optimization", arXiv:2308.15145v1,
   https://arxiv.org/abs/2308.15145v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_15145.StandardRitz
public import Papers.arxiv_2308_15145.HarmonicRitz
public import Papers.arxiv_2308_15145.LyapunovSecant
public import PaperLib.Optimization.FirstOrder.NonmonotoneLineSearch.GlobalConvergence

/-!
# LMSD Algorithms, Submatrix Conditioning, and Adaptive Gradient Methods

Formalization of Sections 2.3, 3.4, and 4 of Ferrandi and Hochstenbach
(`lmsd2.tex:500-547, 768-1062`):
- **Section 2.3**: `cauchyStep_exact_line_search`,
  `quad_sweep_stepsize_perm_invariant`, `symmPart_nearest_symmetric`,
  `orderedThinSVD_transpose_mul_self_eigenvaluesInc`, `recentColsEmb`, `submatrix_gramian_cond_le`,
  `recentCols_gramian_cond_le`, and Algorithm 1 (`\label{algo:lmsd}`, `QuadLMSDState`,
  `QuadLMSDInvariant`, `quadLmsdRawStep`, `quadLmsdNextIter`, `quadLmsd_fRef_invariant`,
  `algo_lmsd_nonvacuity_witness`).
- **Section 3.4**: `raydanFallbackStep`, `safeguardStep`, and
  Algorithm 2 (`\label{algo:lmsd-unconstrained}`, `Algo2Trajectory`, `algo2_ref_le_windowMax`,
  `algo2_global_convergence`, `algo2_finite_termination`, `algo2_nonvacuity_witness`).
- **Section 4**: `abbMinStep`, `abbBonEta`, `abbBonStep`,
  `sweep_avg_ratio_mem_Icc`, and `algo_lmsd_fin_three_benchmark`.

## Formalization Notes

None in this module. All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2308_15145

open Matrix PaperLib
open scoped Gradient InnerProductSpace

private lemma spectrum_real_eq_range_eigenvaluesInc {m : ℕ} {B : Matrix (Fin m) (Fin m) ℝ}
    (hBH : B.IsHermitian) : spectrum ℝ B = Set.range hBH.eigenvaluesInc := by
  rw [hBH.spectrum_real_eq_range_eigenvalues]
  ext x; constructor
  · rintro ⟨i, rfl⟩
    exact ⟨((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))).symm i).rev,
      by rw [Matrix.IsHermitian.eigenvaluesInc_rev_eq_eigenvalues₀]; rfl⟩
  · rintro ⟨k, rfl⟩
    refine ⟨Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m))) k.rev, ?_⟩
    rw [Matrix.IsHermitian.eigenvaluesInc_def, Matrix.IsHermitian.eigenvalues,
      Equiv.symm_apply_apply]

/-! ### 1. Section 2.3: LMSD for Strictly Convex Quadratics (`lmsd2.tex:500-547`) -/

/-- **Exact Cauchy line search (`lmsd2.tex:504`)**: for positive definite `A`, `bb1Step A g`
minimizes `β ↦ quadObj A b (sdStep x β g)`, gives decrease `(1 / 2) * ((g ⬝ᵥ g)^2 / gᵀAg)`, and
is the unique strict minimizer when `g ≠ 0`. -/
theorem cauchyStep_exact_line_search {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (b x : Fin n → ℝ) :
    let g := quadGrad A b x
    quadObj A b (sdStep x (bb1Step A g) g) =
        quadObj A b x - (1 / 2 : ℝ) * ((g ⬝ᵥ g) ^ 2 / (g ⬝ᵥ (A *ᵥ g))) ∧
      (∀ β : ℝ, quadObj A b (sdStep x (bb1Step A g) g) ≤ quadObj A b (sdStep x β g)) ∧
      (g ≠ 0 →
        (∀ β : ℝ, β ≠ bb1Step A g →
          quadObj A b (sdStep x (bb1Step A g) g) < quadObj A b (sdStep x β g)) ∧
        quadObj A b (sdStep x (bb1Step A g) g) < quadObj A b x) := by
  intro g; by_cases hg : g = 0
  · refine ⟨?_, fun β ↦ ?_, fun hne ↦ absurd hg hne⟩ <;>
      · rw [show g = 0 from hg]; simp [sdStep_apply]
  · have hgAg : 0 < g ⬝ᵥ (A *ᵥ g) := by simpa using hA.dotProduct_mulVec_pos hg
    have hcomp : ∀ β : ℝ, quadObj A b (sdStep x β g) =
        quadObj A b x - (1 / 2 : ℝ) * ((g ⬝ᵥ g) ^ 2 / (g ⬝ᵥ (A *ᵥ g))) +
          (1 / 2 : ℝ) * (g ⬝ᵥ (A *ᵥ g)) * (β - bb1Step A g) ^ 2 := fun β ↦ by
      rw [quadObj_sdStep hA.isHermitian.isSymm b x β, bb1Step_apply]; field_simp [hgAg.ne']; ring
    have heq : quadObj A b (sdStep x (bb1Step A g) g) =
        quadObj A b x - (1 / 2 : ℝ) * ((g ⬝ᵥ g) ^ 2 / (g ⬝ᵥ (A *ᵥ g))) := by
      rw [hcomp (bb1Step A g), sub_self]; ring
    have hstrict : ∀ β : ℝ, β ≠ bb1Step A g →
        quadObj A b (sdStep x (bb1Step A g) g) < quadObj A b (sdStep x β g) := fun β hβ ↦ by
      rw [heq, hcomp β]
      linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hgAg)
        (sq_pos_of_ne_zero (sub_ne_zero.mpr hβ))]
    refine ⟨heq, fun β ↦ ?_, fun _ ↦ ⟨hstrict, ?_⟩⟩
    · rw [heq, hcomp β]
      linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hgAg.le)
        (sq_nonneg (β - bb1Step A g))]
    · simpa only [sdStep_apply, zero_smul, sub_zero] using hstrict 0 (bb1Step_pos hA hg).ne'.symm

/-- **Sweep stepsize ordering invariance (`lmsd2.tex:534`)**: permuting `β` within a sweep leaves
`g (Fin.last m)` unchanged in exact arithmetic. -/
theorem quad_sweep_stepsize_perm_invariant {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (g₁ g₂ : Fin (m + 1) → Fin n → ℝ) (β : Fin m → ℝ) (σ : Equiv.Perm (Fin m))
    (h₁ : IsQuadGradientChain A g₁ β) (h₂ : IsQuadGradientChain A g₂ (β ∘ σ))
    (hinit : g₂ 0 = g₁ 0) : g₂ (Fin.last m) = g₁ (Fin.last m) := by
  have h1 := grad_eq_noncommProd_mulVec h₁ (Fin.last m)
  have h2 := grad_eq_noncommProd_mulVec h₂ (Fin.last m)
  rw [← aeval_gradientTransitionPoly_eq_noncommProd] at h1 h2
  have hfilt : (Finset.univ.filter fun i : Fin m ↦ (i : ℕ) < (Fin.last m : ℕ)) = Finset.univ := by
    ext i; simp
  have hpoly : gradientTransitionPoly (β ∘ σ) (Fin.last m : ℕ) =
      gradientTransitionPoly β (Fin.last m : ℕ) := by
    rw [gradientTransitionPoly_def, gradientTransitionPoly_def, hfilt]
    exact Equiv.prod_comp σ fun i ↦ (1 : Polynomial ℝ) - Polynomial.C (β i) * Polynomial.X
  rw [h2, h1, hpoly, hinit]

section SymmPartNearest
open scoped Matrix.Norms.Frobenius

/-- **Nearest symmetric projected Hessian (`lmsd2.tex:539`)**: in Frobenius norm,
`Matrix.symmPart B` is the unique symmetric matrix closest to `B`. -/
theorem symmPart_nearest_symmetric {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) :
    ∀ P : Matrix (Fin m) (Fin m) ℝ, P.IsSymm →
      ‖B - Matrix.symmPart B‖ ≤ ‖B - P‖ ∧
      (‖B - P‖ = ‖B - Matrix.symmPart B‖ ↔ P = Matrix.symmPart B) := by
  intro P hP
  have hpyth := Matrix.frobenius_dist_sq_eq_symmPart_add hP B; rw [norm_sub_rev P B] at hpyth
  refine ⟨(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by linarith [sq_nonneg ‖P - Matrix.symmPart B‖]), ⟨fun heq ↦ ?_, fun heq ↦ by rw [heq]⟩⟩
  rw [heq] at hpyth; exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)))

end SymmPartNearest

/-- **Gramian eigenvalues from an ordered thin SVD (`lmsd2.tex:545`)**: for `m ≤ n`,
`λ_i(Gᵀ * G) = σ_{m - i + 1}(G)²`. -/
theorem orderedThinSVD_transpose_mul_self_eigenvaluesInc {n m : ℕ} (hmn : m ≤ n)
    {G : Matrix (Fin n) (Fin m) ℝ} {D : Matrix.CompactSVD n m (min n m)}
    (hD : D.IsOrderedThinSVD G) (hGtG : (Gᵀ * G).IsHermitian)
    (i : Fin (Fintype.card (Fin m))) :
    hGtG.eigenvaluesInc i =
      D.s ⟨(i.rev : ℕ), Nat.lt_min.mpr
        ⟨lt_of_lt_of_le (Nat.lt_of_lt_of_eq i.rev.isLt (Fintype.card_fin m)) hmn,
          Nat.lt_of_lt_of_eq i.rev.isLt (Fintype.card_fin m)⟩⟩ ^ 2 := by
  let D' : Matrix.CompactSVD n m m := D.castRank (min_eq_right hmn)
  have hD' : D'.IsCompactSVD G := hD.1.castRank (min_eq_right hmn)
  have hU : D'.Uᵀ * D'.U = 1 := Matrix.isOrthonormalCols_iff.mp hD'.1
  have hVVt : D'.V * D'.Vᵀ = 1 := mul_eq_one_comm.mp (Matrix.isOrthonormalCols_iff.mp hD'.2.1)
  let d : Fin m → ℝ := fun k ↦ D'.s k.rev ^ 2
  have hd_mono : Monotone d := fun a b hab ↦ pow_le_pow_left₀ (hD'.2.2.1 a.rev) (by
    dsimp only [D', Matrix.CompactSVD.castRank_s, Function.comp_apply]
    exact hD.2 (Fin.rev_le_rev.mpr hab)) 2
  let W : Matrix (Fin m) (Fin m) ℝ := D'.V.submatrix id Fin.rev
  let U : Matrix (Fin m) (Fin m) ℝ := Wᵀ
  have hU_unit : Uᴴ * U = 1 := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]; change (Wᵀ)ᵀ * Wᵀ = 1
    rw [Matrix.transpose_transpose]; ext a b
    simpa [W, Matrix.mul_apply] using
      (Equiv.sum_comp Fin.revPerm fun k ↦ D'.V a k * D'.V b k).trans (congrFun (congrFun hVVt a) b)
  have hGtG_fac : Gᵀ * G = Uᴴ * Matrix.diagonal d * U := by
    have hgram : Gᵀ * G = D'.V * Matrix.diagonal (fun k ↦ D'.s k ^ 2) * D'.Vᵀ := by
      rw [hD'.2.2.2, Matrix.CompactSVD.eval_def, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.diagonal_transpose]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc D'.Uᵀ, hU, Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal D'.s),
        Matrix.diagonal_mul_diagonal]; simp only [← sq]
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]; change Gᵀ * G = W * Matrix.diagonal d * Wᵀ
    rw [hgram]; ext a b
    simp only [W, d, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.submatrix_apply, id_eq,
      Matrix.transpose_apply]
    exact (Equiv.sum_comp Fin.revPerm fun k ↦ D'.V a k * D'.s k ^ 2 * D'.V b k).symm
  let hDiag : (Matrix.diagonal d).IsHermitian := Matrix.isHermitian_diagonal_of_self_adjoint d rfl
  have hconj := Matrix.IsHermitian.eigenvaluesInc_conjTranspose_mul_mul_of_unitary hDiag hU_unit i
  rw [Matrix.IsHermitian.eigenvaluesInc_congr hGtG_fac.symm _ hGtG] at hconj
  rw [hconj, Matrix.IsHermitian.eigenvaluesInc_diagonal hd_mono hDiag i]
  dsimp only [d, D', Matrix.CompactSVD.castRank_s, Function.comp_apply]
  congr 2; ext; simp [Fin.val_rev]

/-- Embedding selecting the `s ≤ m` most recent columns `[g_{m - s}, …, g_{m - 1}]`
(`lmsd2.tex:545-546`). -/
def recentColsEmb {s m : ℕ} (hs : s ≤ m) : Fin s ↪ Fin m where
  toFun j := ⟨m - s + j.1, by have := j.2; omega⟩
  inj' a b hab := Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega)

theorem recentColsEmb_def {s m : ℕ} (hs : s ≤ m) :
    recentColsEmb hs = ⟨fun j ↦ ⟨m - s + j.1, by have := j.2; omega⟩,
      fun a b hab ↦ Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega)⟩ := by rfl

@[simp] theorem recentColsEmb_apply {s m : ℕ} (hs : s ≤ m) (j : Fin s) :
    recentColsEmb hs j = ⟨m - s + j.1, by have := j.2; omega⟩ := by rfl

/-- Column selection `f : Fin s ↪ Fin m` preserves positive definiteness of `Gᵀ * G`. -/
theorem posDef_submatrix_transpose_mul_self {n m s : ℕ} {G : Matrix (Fin n) (Fin m) ℝ}
    (hGtG : (Gᵀ * G).PosDef) (f : Fin s ↪ Fin m) :
    ((G.submatrix id f)ᵀ * G.submatrix id f).PosDef := by
  have heq : (G.submatrix id f)ᵀ * G.submatrix id f = (Gᵀ * G).submatrix f f := by
    ext i j; simp [Matrix.mul_apply]
  rw [heq]; exact hGtG.submatrix f.injective

section GramianCond
open scoped Matrix.Norms.L2Operator

private lemma l2CondNumber_eq_div_eigenvaluesInc_of_posDef {s : ℕ} [NeZero s]
    {M : Matrix (Fin s) (Fin s) ℝ} (hM_pd : M.PosDef) :
    let hM : M.IsHermitian := hM_pd.isHermitian
    M.l2CondNumber =
      hM.eigenvaluesInc ⟨s - 1, Nat.lt_of_lt_of_eq (Nat.sub_lt (NeZero.pos s) Nat.one_pos)
        (Fintype.card_fin s).symm⟩ / hM.eigenvaluesInc ⟨0, Fintype.card_pos⟩ := by
  intro hM; let d : Fin s → ℝ := hM.eigenvalues
  have hcond_eq : M.l2CondNumber = (Matrix.diagonal d).l2CondNumber := by
    conv_lhs => rw [show M = ↑hM.eigenvectorUnitary * Matrix.diagonal d *
      star (↑hM.eigenvectorUnitary) by
        simpa [d, Unitary.conjStarAlgAut_apply] using hM.spectral_theorem]
    exact Matrix.l2CondNumber_unitary_mul_mul (Matrix.diagonal d) hM.eigenvectorUnitary.2
      (Unitary.star_mem hM.eigenvectorUnitary.2)
  have hspec_eq : Set.range d = Set.range hM.eigenvaluesInc := by
    rw [← hM.spectrum_real_eq_range_eigenvalues, spectrum_real_eq_range_eigenvaluesInc hM]
  let i0 : Fin (Fintype.card (Fin s)) := ⟨0, Fintype.card_pos⟩
  let il : Fin (Fintype.card (Fin s)) :=
    ⟨s - 1, Nat.lt_of_lt_of_eq (Nat.sub_lt (NeZero.pos s) Nat.one_pos) (Fintype.card_fin s).symm⟩
  obtain ⟨k₁, hk₁⟩ := (hspec_eq ▸ ⟨il, rfl⟩ : hM.eigenvaluesInc il ∈ Set.range d)
  obtain ⟨k₀, hk₀⟩ := (hspec_eq ▸ ⟨i0, rfl⟩ : hM.eigenvaluesInc i0 ∈ Set.range d)
  have hd_pos : ∀ k : Fin s, 0 < d k := hM_pd.eigenvalues_pos
  have hbounds : ∀ k : Fin s, hM.eigenvaluesInc i0 ≤ d k ∧ d k ≤ hM.eigenvaluesInc il := fun k ↦ by
    obtain ⟨j, hj⟩ := (hspec_eq ▸ ⟨k, rfl⟩ : d k ∈ Set.range hM.eigenvaluesInc); rw [← hj]
    exact ⟨hM.eigenvaluesInc_mono (Nat.zero_le _), hM.eigenvaluesInc_mono
      (Nat.le_sub_one_of_lt (Nat.lt_of_lt_of_eq j.isLt (Fintype.card_fin s)))⟩
  have hmin_pos : 0 < hM.eigenvaluesInc i0 := hk₀ ▸ hd_pos k₀
  have hmax_nn : 0 ≤ hM.eigenvaluesInc il :=
    hmin_pos.le.trans (hM.eigenvaluesInc_mono (Nat.zero_le _))
  have hpi {f : Fin s → ℝ} {k : Fin s} {v : ℝ} (hv : 0 ≤ v) (hfk : f k = v)
      (hnn : ∀ j, 0 ≤ f j) (hle : ∀ j, f j ≤ v) : ‖Matrix.diagonal f‖ = v := by
    rw [Matrix.l2_opNorm_diagonal]; refine le_antisymm ((pi_norm_le_iff_of_nonneg hv).mpr fun j ↦
      by rw [Real.norm_of_nonneg (hnn j)]; exact hle j) ?_
    simpa only [hfk, Real.norm_of_nonneg hv] using norm_le_pi_norm f k
  have hinv_d : (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun k ↦ (d k)⁻¹) := by
    refine inv_eq_right_inv ?_; rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one (n := Fin s) (α := ℝ) with k; exact mul_inv_cancel₀ (hd_pos k).ne'
  rw [hcond_eq, Matrix.l2CondNumber_def, hpi hmax_nn hk₁ (fun j ↦ (hd_pos j).le)
    (fun j ↦ (hbounds j).2), hinv_d, hpi (inv_nonneg.mpr hmin_pos.le) (by rw [hk₀])
    (fun j ↦ inv_nonneg.mpr (hd_pos j).le) (fun j ↦ inv_anti₀ hmin_pos (hbounds j).1),
    div_eq_mul_inv]

/-- **Gramian singular-value and condition-number monotonicity (`lmsd2.tex:545-546`)**: for any
`f : Fin s ↪ Fin m`, `(Gᵀ * G).PosDef` implies `(G_subᵀ * G_sub).PosDef`,
`σ_min(G)^2 ≤ σ_min(G_sub)^2`, `σ_max(G_sub)^2 ≤ σ_max(G)^2`, `κ(G_subᵀ * G_sub) ≤ κ(Gᵀ * G)`,
and `κ(G_sub) ≤ κ(G)`. -/
theorem submatrix_gramian_cond_le {n m s : ℕ} [NeZero s] [NeZero m]
    {G : Matrix (Fin n) (Fin m) ℝ} (hGtG_pd : (Gᵀ * G).PosDef) (f : Fin s ↪ Fin m) :
    let G_sub := G.submatrix id f
    let hGtG : (Gᵀ * G).IsHermitian := hGtG_pd.isHermitian
    let hSub : (G_subᵀ * G_sub).IsHermitian :=
      (posDef_submatrix_transpose_mul_self hGtG_pd f).isHermitian
    (G_subᵀ * G_sub).PosDef ∧
      hGtG.eigenvaluesInc ⟨0, Fintype.card_pos⟩ ≤ hSub.eigenvaluesInc ⟨0, Fintype.card_pos⟩ ∧
      hSub.eigenvaluesInc ⟨s - 1,
        Nat.lt_of_lt_of_eq (Nat.sub_lt (NeZero.pos s) Nat.one_pos) (Fintype.card_fin s).symm⟩ ≤
        hGtG.eigenvaluesInc ⟨m - 1,
          Nat.lt_of_lt_of_eq (Nat.sub_lt (NeZero.pos m) Nat.one_pos)
            (Fintype.card_fin m).symm⟩ ∧
      (G_subᵀ * G_sub).l2CondNumber ≤ (Gᵀ * G).l2CondNumber ∧
      Real.sqrt ((G_subᵀ * G_sub).l2CondNumber) ≤ Real.sqrt ((Gᵀ * G).l2CondNumber) := by
  intro G_sub hGtG hSub
  let ils : Fin (Fintype.card (Fin s)) :=
    ⟨s - 1, Nat.lt_of_lt_of_eq (Nat.sub_lt (NeZero.pos s) Nat.one_pos) (Fintype.card_fin s).symm⟩
  let ilm : Fin (Fintype.card (Fin m)) :=
    ⟨m - 1, Nat.lt_of_lt_of_eq (Nat.sub_lt (NeZero.pos m) Nat.one_pos) (Fintype.card_fin m).symm⟩
  have hSub_pd := posDef_submatrix_transpose_mul_self hGtG_pd f
  have hgram_eq : G_subᵀ * G_sub = (Gᵀ * G).submatrix f f := by
    ext i j; simp [G_sub, Matrix.mul_apply]
  have hinter : Matrix.Interlaces hSub hGtG := by
    have h0 := Matrix.Interlaces.submatrix hGtG f; rw [Matrix.interlaces_iff] at h0 ⊢
    refine ⟨h0.1, fun i ↦ ?_⟩
    simpa only [Matrix.IsHermitian.eigenvaluesInc_congr hgram_eq hSub (hGtG.submatrix f)] using
      h0.2 i
  have hcard : s ≤ m := by simpa using hinter.card_le
  have hmin_le : hGtG.eigenvaluesInc ⟨0, Fintype.card_pos⟩ ≤
      hSub.eigenvaluesInc ⟨0, Fintype.card_pos⟩ := by
    convert hinter.le_eigenvaluesInc ⟨0, Fintype.card_pos⟩; simp
  have hmax_le : hSub.eigenvaluesInc ils ≤ hGtG.eigenvaluesInc ilm := by
    refine (hinter.eigenvaluesInc_le ils).trans
      (le_of_eq (congrArg hGtG.eigenvaluesInc (Fin.ext ?_)))
    change s - 1 + (Fintype.card (Fin m) - Fintype.card (Fin s)) = m - 1
    simp only [Fintype.card_fin]; have := NeZero.pos s; have := NeZero.pos m; omega
  have hlam0_pos : 0 < hGtG.eigenvaluesInc ⟨0, Fintype.card_pos⟩ := by
    have hmem : hGtG.eigenvaluesInc ⟨0, Fintype.card_pos⟩ ∈ Set.range hGtG.eigenvalues := by
      rw [← hGtG.spectrum_real_eq_range_eigenvalues, spectrum_real_eq_range_eigenvaluesInc hGtG]
      exact ⟨⟨0, Fintype.card_pos⟩, rfl⟩
    obtain ⟨k, hk⟩ := hmem; exact hk ▸ hGtG_pd.eigenvalues_pos k
  have hsub_max_nn : 0 ≤ hSub.eigenvaluesInc ils :=
    (hlam0_pos.le.trans hmin_le).trans (hSub.eigenvaluesInc_mono (Nat.zero_le _))
  have hcond_le : (G_subᵀ * G_sub).l2CondNumber ≤ (Gᵀ * G).l2CondNumber := by
    rw [l2CondNumber_eq_div_eigenvaluesInc_of_posDef hSub_pd,
      l2CondNumber_eq_div_eigenvaluesInc_of_posDef hGtG_pd]
    exact div_le_div₀ (hsub_max_nn.trans hmax_le) hmax_le hlam0_pos hmin_le
  exact ⟨hSub_pd, hmin_le, hmax_le, hcond_le, Real.sqrt_le_sqrt hcond_le⟩

/-- Specialization of `submatrix_gramian_cond_le` to `recentColsEmb hs` (`lmsd2.tex:545-546`). -/
theorem recentCols_gramian_cond_le {n m s : ℕ} [NeZero s] [NeZero m] (hs : s ≤ m)
    {G : Matrix (Fin n) (Fin m) ℝ} (hGtG_pd : (Gᵀ * G).PosDef) :
    let G_sub := G.submatrix id (recentColsEmb hs)
    (G_subᵀ * G_sub).PosDef ∧
      (G_subᵀ * G_sub).l2CondNumber ≤ (Gᵀ * G).l2CondNumber ∧
      Real.sqrt ((G_subᵀ * G_sub).l2CondNumber) ≤ Real.sqrt ((Gᵀ * G).l2CondNumber) :=
  let h := submatrix_gramian_cond_le hGtG_pd (recentColsEmb hs); ⟨h.1, h.2.2.2.1, h.2.2.2.2⟩

end GramianCond

/-- Algorithm 1 (`\label{algo:lmsd}`, `lmsd2.tex:506-530`) iteration state. -/
structure QuadLMSDState (n : ℕ) where
  /-- Current iterate vector `x_k`. -/
  x : Fin n → ℝ
  /-- Active stack of stepsizes. -/
  stack : List ℝ
  /-- Current index into `stack`. -/
  idx : ℕ
  /-- Sweep reference objective value `f_ref`. -/
  fRef : ℝ

/-- Loop invariant for Algorithm 1. -/
def QuadLMSDInvariant {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (st : QuadLMSDState n) : Prop :=
  quadObj A b st.x ≤ st.fRef ∧ st.idx < st.stack.length ∧ ∀ β ∈ st.stack, 0 < β

theorem quadLMSDInvariant_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (st : QuadLMSDState n) :
    QuadLMSDInvariant A b st ↔
      quadObj A b st.x ≤ st.fRef ∧ st.idx < st.stack.length ∧ ∀ β ∈ st.stack, 0 < β := by rfl

@[simp] theorem quadLMSDInvariant_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (st : QuadLMSDState n) :
    QuadLMSDInvariant A b st ↔
      quadObj A b st.x ≤ st.fRef ∧ st.idx < st.stack.length ∧ ∀ β ∈ st.stack, 0 < β := by rfl

/-- Single loop pass of Algorithm 1 (`\label{algo:lmsd}`, Lines 4–16, `lmsd2.tex:514-526`). -/
noncomputable def quadLmsdRawStep {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (reload : (Fin n → ℝ) → List ℝ) (st : QuadLMSDState n) : QuadLMSDState n :=
  let g := quadGrad A b st.x
  let x_trial := sdStep st.x (st.stack.getD st.idx (bb1Step A g)) g
  if st.fRef ≤ quadObj A b x_trial then ⟨st.x, [bb1Step A g], 0, st.fRef⟩
  else
    let stack_after :=
      if ‖(WithLp.toLp 2 g : EuclideanSpace ℝ (Fin n))‖ ≤
          ‖(WithLp.toLp 2 (quadGrad A b x_trial) : EuclideanSpace ℝ (Fin n))‖ then []
      else st.stack
    if stack_after.isEmpty ∨ stack_after.length ≤ st.idx + 1 then
      ⟨x_trial, reload x_trial, 0, quadObj A b x_trial⟩
    else ⟨x_trial, stack_after, st.idx + 1, st.fRef⟩

theorem quadLmsdRawStep_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (reload : (Fin n → ℝ) → List ℝ) (st : QuadLMSDState n) :
    quadLmsdRawStep A b reload st =
      let g := quadGrad A b st.x
      let x_trial := sdStep st.x (st.stack.getD st.idx (bb1Step A g)) g
      if st.fRef ≤ quadObj A b x_trial then ⟨st.x, [bb1Step A g], 0, st.fRef⟩
      else
        let stack_after :=
          if ‖(WithLp.toLp 2 g : EuclideanSpace ℝ (Fin n))‖ ≤
              ‖(WithLp.toLp 2 (quadGrad A b x_trial) : EuclideanSpace ℝ (Fin n))‖ then []
          else st.stack
        if stack_after.isEmpty ∨ stack_after.length ≤ st.idx + 1 then
          ⟨x_trial, reload x_trial, 0, quadObj A b x_trial⟩
        else ⟨x_trial, stack_after, st.idx + 1, st.fRef⟩ := by rfl

/-- Effective accepted-iterate transition of Algorithm 1 (`\label{algo:lmsd}`, Lines 4–16):
performs `quadLmsdRawStep`, and on a Line 7 reset executes the queued Cauchy step immediately. -/
noncomputable def quadLmsdNextIter {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (reload : (Fin n → ℝ) → List ℝ) (st : QuadLMSDState n) : QuadLMSDState n :=
  let g := quadGrad A b st.x
  if st.fRef ≤ quadObj A b (sdStep st.x (st.stack.getD st.idx (bb1Step A g)) g) then
    quadLmsdRawStep A b reload (quadLmsdRawStep A b reload st)
  else quadLmsdRawStep A b reload st

theorem quadLmsdNextIter_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (reload : (Fin n → ℝ) → List ℝ) (st : QuadLMSDState n) :
    quadLmsdNextIter A b reload st =
      let g := quadGrad A b st.x
      if st.fRef ≤ quadObj A b (sdStep st.x (st.stack.getD st.idx (bb1Step A g)) g) then
        quadLmsdRawStep A b reload (quadLmsdRawStep A b reload st)
      else quadLmsdRawStep A b reload st := by rfl

/-- **Algorithm 1 `f_ref` invariant (`lmsd2.tex:504, 517-526`)**: for `A.PosDef`, valid `st`,
`quadGrad A b st.x ≠ 0`, and positive nonempty `reload`, `st' = quadLmsdNextIter A b reload st`
satisfies `quadObj A b st'.x < st.fRef`, `quadObj A b st'.x ≤ st'.fRef`, and
`QuadLMSDInvariant A b st'`. -/
theorem quadLmsd_fRef_invariant {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (b : Fin n → ℝ) (reload : (Fin n → ℝ) → List ℝ)
    (hreload : ∀ y : Fin n → ℝ, (reload y).length ≠ 0 ∧ ∀ β ∈ reload y, 0 < β)
    {st : QuadLMSDState n} (hinv : QuadLMSDInvariant A b st) (hg : quadGrad A b st.x ≠ 0) :
    let st' := quadLmsdNextIter A b reload st
    quadObj A b st'.x < st.fRef ∧ quadObj A b st'.x ≤ st'.fRef ∧ QuadLMSDInvariant A b st' := by
  have hraw_pres : ∀ s0 : QuadLMSDState n, QuadLMSDInvariant A b s0 → quadGrad A b s0.x ≠ 0 →
      QuadLMSDInvariant A b (quadLmsdRawStep A b reload s0) := by
    intro s0 ⟨hx0, _, hpos0⟩ hg0; rw [quadLmsdRawStep_def]; dsimp only
    set g0 := quadGrad A b s0.x; set xt := sdStep s0.x (s0.stack.getD s0.idx (bb1Step A g0)) g0
    by_cases hres : s0.fRef ≤ quadObj A b xt
    · simp only [hres, ↓reduceIte]
      exact ⟨hx0, by simp, fun β hβ ↦ (List.mem_singleton.mp hβ) ▸ bb1Step_pos hA hg0⟩
    · simp only [hres, ↓reduceIte]
      by_cases hnorm : ‖(WithLp.toLp 2 g0 : EuclideanSpace ℝ (Fin n))‖ ≤
          ‖(WithLp.toLp 2 (quadGrad A b xt) : EuclideanSpace ℝ (Fin n))‖
      · simp only [hnorm, ↓reduceIte, List.isEmpty_nil]
        exact ⟨le_rfl, Nat.pos_of_ne_zero (hreload _).1, (hreload _).2⟩
      · simp only [hnorm, ↓reduceIte]; split_ifs with hrel
        · exact ⟨le_rfl, Nat.pos_of_ne_zero (hreload _).1, (hreload _).2⟩
        · exact ⟨(lt_of_not_ge hres).le, lt_of_not_ge fun hl ↦ hrel (Or.inr hl), hpos0⟩
  dsimp only; rw [quadLmsdNextIter_def]; dsimp only
  set g := quadGrad A b st.x; set xt := sdStep st.x (st.stack.getD st.idx (bb1Step A g)) g
  by_cases hres : st.fRef ≤ quadObj A b xt
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hres h]
    have hs1_eq : quadLmsdRawStep A b reload st = ⟨st.x, [bb1Step A g], 0, st.fRef⟩ := by
      rw [quadLmsdRawStep_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hres h
    have hs2_inv := hraw_pres _ (hraw_pres st hinv hg) (by rw [hs1_eq]; exact hg)
    have hcauchy_lt : quadObj A b (sdStep st.x (bb1Step A g) g) < st.fRef :=
      lt_of_lt_of_le ((cauchyStep_exact_line_search hA b st.x).2.2 hg).2 hinv.1
    have hs2_x : (quadLmsdRawStep A b reload (quadLmsdRawStep A b reload st)).x =
        sdStep st.x (bb1Step A g) g := by
      rw [hs1_eq, quadLmsdRawStep_def]; dsimp only; simp only [List.getD_cons_zero]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd hcauchy_lt (not_lt_of_ge h)]; split_ifs <;> rfl
    exact ⟨hs2_x ▸ hcauchy_lt, hs2_inv.1, hs2_inv⟩
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hres]; have hinv' := hraw_pres st hinv hg
    have hx' : (quadLmsdRawStep A b reload st).x = xt := by
      rw [quadLmsdRawStep_def]; dsimp only; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hres]
      split_ifs <;> rfl
    exact ⟨hx' ▸ lt_of_not_ge hres, hinv'.1, hinv'⟩

/-- **Concrete `n = 2, m = 2` non-vacuity step witness for Algorithm 1 (`lmsd2.tex:506-530`)**. -/
theorem algo_lmsd_nonvacuity_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let b : Fin 2 → ℝ := 0
    let st₀ : QuadLMSDState 2 := ⟨![1, 1], [10], 0, 3 / 2⟩
    let reload : (Fin 2 → ℝ) → List ℝ := fun _ ↦ [1 / 2, 1]
    A.PosDef ∧ QuadLMSDInvariant A b st₀ ∧
      (quadLmsdRawStep A b reload st₀).x = st₀.x ∧
      (quadLmsdRawStep A b reload st₀).stack = [5 / 9] ∧
      (quadLmsdNextIter A b reload st₀).x = ![4 / 9, -1 / 9] ∧
      quadObj A b (quadLmsdNextIter A b reload st₀).x = 1 / 9 ∧
      quadObj A b (quadLmsdNextIter A b reload st₀).x < st₀.fRef ∧
      QuadLMSDInvariant A b (quadLmsdNextIter A b reload st₀) ∧
      (quadLmsdNextIter A b reload st₀).stack.length = 2 := by
  intro A b st₀ reload
  have hA : A.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hobj0 : quadObj A b st₀.x = 3 / 2 := by
    simp only [quadObj_apply, A, b, st₀, dotProduct, mulVec_diagonal, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hinv0 : QuadLMSDInvariant A b st₀ :=
    ⟨hobj0.le, by simp [st₀], fun β hβ ↦ by simp only [st₀, List.mem_singleton] at hβ; linarith⟩
  have hg0 : quadGrad A b st₀.x = ![1, 2] := by
    ext i; rw [quadGrad_apply, Pi.sub_apply, Matrix.mulVec_diagonal]
    fin_cases i <;> norm_num [b, st₀]
  have hg0_ne : quadGrad A b st₀.x ≠ 0 := fun h ↦ by
    have := congrFun h 0; rw [hg0] at this; norm_num at this
  have hbb1 : bb1Step A (quadGrad A b st₀.x) = 5 / 9 := by
    rw [bb1Step_apply, hg0]; simp only [A, dotProduct, mulVec_diagonal, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hres : st₀.fRef ≤ quadObj A b (sdStep st₀.x (st₀.stack.getD st₀.idx
      (bb1Step A (quadGrad A b st₀.x))) (quadGrad A b st₀.x)) := by
    rw [show st₀.stack.getD st₀.idx (bb1Step A (quadGrad A b st₀.x)) = 10 from rfl, hg0]
    simp only [quadObj_apply, sdStep_apply, A, b, st₀, dotProduct, mulVec_diagonal,
      Fin.sum_univ_two, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one]; norm_num
  have hraw : quadLmsdRawStep A b reload st₀ = ⟨st₀.x, [5 / 9], 0, st₀.fRef⟩ := by
    rw [quadLmsdRawStep_def]; dsimp only; rw [ite_eq_left_iff.mpr fun h ↦ absurd hres h, hbb1]
  have hreload : ∀ y : Fin 2 → ℝ, (reload y).length ≠ 0 ∧ ∀ β ∈ reload y, 0 < β := fun _ ↦
    ⟨by simp [reload], fun β hβ ↦ by
      simp only [reload, List.mem_cons, List.not_mem_nil, or_false] at hβ
      rcases hβ with rfl | rfl <;> norm_num⟩
  have hinv_next := quadLmsd_fRef_invariant hA b reload hreload hinv0 hg0_ne
  have hnext_eq : quadLmsdNextIter A b reload st₀ =
      quadLmsdRawStep A b reload ⟨st₀.x, [5 / 9], 0, st₀.fRef⟩ := by
    rw [quadLmsdNextIter_def]; dsimp only; rw [ite_eq_left_iff.mpr fun h ↦ absurd hres h, ← hraw]
  have hcauchy_x : sdStep st₀.x (5 / 9 : ℝ) ![1, 2] = ![4 / 9, -1 / 9] := by
    ext i; fin_cases i <;> simp [sdStep_apply, st₀] <;> norm_num
  have hcauchy_obj : quadObj A b ![4 / 9, -1 / 9] = 1 / 9 := by
    simp only [quadObj_apply, A, b, dotProduct, mulVec_diagonal, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hnext_raw : quadLmsdNextIter A b reload st₀ =
      ⟨![4 / 9, -1 / 9], [1 / 2, 1], 0, 1 / 9⟩ := by
    rw [hnext_eq, quadLmsdRawStep_def]; dsimp only; simp only [List.getD_cons_zero]
    rw [hbb1, hg0, hcauchy_x, hcauchy_obj, ite_eq_right_iff.mpr (by norm_num [st₀])]
    split_ifs <;> first | rfl | (exfalso; simp_all)
  refine ⟨hA, hinv0, by rw [hraw], by rw [hraw], by rw [hnext_raw],
    by rw [hnext_raw, hcauchy_obj], hinv_next.1, hinv_next.2.2, by rw [hnext_raw]; rfl⟩

/-! ### 2. Section 3.4: LMSD for General Nonlinear Functions (`lmsd2.tex:768-810`) -/

/-- Raydan safeguard fallback stepsize `max(min(‖g_k‖₂⁻¹, 10^5), 1)` (`lmsd2.tex:772`). -/
noncomputable def raydanFallbackStep (gnorm : ℝ) : ℝ := max (min gnorm⁻¹ (10 ^ 5 : ℝ)) 1
theorem raydanFallbackStep_def (gnorm : ℝ) :
    raydanFallbackStep gnorm = max (min gnorm⁻¹ (10 ^ 5 : ℝ)) 1 := by rfl
@[simp] theorem raydanFallbackStep_apply (gnorm : ℝ) :
    raydanFallbackStep gnorm = max (min gnorm⁻¹ (10 ^ 5 : ℝ)) 1 := by rfl

theorem one_le_raydanFallbackStep (gnorm : ℝ) : 1 ≤ raydanFallbackStep gnorm := le_max_right _ _
theorem raydanFallbackStep_pos (gnorm : ℝ) : 0 < raydanFallbackStep gnorm :=
  lt_of_lt_of_le zero_lt_one (one_le_raydanFallbackStep gnorm)
theorem raydanFallbackStep_mem_Icc (gnorm : ℝ) :
    raydanFallbackStep gnorm ∈ Set.Icc (1 : ℝ) (10 ^ 5 : ℝ) :=
  ⟨one_le_raydanFallbackStep gnorm, max_le (min_le_right _ _) (by norm_num)⟩

theorem raydanFallbackStep_of_le_zero {gnorm : ℝ} (h : gnorm ≤ 0) :
    raydanFallbackStep gnorm = 1 :=
  (raydanFallbackStep_apply gnorm).trans
    (max_eq_right ((min_le_left _ _).trans ((inv_nonpos.mpr h).trans zero_le_one)))

theorem raydanFallbackStep_of_pos_lt {gnorm : ℝ} (h0 : 0 < gnorm) (hlt : gnorm < (10 ^ 5 : ℝ)⁻¹) :
    raydanFallbackStep gnorm = (10 ^ 5 : ℝ) := by
  have hinv : (10 ^ 5 : ℝ) < gnorm⁻¹ := by simpa using (inv_lt_inv₀ (by positivity) h0).mpr hlt
  rw [raydanFallbackStep_apply, min_eq_right hinv.le, max_eq_left (by norm_num)]

theorem raydanFallbackStep_of_mem_Icc {gnorm : ℝ} (h : gnorm ∈ Set.Icc ((10 ^ 5 : ℝ)⁻¹) 1) :
    raydanFallbackStep gnorm = gnorm⁻¹ := by
  have hhi : gnorm⁻¹ ≤ 10 ^ 5 := by
    simpa only [inv_inv] using inv_anti₀ (by positivity : (0 : ℝ) < (10 ^ 5 : ℝ)⁻¹) h.1
  rw [raydanFallbackStep_apply, min_eq_left hhi,
    max_eq_left ((one_le_inv₀ (lt_of_lt_of_le (by positivity) h.1)).mpr h.2)]

theorem raydanFallbackStep_of_one_le {gnorm : ℝ} (h : 1 ≤ gnorm) :
    raydanFallbackStep gnorm = 1 :=
  (raydanFallbackStep_apply gnorm).trans
    (max_eq_right ((min_le_left _ _).trans (inv_le_one_of_one_le₀ h)))

/-- Safeguarded stepsize projection `max βMin (min β βMax)` (`lmsd2.tex:788`, Line 4). -/
def safeguardStep (βMin βMax β : ℝ) : ℝ := max βMin (min β βMax)
theorem safeguardStep_def (βMin βMax β : ℝ) :
    safeguardStep βMin βMax β = max βMin (min β βMax) := by rfl
@[simp] theorem safeguardStep_apply (βMin βMax β : ℝ) :
    safeguardStep βMin βMax β = max βMin (min β βMax) := by rfl

theorem safeguardStep_mem_Icc {βMin βMax : ℝ} (h : βMin ≤ βMax) (β : ℝ) :
    safeguardStep βMin βMax β ∈ Set.Icc βMin βMax :=
  ⟨le_max_left _ _, max_le h (min_le_right _ _)⟩

/-- Valid execution trajectory of Algorithm 2 (`\label{algo:lmsd-unconstrained}`,
`lmsd2.tex:779-807`) on `EuclideanSpace ℝ (Fin n)`. -/
structure Algo2Trajectory {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (m : ℕ)
    (βMin βMax c σ : ℝ) where
  /-- Sequence of iterates `x_k`. -/
  x : ℕ → EuclideanSpace ℝ (Fin n)
  /-- Raw stepsize `β_k` selected before safeguarding. -/
  βRaw : ℕ → ℝ
  /-- Safeguarded initial stepsize `ν_{k,0}`. -/
  ν₀ : ℕ → ℝ
  /-- Backtracking exponent `r_k`. -/
  r : ℕ → ℕ
  /-- Accepted stepsize `ν_k = σ^{r_k} ν_{k,0}`. -/
  ν : ℕ → ℝ
  /-- Delayed reference index `ρ(k) ≤ k`. -/
  ρ : ℕ → ℕ
  /-- Active stack of candidate stepsizes at step `k`. -/
  stack : ℕ → List ℝ
  /-- Current stack index `j` at step `k`. -/
  idx : ℕ → ℕ
  hm : 1 ≤ m
  hf : ContDiff ℝ 1 f
  hc0 : 0 < c
  hc1 : c < 1
  hσ0 : 0 < σ
  hσ1 : σ < 1
  hβ0 : 0 < βMin
  hβ : βMin ≤ βMax
  hbdd : Bornology.IsBounded (Optimization.sublevelSet f (x 0))
  hinit_ρ : ρ 0 = 0
  hinit_idx : idx 0 = 0
  hinit_stack : (stack 0).length = 1
  hstack_nonempty : ∀ k, 1 ≤ (stack k).length
  hstack_le : ∀ k, 1 ≤ k → (stack k).length ≤ m
  hβRaw_mem : ∀ k, βRaw k = (stack k).getD (idx k) (raydanFallbackStep ‖∇ f (x k)‖)
  hν₀_def : ∀ k, ν₀ k = safeguardStep βMin βMax (βRaw k)
  hν_def : ∀ k, ν k = σ ^ (r k) * ν₀ k
  hstep : ∀ k, x (k + 1) = x k - ν k • ∇ f (x k)
  harm : ∀ k, f (x (k + 1)) ≤ f (x (ρ k)) - c * ν k * ‖∇ f (x k)‖ ^ 2
  hback : ∀ k, 0 < r k →
    f (x (ρ k)) - c * (σ ^ (r k - 1) * ν₀ k) * ‖∇ f (x k)‖ ^ 2 <
      f (x k - (σ ^ (r k - 1) * ν₀ k) • ∇ f (x k))
  htrans : ∀ k,
    let cleared := 0 < r k ∨ ‖∇ f (x k)‖ ≤ ‖∇ f (x (k + 1))‖
    if cleared ∨ (stack k).length ≤ idx k + 1 then
      idx (k + 1) = 0 ∧ ρ (k + 1) = k + 1
    else stack (k + 1) = stack k ∧ idx (k + 1) = idx k + 1 ∧ ρ (k + 1) = ρ k

private lemma algo2_rho_le_and_sub_eq_idx {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {m : ℕ}
    {βMin βMax c σ : ℝ} (T : Algo2Trajectory f m βMin βMax c σ) (k : ℕ) :
    T.ρ k ≤ k ∧ k - T.ρ k = T.idx k ∧ T.idx k < (T.stack k).length := by
  induction k with
  | zero => rw [T.hinit_ρ, T.hinit_idx, T.hinit_stack]; exact ⟨le_rfl, rfl, Nat.zero_lt_one⟩
  | succ k ih =>
    have ht := T.htrans k; dsimp only at ht; split_ifs at ht with hrel
    · rw [ht.1, ht.2, Nat.sub_self]; exact ⟨le_rfl, rfl, T.hstack_nonempty (k + 1)⟩
    · rw [ht.2.2, ht.2.1, ht.1]
      exact ⟨ih.1.trans (Nat.le_succ k), by omega, lt_of_not_ge fun h ↦ hrel (Or.inr h)⟩

theorem Algo2Trajectory.rho_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {m : ℕ}
    {βMin βMax c σ : ℝ} (T : Algo2Trajectory f m βMin βMax c σ) (k : ℕ) : T.ρ k ≤ k :=
  (algo2_rho_le_and_sub_eq_idx T k).1

theorem Algo2Trajectory.k_sub_rho_le_m {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {m : ℕ}
    {βMin βMax c σ : ℝ} (T : Algo2Trajectory f m βMin βMax c σ) (k : ℕ) : k - m ≤ T.ρ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have := algo2_rho_le_and_sub_eq_idx T k; have := T.hstack_le k hk; omega

theorem Algo2Trajectory.obj_le_ref {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {m : ℕ}
    {βMin βMax c σ : ℝ} (T : Algo2Trajectory f m βMin βMax c σ) (k : ℕ) :
    f (T.x k) ≤ f (T.x (T.ρ k)) := by
  induction k with
  | zero => rw [T.hinit_ρ]
  | succ k _ =>
    have ht := T.htrans k; dsimp only at ht; split_ifs at ht with hrel
    · rw [ht.2]
    · rw [ht.2.2]
      have hν_nn : 0 ≤ T.ν k := T.hν_def k ▸ mul_nonneg (pow_nonneg T.hσ0.le _)
        (T.hβ0.le.trans ((T.hν₀_def k ▸ safeguardStep_mem_Icc T.hβ (T.βRaw k)).1))
      linarith [T.harm k, mul_nonneg (mul_nonneg T.hc0.le hν_nn) (sq_nonneg ‖∇ f (T.x k)‖)]

/-- **Nonmonotone reference window dominance (`lmsd2.tex:809`)**. -/
theorem algo2_ref_le_windowMax {E : Type*} (f : E → ℝ) (x : ℕ → E) (ρ : ℕ → ℕ) (m k : ℕ)
    (hρ_lo : k - m ≤ ρ k) (hρ_hi : ρ k ≤ k) (href : f (x k) ≤ f (x (ρ k))) :
    f (x k) ≤ f (x (ρ k)) ∧ f (x (ρ k)) ≤ Optimization.windowMax f x m k :=
  ⟨href, Optimization.le_windowMax_of_mem hρ_lo hρ_hi⟩

theorem Algo2Trajectory.ref_le_windowMax {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {m : ℕ}
    {βMin βMax c σ : ℝ} (T : Algo2Trajectory f m βMin βMax c σ) (k : ℕ) :
    f (T.x k) ≤ f (T.x (T.ρ k)) ∧ f (T.x (T.ρ k)) ≤ Optimization.windowMax f T.x m k :=
  algo2_ref_le_windowMax f T.x T.ρ m k (T.k_sub_rho_le_m k) (T.rho_le k) (T.obj_le_ref k)

/-- **Global convergence of Algorithm 2 (`lmsd2.tex:809`)**: `‖∇ f (x_k)‖ → 0` as `k → ∞`. -/
theorem algo2_global_convergence {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {m : ℕ}
    {βMin βMax c σ : ℝ} (T : Algo2Trajectory f m βMin βMax c σ) :
    Filter.Tendsto (fun k ↦ ‖∇ f (T.x k)‖) Filter.atTop (nhds 0) :=
  Optimization.tendsto_norm_gradient_zero_of_delayedRefArmijo T.hf T.hc0 T.hc1 T.hσ0 T.hσ1 T.hβ0
    T.hβ T.hbdd T.hstep T.k_sub_rho_le_m T.rho_le T.obj_le_ref
    (fun k ↦ T.hν₀_def k ▸ safeguardStep_mem_Icc T.hβ (T.βRaw k)) T.hν_def T.harm T.hback

/-- **Finite termination of Algorithm 2 (`lmsd2.tex:796`)**: for `0 < tol`, some iterate
satisfies `‖∇ f (x_k)‖ ≤ tol * ‖∇ f (x_0)‖`. -/
theorem algo2_finite_termination {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {m : ℕ}
    {βMin βMax c σ tol : ℝ} (T : Algo2Trajectory f m βMin βMax c σ) (htol : 0 < tol) :
    ∃ k : ℕ, ‖∇ f (T.x k)‖ ≤ tol * ‖∇ f (T.x 0)‖ :=
  Optimization.exists_norm_gradient_le_mul_of_nonmonotoneArmijo T.hf T.hc0 T.hc1 T.hσ0 T.hσ1 T.hβ0
    T.hβ htol T.hbdd T.hstep T.obj_le_ref (fun k ↦ (T.ref_le_windowMax k).2)
    (fun k ↦ T.hν₀_def k ▸ safeguardStep_mem_Icc T.hβ (T.βRaw k)) T.hν_def T.harm T.hback

/-- **Non-vacuity witness for Algorithm 2 on `EuclideanSpace ℝ (Fin 2)`**. -/
theorem algo2_nonvacuity_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let f : E → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    ∃ T : Algo2Trajectory f 1 1 6 (1 / 4) (1 / 4),
      T.x = (fun k ↦ ((-1 / 2 : ℝ) ^ k) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ∧
      Filter.Tendsto (fun k ↦ ‖∇ f (T.x k)‖) Filter.atTop (nhds 0) := by
  intro E f; let e₀ : E := EuclideanSpace.single 0 1
  let x : ℕ → E := fun k ↦ ((-1 / 2 : ℝ) ^ k) • e₀
  have hgrad : ∀ z : E, ∇ f z = z := fun z ↦ by
    refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
    convert ((hasStrictFDerivAt_norm_sq z).hasFDerivAt).const_mul (1 / 2 : ℝ) using 1
    ext v; simp [two_smul, smul_eq_mul]; ring
  have he₀_norm : ‖e₀‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e₀]
  have hx_norm_sq : ∀ k, ‖x k‖ ^ 2 = (1 / 4 : ℝ) ^ k := fun k ↦ by
    rw [norm_smul, Real.norm_eq_abs, he₀_norm, mul_one, sq_abs, ← pow_mul, mul_comm k, pow_mul]
    norm_num
  have hf_val : ∀ k, f (x k) = (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k := fun k ↦ by simp [f, hx_norm_sq]
  have hf_cd : ContDiff ℝ 1 f := contDiff_const.mul (contDiff_norm_sq ℝ)
  have hbdd : Bornology.IsBounded (_root_.Optimization.sublevelSet f (x 0)) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun z hz ↦ ?_⟩
    rw [_root_.Optimization.mem_sublevelSet_iff, hf_val 0, pow_zero, mul_one] at hz
    have hsq : ‖z‖ ^ 2 ≤ 1 := by dsimp only [f] at hz; linarith
    rw [Metric.mem_closedBall, dist_zero_right]
    nlinarith [norm_nonneg z]
  have hstep : ∀ k, x (k + 1) = x k - (3 / 2 : ℝ) • ∇ f (x k) := fun k ↦ by
    dsimp only [x]; rw [hgrad, smul_smul, ← sub_smul]; congr 1; ring
  let T : Algo2Trajectory f 1 1 6 (1 / 4) (1 / 4) := {
    x := x, βRaw := fun _ ↦ 6, ν₀ := fun _ ↦ 6, r := fun _ ↦ 1, ν := fun _ ↦ 3 / 2,
    ρ := fun k ↦ k, stack := fun _ ↦ [6], idx := fun _ ↦ 0, hm := le_rfl, hf := hf_cd,
    hc0 := by norm_num, hc1 := by norm_num, hσ0 := by norm_num, hσ1 := by norm_num,
    hβ0 := by norm_num, hβ := by norm_num, hbdd := hbdd, hinit_ρ := rfl, hinit_idx := rfl,
    hinit_stack := rfl, hstack_nonempty := fun _ ↦ le_rfl, hstack_le := fun _ _ ↦ le_rfl,
    hβRaw_mem := fun _ ↦ rfl, hν₀_def := fun _ ↦ by norm_num [safeguardStep],
    hν_def := fun _ ↦ by norm_num, hstep := hstep,
    harm := fun k ↦ by rw [hf_val (k + 1), hf_val k, hgrad, hx_norm_sq k, pow_succ']; linarith,
    hback := fun k _ ↦ by
      rw [hf_val k, hgrad, hx_norm_sq k, Nat.sub_self, pow_zero, one_mul]
      have hvec : x k - (6 : ℝ) • x k = (-5 : ℝ) • x k := by module
      have htrial : f (x k - (6 : ℝ) • x k) = (25 / 2 : ℝ) * (1 / 4 : ℝ) ^ k := by
        dsimp only [f]; rw [hvec, norm_smul, Real.norm_eq_abs, abs_neg,
          abs_of_nonneg (by norm_num), mul_pow, hx_norm_sq k]; ring
      rw [htrial]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 4) k],
    htrans := fun k ↦ by simp }
  exact ⟨T, rfl, algo2_global_convergence T⟩

/-! ### 3. Section 4: `ABB_min`, `ABB_bon`, Sweep Ratios, and `n = 3` Benchmark
(`lmsd2.tex:811-1062`) -/

/-- The `ABB_min` adaptive Barzilai–Borwein stepsize (`lmsd2.tex:828-835`). -/
noncomputable def abbMinStep (m : ℕ) (η : ℝ) (βBB1 βBB2 : ℕ → ℝ) (k : ℕ) : ℝ :=
  if hk : 0 < k then
    if βBB2 k < η * βBB1 k then
      (Finset.Icc (max 1 (k - m)) k).inf'
        (Finset.nonempty_Icc.mpr (max_le hk (Nat.sub_le k m))) βBB2
    else βBB1 k
  else βBB1 0

theorem abbMinStep_def (m : ℕ) (η : ℝ) (βBB1 βBB2 : ℕ → ℝ) (k : ℕ) :
    abbMinStep m η βBB1 βBB2 k =
      if hk : 0 < k then
        if βBB2 k < η * βBB1 k then
          (Finset.Icc (max 1 (k - m)) k).inf'
            (Finset.nonempty_Icc.mpr (max_le hk (Nat.sub_le k m))) βBB2
        else βBB1 k
      else βBB1 0 := by rfl

@[simp] theorem abbMinStep_zero (m : ℕ) (η : ℝ) (βBB1 βBB2 : ℕ → ℝ) :
    abbMinStep m η βBB1 βBB2 0 = βBB1 0 := by simp [abbMinStep_def]

theorem abbMinStep_pos {m : ℕ} {η : ℝ} {βBB1 βBB2 : ℕ → ℝ}
    (h1 : ∀ j, 0 < βBB1 j) (h2 : ∀ j, 1 ≤ j → 0 < βBB2 j) (k : ℕ) :
    0 < abbMinStep m η βBB1 βBB2 k := by
  rw [abbMinStep_def]; split_ifs with hk hlt
  · rw [Finset.lt_inf'_iff]; intro j hj
    exact h2 j ((le_max_left 1 (k - m)).trans (Finset.mem_Icc.mp hj).1)
  · exact h1 k
  · exact h1 0

theorem abbMinStep_bounds {m : ℕ} {η βMin βMax : ℝ} {βBB1 βBB2 : ℕ → ℝ}
    (h1 : ∀ j, βBB1 j ∈ Set.Icc βMin βMax)
    (h2 : ∀ j, 1 ≤ j → βBB2 j ∈ Set.Icc βMin βMax) (k : ℕ) :
    abbMinStep m η βBB1 βBB2 k ∈ Set.Icc βMin βMax ∧
      (0 < k → βBB2 k < η * βBB1 k → abbMinStep m η βBB1 βBB2 k ≤ βBB2 k) := by
  rw [abbMinStep_def]; split_ifs with hk hlt
  · have hkmem : k ∈ Finset.Icc (max 1 (k - m)) k :=
      Finset.mem_Icc.mpr ⟨max_le hk (Nat.sub_le k m), le_rfl⟩
    refine ⟨⟨?_, (Finset.inf'_le βBB2 hkmem).trans (h2 k hk).2⟩,
      fun _ _ ↦ Finset.inf'_le βBB2 hkmem⟩
    rw [Finset.le_inf'_iff]; intro j hj
    exact (h2 j ((le_max_left 1 (k - m)).trans (Finset.mem_Icc.mp hj).1)).1
  · exact ⟨h1 k, fun _ hbad ↦ False.elim (hlt hbad)⟩
  · exact ⟨h1 0, fun hk0 _ ↦ False.elim (hk hk0)⟩

/-- Adaptive threshold sequence `η_k` for `ABB_bon` (`lmsd2.tex:838-844`). -/
noncomputable def abbBonEta (η₀ : ℝ) (βBB1 βBB2 : ℕ → ℝ) : ℕ → ℝ :=
  Nat.rec η₀ fun k ηk ↦
    if βBB2 k < ηk * βBB1 k then (9 / 10 : ℝ) * ηk else (11 / 10 : ℝ) * ηk

theorem abbBonEta_def (η₀ : ℝ) (βBB1 βBB2 : ℕ → ℝ) :
    abbBonEta η₀ βBB1 βBB2 = Nat.rec η₀ (fun k ηk ↦
      if βBB2 k < ηk * βBB1 k then (9 / 10 : ℝ) * ηk else (11 / 10 : ℝ) * ηk) := by rfl

@[simp] theorem abbBonEta_zero (η₀ : ℝ) (βBB1 βBB2 : ℕ → ℝ) :
    abbBonEta η₀ βBB1 βBB2 0 = η₀ := by rfl

@[simp] theorem abbBonEta_succ (η₀ : ℝ) (βBB1 βBB2 : ℕ → ℝ) (k : ℕ) :
    abbBonEta η₀ βBB1 βBB2 (k + 1) =
      if βBB2 k < abbBonEta η₀ βBB1 βBB2 k * βBB1 k then
        (9 / 10 : ℝ) * abbBonEta η₀ βBB1 βBB2 k
      else (11 / 10 : ℝ) * abbBonEta η₀ βBB1 βBB2 k := by rfl

theorem abbBonEta_pos {η₀ : ℝ} (hη : 0 < η₀) (βBB1 βBB2 : ℕ → ℝ) (k : ℕ) :
    0 < abbBonEta η₀ βBB1 βBB2 k := by
  induction k with | zero => exact hη | succ k ih => rw [abbBonEta_succ]; split_ifs <;> positivity

/-- The `ABB_bon` adaptive Barzilai–Borwein stepsize (`lmsd2.tex:836-844`). -/
noncomputable def abbBonStep (m : ℕ) (η₀ : ℝ) (βBB1 βBB2 : ℕ → ℝ) (k : ℕ) : ℝ :=
  abbMinStep m (abbBonEta η₀ βBB1 βBB2 k) βBB1 βBB2 k

theorem abbBonStep_def (m : ℕ) (η₀ : ℝ) (βBB1 βBB2 : ℕ → ℝ) (k : ℕ) :
    abbBonStep m η₀ βBB1 βBB2 k = abbMinStep m (abbBonEta η₀ βBB1 βBB2 k) βBB1 βBB2 k := by rfl

@[simp] theorem abbBonStep_apply (m : ℕ) (η₀ : ℝ) (βBB1 βBB2 : ℕ → ℝ) (k : ℕ) :
    abbBonStep m η₀ βBB1 βBB2 k = abbMinStep m (abbBonEta η₀ βBB1 βBB2 k) βBB1 βBB2 k := by rfl

theorem abbBonStep_pos {m : ℕ} {η₀ : ℝ} {βBB1 βBB2 : ℕ → ℝ}
    (h1 : ∀ j, 0 < βBB1 j) (h2 : ∀ j, 1 ≤ j → 0 < βBB2 j) (k : ℕ) :
    0 < abbBonStep m η₀ βBB1 βBB2 k := abbMinStep_pos h1 h2 k

/-- **Average number of stepsizes per sweep (`lmsd2.tex:984-985`)**. -/
theorem sweep_avg_ratio_mem_Icc {S m : ℕ} (hS : 0 < S) (len : Fin S → ℕ)
    (hlen : ∀ i : Fin S, 1 ≤ len i ∧ len i ≤ m) :
    ((∑ i : Fin S, len i : ℕ) : ℝ) / (S : ℝ) ∈ Set.Icc (1 : ℝ) (m : ℝ) := by
  have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  refine ⟨(le_div_iff₀ hS_pos).mpr ?_, (div_le_iff₀ hS_pos).mpr ?_⟩
  · simpa only [one_mul, Nat.cast_le] using
      (by simp : S = ∑ _i : Fin S, (1 : ℕ)).trans_le (Finset.sum_le_sum fun i _ ↦ (hlen i).1)
  · simpa only [mul_comm (m : ℝ) (S : ℝ), ← Nat.cast_mul, Nat.cast_le] using
      (Finset.sum_le_sum fun i _ ↦ (hlen i).2).trans (by simp)

/-- **Joint `n = 3, m = 2` non-vacuity benchmark (`lmsd2.tex:826-827`)**. -/
theorem algo_lmsd_fin_three_benchmark :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 2, 4]
    let xStar : Fin 3 → ℝ := ![1, 1, 1]
    let b : Fin 3 → ℝ := A *ᵥ xStar
    let x₀ : Fin 3 → ℝ := (10 : ℝ) • xStar
    let β₀ : Fin 2 → ℝ := ![1, 1 / 2]
    let x₁ : Fin 3 → ℝ := sdStep x₀ (β₀ 0) (quadGrad A b x₀)
    let x₂ : Fin 3 → ℝ := sdStep x₁ (β₀ 1) (quadGrad A b x₁)
    let g : Fin 3 → Fin 3 → ℝ := ![quadGrad A b x₀, quadGrad A b x₁, quadGrad A b x₂]
    let xSeq : ℕ → Fin 3 → ℝ := Nat.rec x₀ fun k xk ↦
      sdStep xk (if k = 0 then 1 else if k = 1 then 1 / 2 else 1 / 8) (quadGrad A b xk)
    A.PosDef ∧ quadGrad A b xStar = 0 ∧ IsQuadGradientChain A g β₀ ∧
      ((gradMatrix g)ᵀ * gradMatrix g).PosDef ∧
      quadObj A b (sdStep x₀ (bb1Step A (quadGrad A b x₀)) (quadGrad A b x₀)) < quadObj A b x₀ ∧
      ∀ k : ℕ, 0 < abbMinStep 5 (4 / 5) (fun j ↦ bb1Step A (quadGrad A b (xSeq j)))
        (fun j ↦ bb2Step A (quadGrad A b (xSeq j))) k := by
  intro A xStar b x₀ β₀ x₁ x₂ g xSeq
  have hA : A.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hb : b = ![1, 2, 4] := by
    ext i; dsimp only [b]; rw [Matrix.mulVec_diagonal]; fin_cases i <;> norm_num [xStar]
  have hx0 : x₀ = ![10, 10, 10] := by ext i; fin_cases i <;> norm_num [x₀, xStar]
  have hg0' : quadGrad A b x₀ = ![9, 18, 36] := by
    ext i; rw [quadGrad_apply, Pi.sub_apply, Matrix.mulVec_diagonal, hb, hx0]
    fin_cases i <;> norm_num
  have hx1 : x₁ = ![1, -8, -26] := by
    ext i; change sdStep x₀ (β₀ 0) (quadGrad A b x₀) i = _
    rw [sdStep_apply, hg0', hx0]; fin_cases i <;> norm_num [β₀]
  have hg1' : quadGrad A b x₁ = ![0, -18, -108] := by
    ext i; rw [quadGrad_apply, Pi.sub_apply, Matrix.mulVec_diagonal, hb, hx1]
    fin_cases i <;> norm_num
  have hx2 : x₂ = ![1, 1, 28] := by
    ext i; change sdStep x₁ (β₀ 1) (quadGrad A b x₁) i = _
    rw [sdStep_apply, hg1', hx1]; fin_cases i <;> norm_num [β₀]
  have hg2_2 : quadGrad A b x₂ 2 = 108 := by
    rw [quadGrad_apply, Pi.sub_apply, Matrix.mulVec_diagonal, hb, hx2]; norm_num
  have hchain : IsQuadGradientChain A g β₀ := by
    rw [isQuadGradientChain_iff]; intro j; fin_cases j <;> exact quadGrad_sdStep A b _ _ _
  have hG_inj : Function.Injective (gradMatrix g).mulVec := fun u v huv ↦ by
    have hsub : gradMatrix g *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
    have h0 := congrFun hsub 0; have h1 := congrFun hsub 1
    simp only [Matrix.mulVec, dotProduct, gradMatrix_apply, Fin.sum_univ_two, Fin.castSucc_zero,
      Fin.castSucc_one, g, Matrix.cons_val_zero, Matrix.cons_val_one, hg0', hg1',
      Pi.zero_apply, Pi.sub_apply] at h0 h1
    have hu0 : u 0 = v 0 := sub_eq_zero.mp (by linarith)
    have hu1 : u 1 = v 1 := sub_eq_zero.mp (by linarith)
    ext i; fin_cases i <;> assumption
  have hGtG_pd : ((gradMatrix g)ᵀ * gradMatrix g).PosDef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_one] using
      Matrix.PosDef.conjTranspose_mul_mul_same (Matrix.PosDef.one (n := Fin 3) (R := ℝ)) hG_inj
  have hg0_ne : quadGrad A b x₀ ≠ 0 := fun h ↦ by
    have := congrFun h 0; rw [hg0'] at this; norm_num at this
  have hgseq_2 : ∀ k : ℕ, quadGrad A b (xSeq (k + 2)) 2 = 108 * (1 / 2 : ℝ) ^ k := fun k ↦ by
    induction k with
    | zero => change quadGrad A b x₂ 2 = 108 * (1 / 2 : ℝ) ^ 0; rw [hg2_2]; norm_num
    | succ k ih =>
      rw [show k + 1 + 2 = k + 3 by omega,
        show xSeq (k + 3) = sdStep (xSeq (k + 2)) (1 / 8) (quadGrad A b (xSeq (k + 2))) from rfl,
        quadGrad_sdStep]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, A, mulVec_diagonal,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; rw [ih, pow_succ']; ring
  have hgseq_ne : ∀ j : ℕ, quadGrad A b (xSeq j) ≠ 0 := fun j ↦ by
    rcases j with _ | _ | k
    · exact hg0_ne
    · intro h; have h1 : quadGrad A b x₁ 1 = 0 := (show xSeq 1 = x₁ from rfl) ▸ congrFun h 1
      rw [hg1'] at h1; norm_num at h1
    · intro h; have h2 := congrFun h 2; rw [hgseq_2 k, Pi.zero_apply] at h2
      linarith [show (0 : ℝ) < 108 * (1 / 2 : ℝ) ^ k by positivity]
  exact ⟨hA, by rw [quadGrad_apply, sub_self], hchain, hGtG_pd,
    ((cauchyStep_exact_line_search hA b x₀).2.2 hg0_ne).2,
    abbMinStep_pos (fun j ↦ bb1Step_pos hA (hgseq_ne j)) (fun j _ ↦ bb2Step_pos hA (hgseq_ne j))⟩

end Papers.arxiv_2308_15145
