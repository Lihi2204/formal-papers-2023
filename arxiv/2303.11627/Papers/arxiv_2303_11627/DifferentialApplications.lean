module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksim V. Kukushkin, "Schatten-von Neumann
   classes with more subtle asymptotics than one of the power type", arXiv:2303.11627v1,
   https://arxiv.org/abs/2303.11627. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_11627.AbelLidskii
public import Papers.arxiv_2303_11627.ExamplesAndErrata

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Diagonal
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Isometry

/-!
# Section 3.4 Sturm–Liouville Operator and Remaining Errata Counterexamples

Formalizes the connected 1D Dirichlet Sturm–Liouville application (`main.tex` lines 660--671) and
remaining compiled-source discrepancies from M. V. Kukushkin, *Schatten-von Neumann classes with
more subtle asymptotics than one of the power type* (`arXiv:2303.11627v1`), under standard Lean
axioms on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

1. **Connected 1D Dirichlet Sturm–Liouville (`main.tex` lines 660--671, `μ = 2`, `ξ = 1/2`)**:
   explicit differential operator `sturmLiouvilleRawOp a₀` (`-u'' + a₀ u`) on the smooth core
   `M_SL ⊆ L²(0, π)`, wired through `dirichletSinBasis` to `(H1)`/`(H2)`, `sectorialFormInv`
   (`MemSchattenStar (1/2)` for `-u''`), and—for the shifted operator `-u'' + 16u` whose spectrum
   exceeds $e^e$ (whereas `phiFun (1/2) κ 1 = 0`)—directly to `theorem3_abelLidskii_with_gaps`
   (`sturmLiouville_subtle_theorem3` and `sturmLiouville_subtle_theorem3_concrete`).
2. **Additional errata counterexamples**:
   - `erratum_L1117_polar_range_insufficient` (Section 3.5 Example 2, `f ∈ R(B)` vs `f ∈ H`),
   - `erratum_L835_singularValue_inv_typo` (`main.tex:835`, `s_m⁻¹` typo for `s_m`),
   - `erratum_L837_one_log_one` (`main.tex:837, 1111`, `m = 1` gives `1 ln 1 = 0`).
-/

open scoped InnerProductSpace NNReal ENNReal ComplexStarModule
open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2303_11627

public section

/-! ### Private Hilbert-basis diagonal transport helpers -/

private theorem sl_dense_span_hilbertBasis {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : HilbertBasis ι ℂ H) :
    Dense (Submodule.span ℂ (Set.range b) : Set H) := fun y ↦ by
  change y ∈ (Submodule.span ℂ (Set.range b)).topologicalClosure
  rw [b.dense_span]
  trivial

private theorem sl_span_coeff_support_finite {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : HilbertBasis ι ℂ H) (h_or : Orthonormal ℂ b)
    {f : H} (hf : f ∈ Submodule.span ℂ (Set.range b)) :
    (Function.support (fun i : ι ↦ ⟪b i, f⟫_ℂ)).Finite := by
  classical
  refine Submodule.span_induction
    (p := fun v _ ↦ (Function.support (fun i : ι ↦ ⟪b i, v⟫_ℂ)).Finite)
    (?_) (?_) (?_) (?_) hf
  · rintro _ ⟨j, rfl⟩
    refine (Set.finite_singleton j).subset fun i hi ↦ ?_
    simp only [Function.mem_support, ne_eq, Set.mem_singleton_iff] at hi ⊢
    by_contra hij
    exact hi ((orthonormal_iff_ite.mp h_or i j).trans (by simp [hij]))
  · simp
  · intro u v _ _ hu hv
    exact (hu.union hv).subset fun i hi ↦ by
      simp only [Function.mem_support, inner_add_right, ne_eq] at hi ⊢
      rcases eq_or_ne ⟪b i, u⟫_ℂ 0 with hu0 | hu0
      · right; intro hv0; exact hi (by simp [hu0, hv0])
      · exact Or.inl hu0
  · intro c u _ hu
    exact hu.subset fun i hi ↦ by
      simp only [Function.mem_support, inner_smul_right, ne_eq] at hi ⊢
      exact right_ne_zero_of_mul hi

private theorem sl_mem_span_range_basis_iff_finSupp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (b : HilbertBasis ℕ ℂ E) (x : E) :
    x ∈ Submodule.span ℂ (Set.range b) ↔ b.repr x ∈ finSuppSubmodule := by
  rw [mem_finSuppSubmodule_iff]
  have hsupp : Function.support (b.repr x : ℕ → ℂ) =
      Function.support (fun i : ℕ ↦ ⟪b i, x⟫_ℂ) := by
    ext i; simp [b.repr_apply_apply]
  constructor
  · intro hx; rw [hsupp]; exact sl_span_coeff_support_finite b b.orthonormal hx
  · intro hx
    have hsum : ∑ i ∈ hx.toFinset, b.repr x i • b i = x := by
      have hs : HasSum (fun i : ℕ ↦ b.repr x i • b i)
          (∑ i ∈ hx.toFinset, b.repr x i • b i) :=
        hasSum_sum_of_ne_finset_zero fun i hi ↦ by
          have h0 : b.repr x i = 0 := by by_contra h; exact hi (hx.mem_toFinset.mpr h)
          simp [h0]
      exact ((b.hasSum_repr x).unique hs).symm
    rw [← hsum]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

private theorem sl_isCompactOperator_conj {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (b : HilbertBasis ℕ ℂ E)
    {T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2} (hT : IsCompactOperator T) :
    IsCompactOperator (b.repr.symm.toLinearIsometry.toContinuousLinearMap ∘L
      T ∘L b.repr.toLinearIsometry.toContinuousLinearMap) := by
  have hTc : IsCompact (closure (T '' Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℂ) 2) 1)) :=
    (isCompactOperator_iff_isCompact_closure_image_closedBall T.toLinearMap zero_lt_one).mp hT
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall
    ((b.repr.symm.toLinearIsometry.toContinuousLinearMap ∘L
      T ∘L b.repr.toLinearIsometry.toContinuousLinearMap).toLinearMap) zero_lt_one).mpr ?_
  set Φ := b.repr.symm.toLinearIsometry.toContinuousLinearMap
  have heq : (Φ ∘L T ∘L b.repr.toLinearIsometry.toContinuousLinearMap) ''
      Metric.closedBall (0 : E) 1 =
      Φ '' (T '' Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℂ) 2) 1) := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨T (b.repr x), ⟨b.repr x, by simpa using hx, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨b.repr.symm z, by simpa using hz, by simp [Φ]⟩
  change IsCompact (closure ((Φ ∘L T ∘L b.repr.toLinearIsometry.toContinuousLinearMap) ''
    Metric.closedBall (0 : E) 1))
  rw [heq]
  have hsub : closure (Φ '' (T '' Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℂ) 2) 1)) ⊆
      Φ '' closure (T '' Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℂ) 2) 1) :=
    closure_minimal (Set.image_mono subset_closure) (hTc.image Φ.continuous).isClosed
  exact (hTc.image Φ.continuous).of_isClosed_subset isClosed_closure hsub

private theorem sl_isCompactEmbedding_conj {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (b : HilbertBasis ℕ ℂ E) {φv : ℕ → ℂ} (hφ_pos : ∀ n, 0 < ‖φv n‖)
    (hφ_tend : Tendsto (fun n ↦ ‖φv n‖) atTop atTop) :
    IsCompactEmbedding (b.repr.symm.toLinearIsometry.toContinuousLinearMap ∘L
      diagWeightOp φv hφ_tend ∘L b.repr.toLinearIsometry.toContinuousLinearMap) := by
  obtain ⟨hinj, hdense, hcomp⟩ :=
    isCompactEmbedding_iff.mp (isCompactEmbedding_diagWeightOp hφ_pos hφ_tend)
  refine isCompactEmbedding_iff.mpr ⟨fun f g hfg ↦ b.repr.injective (hinj (b.repr.symm.injective
    hfg)), fun y ↦ ?_, sl_isCompactOperator_conj b hcomp⟩
  rw [Metric.mem_closure_iff]; intro ε hε
  obtain ⟨z, ⟨w, hw⟩, hdist⟩ := Metric.mem_closure_iff.mp (hdense (b.repr y)) ε hε
  refine ⟨b.repr.symm z, ⟨b.repr.symm w, ?_⟩, ?_⟩
  · change b.repr.symm (diagWeightOp φv hφ_tend (b.repr (b.repr.symm w))) = b.repr.symm z
    rw [b.repr.apply_symm_apply, hw]
  · rw [← b.repr.dist_map, b.repr.apply_symm_apply]
    exact hdist

private theorem sl_clm_eq_of_basis_eq {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (b : HilbertBasis ℕ ℂ E) {S T : E →L[ℂ] F} (hb : ∀ n : ℕ, S (b n) = T (b n)) : S = T := by
  refine ContinuousLinearMap.ext fun x ↦ (sl_dense_span_hilbertBasis b).induction ?_
    (isClosed_eq S.continuous T.continuous) x
  rintro y hy
  exact Submodule.span_induction (fun _ ⟨n, hn⟩ ↦ hn ▸ hb n) (by simp)
    (fun _ _ _ _ h₁ h₂ ↦ by simp [h₁, h₂]) (fun c _ _ h₁ ↦ by simp [h₁]) hy

private theorem sl_satisfiesH2_of_repr_diag {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (b : HilbertBasis ℕ ℂ E) {φv : ℕ → ℂ} {ψ : ℝ} (hψ0 : 0 ≤ ψ)
    (hψ : ψ < Real.pi / 2) (hsec : ∀ n, φv n ∈ Complex.closedSector ψ)
    (hφ_pos : ∀ n, 0 < ‖φv n‖) (hφ_tend : Tendsto (fun n ↦ ‖φv n‖) atTop atTop)
    {ι : E →L[ℂ] E} (hι_eq : ι = b.repr.symm.toLinearIsometry.toContinuousLinearMap ∘L
      diagWeightOp φv hφ_tend ∘L b.repr.toLinearIsometry.toContinuousLinearMap)
    {M : Submodule ℂ E} (hM_eq : M = Submodule.span ℂ (Set.range b))
    (L : M →ₗ[ℂ] E) (hL_eq : ∀ (f : M),
      b.repr (L f) = diagWeightedOp φv ⟨b.repr f.1,
        (sl_mem_span_range_basis_iff_finSupp b f.1).mp (hM_eq ▸ f.2)⟩) :
    SatisfiesH2 ι L 1 (Real.cos ψ) := by
  obtain ⟨hC1, hC2, hbd, hcoer⟩ :=
    satisfiesH2_iff.mp (satisfiesH2_diagWeightedOp hψ0 hψ hsec hφ_pos hφ_tend)
  refine satisfiesH2_iff.mpr ⟨hC1, hC2, fun f g ↦ ?_, fun f ↦ ?_⟩
  · let f' : finSuppSubmodule := ⟨b.repr f.1,
      (sl_mem_span_range_basis_iff_finSupp b f.1).mp (hM_eq ▸ f.2)⟩
    let g' : finSuppSubmodule := ⟨b.repr g.1,
      (sl_mem_span_range_basis_iff_finSupp b g.1).mp (hM_eq ▸ g.2)⟩
    have hιg : b.repr (ι g.1) = diagWeightOp φv hφ_tend g'.1 := by rw [hι_eq]; simp [g']
    rw [← b.repr.inner_map_map, hιg, hL_eq f, ← b.repr.norm_map f.1, ← b.repr.norm_map g.1]
    exact hbd f' g'
  · let f' : finSuppSubmodule := ⟨b.repr f.1,
      (sl_mem_span_range_basis_iff_finSupp b f.1).mp (hM_eq ▸ f.2)⟩
    have hιf : b.repr (ι f.1) = diagWeightOp φv hφ_tend f'.1 := by rw [hι_eq]; simp [f']
    rw [← b.repr.inner_map_map, hιf, hL_eq f, ← b.repr.norm_map f.1]
    exact hcoer f'

private theorem sl_sectorialFormInv_diag_conj {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (b : HilbertBasis ℕ ℂ E) {φv : ℕ → ℂ}
    {C₁ C₂ : ℝ} {M : Submodule ℂ E} (hM_eq : M = Submodule.span ℂ (Set.range b))
    (hM : Dense (M : Set E)) {ι : E →L[ℂ] E} {L : M →ₗ[ℂ] E} (hL : SatisfiesH2 ι L C₁ C₂)
    (hι_b : ∀ n : ℕ, ι (b n) = ((‖φv n‖ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) • b n)
    (hL_b : ∀ (n : ℕ) (hn : b n ∈ M),
      L ⟨b n, hn⟩ = (φv n * ((‖φv n‖ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) • b n)
    (hφ_pos : ∀ n : ℕ, 0 < ‖φv n‖)
    (D : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
    (hD : ∀ m : ℕ, D (lp.single (2 : ℝ≥0∞) m (1 : ℂ)) =
      (φv m)⁻¹ • lp.single (2 : ℝ≥0∞) m (1 : ℂ)) :
    sectorialFormInv ι hM L hL =
      b.repr.symm.toLinearIsometry.toContinuousLinearMap ∘L
        D ∘L b.repr.toLinearIsometry.toContinuousLinearMap := by
  refine sl_clm_eq_of_basis_eq b fun m ↦ ?_
  have hm_M : b m ∈ M := hM_eq ▸ Submodule.subset_span ⟨m, rfl⟩
  let α : ℂ := ((‖φv m‖ ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (φv m)⁻¹
  let u : E := α • b m
  have hu_eq : ∀ k : ℕ, extendedForm ι hM L hL (b k) u = ⟪ι (b k), b m⟫_ℂ := fun k ↦ by
    have hk_M : b k ∈ M := hM_eq ▸ Submodule.subset_span ⟨k, rfl⟩
    have hu_M : u ∈ M := M.smul_mem α hm_M
    rw [extendedForm_apply_coe ι hM hL ⟨b k, hk_M⟩ ⟨u, hu_M⟩]
    change ⟪ι (b k), L (α • ⟨b m, hm_M⟩)⟫_ℂ = ⟪ι (b k), b m⟫_ℂ
    simp_rw [map_smul, hι_b k, hL_b m hm_M, inner_smul_left, inner_smul_right,
      orthonormal_iff_ite.mp b.orthonormal k m]
    by_cases hkm : k = m
    · subst hkm; simp only [↓reduceIte, mul_one]
      have hnr : starRingEnd ℂ ((‖φv k‖ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) =
          ((‖φv k‖ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := Complex.conj_ofReal _
      have hrp : ‖φv k‖ ^ (-(1 / 2 : ℝ)) * ‖φv k‖ ^ (1 / 2 : ℝ) = 1 := by
        rw [← Real.rpow_add (hφ_pos k)]; norm_num
      have hne : φv k ≠ 0 := norm_pos_iff.mp (hφ_pos k)
      rw [hnr]; dsimp only [α]
      calc ((‖φv k‖ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
              (((‖φv k‖ ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (φv k)⁻¹ *
                (φv k * ((‖φv k‖ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)))
          = (((‖φv k‖ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ((‖φv k‖ ^ (1 / 2 : ℝ) : ℝ) : ℂ)) *
              ((φv k)⁻¹ * φv k) * ((‖φv k‖ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by ring
        _ = 1 * 1 * ((‖φv k‖ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
            rw [← Complex.ofReal_mul, hrp, Complex.ofReal_one, inv_mul_cancel₀ hne]
        _ = ((‖φv k‖ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by ring
    · simp [hkm]
  have hv_all : ∀ v : E, extendedForm ι hM L hL v u = ⟪ι v, b m⟫_ℂ := fun v ↦ by
    refine (sl_dense_span_hilbertBasis b).induction ?_ (isClosed_eq ?_ ?_) v
    · rintro y hy
      refine Submodule.span_induction (fun _ ⟨k, hk⟩ ↦ hk ▸ hu_eq k) (by simp)
        (fun _ _ _ _ h₁ h₂ ↦ by simp [h₁, h₂, inner_add_left])
        (fun c _ _ h₁ ↦ by simp [h₁, inner_smul_left]) hy
    · exact Continuous.clm_apply (extendedForm ι hM L hL).continuous continuous_const
    · exact ι.continuous.inner continuous_const
  obtain ⟨v_sol, hv_sol_eq, hv_sol⟩ := exists_sectorialFormInv_preimage ι hM hL (b m)
  have hu_sol : u = v_sol := by
    by_contra hne
    have hdiff0 : extendedForm ι hM L hL (u - v_sol) (u - v_sol) = 0 := by
      rw [map_sub, hv_all (u - v_sol), hv_sol (u - v_sol), sub_self]
    have hcoer := coercive_extendedForm ι hM hL (u - v_sol)
    rw [hdiff0, Complex.zero_re] at hcoer
    have hC2 := (satisfiesH2_iff.mp hL).2.1
    have hnorm : ‖u - v_sol‖ = 0 := by
      by_contra hnz
      have hpos : 0 < ‖u - v_sol‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hnz)
      have : 0 < C₂ * ‖u - v_sol‖ ^ 2 := mul_pos hC2 (sq_pos_of_pos hpos)
      linarith
    exact hne (sub_eq_zero.mp (norm_eq_zero.mp hnorm))
  have hsect_bm : sectorialFormInv ι hM L hL (b m) = (φv m)⁻¹ • b m := by
    rw [← hv_sol_eq, ← hu_sol]; change ι (α • b m) = _
    rw [map_smul, hι_b m, smul_smul]; congr 1; dsimp only [α]
    have hrp : ‖φv m‖ ^ (1 / 2 : ℝ) * ‖φv m‖ ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [← Real.rpow_add (hφ_pos m)]; norm_num
    rw [mul_right_comm, ← Complex.ofReal_mul, hrp, Complex.ofReal_one, one_mul]
  rw [hsect_bm]
  change _ = b.repr.symm (D (b.repr (b m)))
  rw [b.repr_self, hD m, map_smul, b.repr_symm_single]

/-! ### 1. Connected 1D Dirichlet Sturm–Liouville (`main.tex` lines 660–671) -/

section SturmLiouvilleFull

/-- Smooth boundary-vanishing dense core $\mathfrak{M}_{\mathrm{SL}} = \mathrm{span}\{e_n\}
\subseteq L^2(0, \pi)$ for the Dirichlet Sturm–Liouville problem (`main.tex` lines 661–671). -/
noncomputable def M_SL : Submodule ℂ H_SL :=
  Submodule.span ℂ (Set.range dirichletSinLp)

private theorem M_SL_eq_span_basis :
    M_SL = Submodule.span ℂ (Set.range dirichletSinBasis) := by
  unfold M_SL; rw [coe_dirichletSinBasis]

/-- Density of `M_SL` in $L^2(0, \pi)$. -/
theorem dense_M_SL : Dense (M_SL : Set H_SL) := by
  rw [M_SL_eq_span_basis]; exact sl_dense_span_hilbertBasis dirichletSinBasis

/-- Canonical smooth representative of $f \in \mathfrak{M}_{\mathrm{SL}}$ on $\mathbb{R}$. -/
noncomputable def slSmoothRep (f : M_SL) (x : ℝ) : ℂ :=
  ∑' k : ℕ, ⟪dirichletSinBasis k, f.1⟫_ℂ * dirichletSin k x

private theorem slSmoothRep_finSupport (f : M_SL) :
    (Function.support (fun k : ℕ ↦ ⟪dirichletSinBasis k, f.1⟫_ℂ)).Finite :=
  sl_span_coeff_support_finite dirichletSinBasis dirichletSinBasis.orthonormal
    (M_SL_eq_span_basis ▸ f.2)

private theorem slSmoothRep_eq_finset_sum (f : M_SL) :
    slSmoothRep f = fun x ↦
      ∑ k ∈ (slSmoothRep_finSupport f).toFinset,
        ⟪dirichletSinBasis k, f.1⟫_ℂ * dirichletSin k x := funext fun x ↦ by
  refine tsum_eq_sum fun k hk ↦ ?_
  have h0 : ⟪dirichletSinBasis k, f.1⟫_ℂ = 0 := by
    by_contra h; exact hk ((slSmoothRep_finSupport f).mem_toFinset.mpr h)
  rw [h0, zero_mul]

private theorem sl_dirichletSin_hasDerivAt (m : ℕ) (t : ℝ) :
    HasDerivAt (dirichletSin m)
      ((Real.sqrt (2 / Real.pi) * (m + 1 : ℝ) * Real.cos ((m + 1 : ℝ) * t) : ℝ) : ℂ) t := by
  rw [show dirichletSin m = fun y : ℝ ↦
      ((Real.sqrt (2 / Real.pi) * Real.sin ((m + 1 : ℝ) * y) : ℝ) : ℂ) from
    funext fun y ↦ dirichletSin_def m y]
  exact (((Real.hasDerivAt_sin ((m + 1 : ℝ) * t)).comp t
    (by simpa using (hasDerivAt_id t).const_mul (m + 1 : ℝ))).const_mul
    (Real.sqrt (2 / Real.pi))).congr_deriv (by ring) |>.ofReal_comp

private theorem sl_deriv_dirichletSin_hasDerivAt (m : ℕ) (t : ℝ) :
    HasDerivAt (deriv (dirichletSin m))
      (-((sturmLiouvilleEig m : ℝ) : ℂ) * dirichletSin m t) t := by
  rw [show deriv (dirichletSin m) = fun y : ℝ ↦
      ((Real.sqrt (2 / Real.pi) * (m + 1 : ℝ) * Real.cos ((m + 1 : ℝ) * y) : ℝ) : ℂ) from
    funext fun y ↦ (sl_dirichletSin_hasDerivAt m y).deriv]
  have hr := (((Real.hasDerivAt_cos ((m + 1 : ℝ) * t)).comp t
    (by simpa using (hasDerivAt_id t).const_mul (m + 1 : ℝ))).const_mul
    (Real.sqrt (2 / Real.pi) * (m + 1 : ℝ))).ofReal_comp
  refine hr.congr_deriv ?_; rw [dirichletSin_def, sturmLiouvilleEig_def]; push_cast; ring

private theorem sl_neg_deriv_deriv_smoothRep (f : M_SL) (x : ℝ) :
    -deriv (deriv (slSmoothRep f)) x =
      ∑ k ∈ (slSmoothRep_finSupport f).toFinset,
        ((sturmLiouvilleEig k : ℝ) : ℂ) * ⟪dirichletSinBasis k, f.1⟫_ℂ * dirichletSin k x := by
  let s := (slSmoothRep_finSupport f).toFinset
  have hd1 (y : ℝ) : HasDerivAt (slSmoothRep f)
      (∑ k ∈ s, ⟪dirichletSinBasis k, f.1⟫_ℂ * deriv (dirichletSin k) y) y := by
    rw [slSmoothRep_eq_finset_sum f]
    exact HasDerivAt.fun_sum fun k _ ↦
      ((sl_dirichletSin_hasDerivAt k y).deriv ▸
        (sl_dirichletSin_hasDerivAt k y)).const_mul _
  have hd1_fun : deriv (slSmoothRep f) =
      fun y ↦ ∑ k ∈ s, ⟪dirichletSinBasis k, f.1⟫_ℂ * deriv (dirichletSin k) y :=
    funext fun y ↦ (hd1 y).deriv
  have hd2 : HasDerivAt (deriv (slSmoothRep f))
      (∑ k ∈ s, ⟪dirichletSinBasis k, f.1⟫_ℂ *
        (-((sturmLiouvilleEig k : ℝ) : ℂ) * dirichletSin k x)) x := by
    rw [hd1_fun]
    exact HasDerivAt.fun_sum fun k _ ↦ (sl_deriv_dirichletSin_hasDerivAt k x).const_mul _
  rw [hd2.deriv, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

private theorem slSmoothRep_differentiableAt (f : M_SL) (x : ℝ) :
    DifferentiableAt ℝ (slSmoothRep f) x ∧
      DifferentiableAt ℝ (deriv (slSmoothRep f)) x := by
  let s := (slSmoothRep_finSupport f).toFinset
  have hd1 (y : ℝ) : HasDerivAt (slSmoothRep f)
      (∑ k ∈ s, ⟪dirichletSinBasis k, f.1⟫_ℂ * deriv (dirichletSin k) y) y := by
    rw [slSmoothRep_eq_finset_sum f]
    exact HasDerivAt.fun_sum fun k _ ↦
      ((sl_dirichletSin_hasDerivAt k y).deriv ▸
        (sl_dirichletSin_hasDerivAt k y)).const_mul _
  have hd1_fun : deriv (slSmoothRep f) =
      fun y ↦ ∑ k ∈ s, ⟪dirichletSinBasis k, f.1⟫_ℂ * deriv (dirichletSin k) y :=
    funext fun y ↦ (hd1 y).deriv
  have hd2 : HasDerivAt (deriv (slSmoothRep f))
      (∑ k ∈ s, ⟪dirichletSinBasis k, f.1⟫_ℂ *
        (-((sturmLiouvilleEig k : ℝ) : ℂ) * dirichletSin k x)) x := by
    rw [hd1_fun]
    exact HasDerivAt.fun_sum fun k _ ↦ (sl_deriv_dirichletSin_hasDerivAt k x).const_mul _
  exact ⟨(hd1 x).differentiableAt, hd2.differentiableAt⟩

private theorem continuous_dirichletSin' (m : ℕ) : Continuous (dirichletSin m) := by
  rw [show dirichletSin m = fun x : ℝ ↦
      ((Real.sqrt (2 / Real.pi) * Real.sin ((m + 1 : ℝ) * x) : ℝ) : ℂ) from
    funext (dirichletSin_def m)]
  exact Complex.continuous_ofReal.comp
    (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))

private theorem memLp_dirichletSin' (m : ℕ) :
    MemLp (dirichletSin m) 2 (volume.restrict (Ioo (0 : ℝ) Real.pi)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) Real.pi)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  refine MemLp.of_bound (continuous_dirichletSin' m).aestronglyMeasurable
    (Real.sqrt (2 / Real.pi)) (ae_of_all _ fun x ↦ ?_)
  rw [dirichletSin_def, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one _)

private theorem memLp_slRawFun (a₀ : ℝ) (f : M_SL) :
    MemLp (fun x ↦ -deriv (deriv (slSmoothRep f)) x + (a₀ : ℂ) * slSmoothRep f x) 2
      (volume.restrict (Ioo (0 : ℝ) Real.pi)) := by
  have heq : (fun x ↦ -deriv (deriv (slSmoothRep f)) x + (a₀ : ℂ) * slSmoothRep f x) =
      fun x ↦ ∑ k ∈ (slSmoothRep_finSupport f).toFinset,
        ((sturmLiouvilleEig k + a₀ : ℝ) : ℂ) * ⟪dirichletSinBasis k, f.1⟫_ℂ *
          dirichletSin k x := funext fun x ↦ by
    rw [sl_neg_deriv_deriv_smoothRep f x, slSmoothRep_eq_finset_sum f, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; push_cast; ring
  rw [heq]
  exact MeasureTheory.memLp_finsetSum _ fun k _ ↦ (memLp_dirichletSin' k).const_mul _

/-- Differential Sturm–Liouville operator $(L_{a_0} u)(x) = -u''(x) + a_0 u(x)$ on `M_SL`
(`main.tex` line 662 corresponds to `a₀ = 0`). -/
noncomputable def sturmLiouvilleRawOp (a₀ : ℝ) : M_SL →ₗ[ℂ] H_SL where
  toFun f := (memLp_slRawFun a₀ f).toLp _
  map_add' f g := by
    have hadd_fn : slSmoothRep (f + g) = slSmoothRep f + slSmoothRep g := funext fun x ↦ by
      rw [slSmoothRep_eq_finset_sum (f + g), slSmoothRep_eq_finset_sum f,
        slSmoothRep_eq_finset_sum g, Pi.add_apply]
      dsimp only
      let S := (slSmoothRep_finSupport (f + g)).toFinset ∪
        (slSmoothRep_finSupport f).toFinset ∪ (slSmoothRep_finSupport g).toFinset
      have hsub (h : M_SL) (hs : (slSmoothRep_finSupport h).toFinset ⊆ S) :
          ∑ k ∈ (slSmoothRep_finSupport h).toFinset,
            ⟪dirichletSinBasis k, h.1⟫_ℂ * dirichletSin k x =
          ∑ k ∈ S, ⟪dirichletSinBasis k, h.1⟫_ℂ * dirichletSin k x :=
        Finset.sum_subset hs fun k _ hk ↦ by
          have h0 : ⟪dirichletSinBasis k, h.1⟫_ℂ = 0 := by
            by_contra hne; exact hk ((slSmoothRep_finSupport h).mem_toFinset.mpr hne)
          rw [h0, zero_mul]
      rw [hsub (f + g) (Finset.subset_union_left.trans Finset.subset_union_left),
        hsub f (Finset.subset_union_right.trans Finset.subset_union_left),
        hsub g Finset.subset_union_right, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change ⟪dirichletSinBasis k, f.1 + g.1⟫_ℂ * _ = _
      rw [inner_add_right, add_mul]
    have hderiv_add (x : ℝ) : deriv (slSmoothRep (f + g)) x =
        deriv (slSmoothRep f) x + deriv (slSmoothRep g) x := by
      rw [hadd_fn]
      exact deriv_add (slSmoothRep_differentiableAt f x).1 (slSmoothRep_differentiableAt g x).1
    have hd2_add (x : ℝ) : -deriv (deriv (slSmoothRep (f + g))) x + (a₀ : ℂ) *
        slSmoothRep (f + g) x =
        (-deriv (deriv (slSmoothRep f)) x + (a₀ : ℂ) * slSmoothRep f x) +
        (-deriv (deriv (slSmoothRep g)) x + (a₀ : ℂ) * slSmoothRep g x) := by
      have hdd : deriv (deriv (slSmoothRep (f + g))) =
          deriv (deriv (slSmoothRep f) + deriv (slSmoothRep g)) :=
        congrArg deriv (funext hderiv_add)
      rw [hdd, deriv_add (slSmoothRep_differentiableAt f x).2
        (slSmoothRep_differentiableAt g x).2, hadd_fn, Pi.add_apply]
      ring
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_slRawFun a₀ (f + g)),
      Lp.coeFn_add ((memLp_slRawFun a₀ f).toLp _) ((memLp_slRawFun a₀ g).toLp _),
      MemLp.coeFn_toLp (memLp_slRawFun a₀ f),
      MemLp.coeFn_toLp (memLp_slRawFun a₀ g)] with x h1 h2 h3 h4
    rw [h1, hd2_add x, h2, Pi.add_apply, h3, h4]
  map_smul' c f := by
    have hsmul_fn : slSmoothRep (c • f) = c • slSmoothRep f := funext fun x ↦ by
      change (∑' k : ℕ, ⟪dirichletSinBasis k, c • f.1⟫_ℂ * dirichletSin k x) =
        c * (∑' k : ℕ, ⟪dirichletSinBasis k, f.1⟫_ℂ * dirichletSin k x)
      rw [← tsum_mul_left]
      exact tsum_congr fun k ↦ by rw [inner_smul_right, mul_assoc]
    have hderiv_smul (x : ℝ) : deriv (slSmoothRep (c • f)) x =
        c * deriv (slSmoothRep f) x := by
      rw [hsmul_fn]
      exact deriv_const_mul c (slSmoothRep_differentiableAt f x).1
    have hd2_smul (x : ℝ) : -deriv (deriv (slSmoothRep (c • f))) x + (a₀ : ℂ) *
        slSmoothRep (c • f) x =
        c * (-deriv (deriv (slSmoothRep f)) x + (a₀ : ℂ) * slSmoothRep f x) := by
      have hdd : deriv (deriv (slSmoothRep (c • f))) =
          deriv (fun y ↦ c * deriv (slSmoothRep f) y) := congrArg deriv (funext hderiv_smul)
      rw [hdd, deriv_const_mul c (slSmoothRep_differentiableAt f x).2, hsmul_fn, Pi.smul_apply,
        smul_eq_mul]
      ring
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_slRawFun a₀ (c • f)),
      Lp.coeFn_smul c ((memLp_slRawFun a₀ f).toLp _),
      MemLp.coeFn_toLp (memLp_slRawFun a₀ f)] with x h1 h2 h3
    simp only [RingHom.id_apply]
    rw [h1, hd2_smul x, h2, Pi.smul_apply, smul_eq_mul, h3]

/-- A.e. differential formula `(sturmLiouvilleRawOp a₀ f) x = -f''(x) + a₀ f(x)`. -/
theorem sturmLiouvilleRawOp_ae_eq (a₀ : ℝ) (f : M_SL) :
    (sturmLiouvilleRawOp a₀ f : ℝ → ℂ) =ᵐ[volume.restrict (Ioo (0 : ℝ) Real.pi)]
      fun x ↦ -deriv (deriv (slSmoothRep f)) x + (a₀ : ℂ) * slSmoothRep f x :=
  MemLp.coeFn_toLp (memLp_slRawFun a₀ f)

private theorem sum_smul_dirichletSin_coeFn (s : Finset ℕ) (c : ℕ → ℂ) :
    ((∑ j ∈ s, c j • dirichletSinBasis j : H_SL) : ℝ → ℂ) =ᵐ[
      volume.restrict (Ioo (0 : ℝ) Real.pi)] fun x ↦
        ∑ j ∈ s, c j * dirichletSin j x := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume.restrict (Ioo (0 : ℝ) Real.pi))] with x hx
    exact hx
  | @insert j s hj ih =>
    have hins : (∑ i ∈ insert j s, c i • dirichletSinBasis i) =
        c j • dirichletSinBasis j + ∑ i ∈ s, c i • dirichletSinBasis i := Finset.sum_insert hj
    rw [hins]
    filter_upwards [ih, Lp.coeFn_add (c j • dirichletSinBasis j) _,
      Lp.coeFn_smul (c j) (dirichletSinBasis j),
      coe_dirichletSinBasis ▸ coeFn_dirichletSinLp j] with x hx hadd hsmul hbasis
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hbasis, hx, Finset.sum_insert hj]

/-- Spectral inner product identity `⟪e_k, L_{a₀} f⟫ = (λ_k + a₀) ⟪e_k, f⟫`. -/
theorem sturmLiouvilleRawOp_repr (a₀ : ℝ) (f : M_SL) (k : ℕ) :
    ⟪dirichletSinBasis k, sturmLiouvilleRawOp a₀ f⟫_ℂ =
      ((sturmLiouvilleEig k + a₀ : ℝ) : ℂ) * ⟪dirichletSinBasis k, f.1⟫_ℂ := by
  let s := (slSmoothRep_finSupport f).toFinset
  have hraw_eq : sturmLiouvilleRawOp a₀ f =
      ∑ j ∈ s, (((sturmLiouvilleEig j + a₀ : ℝ) : ℂ) * ⟪dirichletSinBasis j, f.1⟫_ℂ) •
        dirichletSinBasis j := by
    refine Lp.ext ((sturmLiouvilleRawOp_ae_eq a₀ f).trans ?_)
    have hae := (sum_smul_dirichletSin_coeFn s
      (fun j ↦ ((sturmLiouvilleEig j + a₀ : ℝ) : ℂ) * ⟪dirichletSinBasis j, f.1⟫_ℂ)).symm
    have hae1 : (fun x ↦ -deriv (deriv (slSmoothRep f)) x + (a₀ : ℂ) * slSmoothRep f x) =ᵐ[
        volume.restrict (Ioo (0 : ℝ) Real.pi)] fun x ↦
        ∑ j ∈ s, ((sturmLiouvilleEig j + a₀ : ℝ) : ℂ) * ⟪dirichletSinBasis j, f.1⟫_ℂ *
          dirichletSin j x := ae_of_all _ fun x ↦ by
      dsimp only
      rw [sl_neg_deriv_deriv_smoothRep f x, slSmoothRep_eq_finset_sum f]
      dsimp only
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; push_cast; ring
    exact hae1.trans hae
  rw [hraw_eq, inner_sum]
  simp only [inner_smul_right, orthonormal_iff_ite.mp dirichletSinBasis.orthonormal,
    mul_ite, mul_one, mul_zero]
  by_cases hk : k ∈ s
  · rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [Ne.symm hjk]) (fun h ↦ absurd hk h)]
    simp only [↓reduceIte]
  · rw [Finset.sum_eq_zero fun j hj ↦ by
      have hjk : k ≠ j := fun h ↦ hk (h ▸ hj)
      simp [hjk]]
    have h0 : ⟪dirichletSinBasis k, f.1⟫_ℂ = 0 := by
      by_contra h; exact hk ((slSmoothRep_finSupport f).mem_toFinset.mpr h)
    rw [h0, mul_zero]

private theorem sturmLiouvilleRawOp_basis (a₀ : ℝ) (k : ℕ) (hk : dirichletSinBasis k ∈ M_SL) :
    sturmLiouvilleRawOp a₀ ⟨dirichletSinBasis k, hk⟩ =
      ((sturmLiouvilleEig k + a₀ : ℝ) : ℂ) • dirichletSinBasis k := by
  refine dirichletSinBasis.repr.injective ?_
  ext j
  rw [dirichletSinBasis.repr_apply_apply, sturmLiouvilleRawOp_repr,
    orthonormal_iff_ite.mp dirichletSinBasis.orthonormal j k, map_smul, lp.coeFn_smul,
    Pi.smul_apply, smul_eq_mul, dirichletSinBasis.repr_apply_apply,
    orthonormal_iff_ite.mp dirichletSinBasis.orthonormal j k]
  by_cases hjk : j = k
  · subst hjk; simp
  · simp [hjk]

private noncomputable def slUnshiftedLam : ℕ → ℂ := fun n ↦ (sturmLiouvilleEig n : ℂ)

private theorem slUnshiftedLam_props :
    (∀ n : ℕ, slUnshiftedLam n ∈ Complex.closedSector 0) ∧
    (∀ n : ℕ, 0 < ‖slUnshiftedLam n‖) ∧
    Tendsto (fun n : ℕ ↦ ‖slUnshiftedLam n‖) atTop atTop := by
  have hnorm (n : ℕ) : ‖slUnshiftedLam n‖ = (n + 1 : ℝ) ^ 2 := by
    rw [slUnshiftedLam, Complex.norm_real, sturmLiouvilleEig_def,
      Real.norm_of_nonneg (sq_nonneg _)]
  refine ⟨fun n ↦ ?_, fun n ↦ ?_, ?_⟩
  · rw [Complex.closedSector_zero_eq, slUnshiftedLam, sturmLiouvilleEig_def]
    exact ⟨sq_nonneg _, Complex.ofReal_im _⟩
  · rw [hnorm]; positivity
  · simp_rw [hnorm]
    exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-- Compact embedding $\mathfrak{H}_+ \subset\subset L^2(0, \pi)$ for $L u = -u''$. -/
noncomputable def slEmbedOp : H_SL →L[ℂ] H_SL :=
  dirichletSinBasis.repr.symm.toLinearIsometry.toContinuousLinearMap ∘L
    diagWeightOp slUnshiftedLam slUnshiftedLam_props.2.2 ∘L
    dirichletSinBasis.repr.toLinearIsometry.toContinuousLinearMap

private theorem slEmbedOp_mem (f : M_SL) : slEmbedOp f.1 ∈ M_SL := by
  have hmem : slEmbedOp f.1 ∈ Submodule.span ℂ (Set.range dirichletSinBasis) := by
    rw [sl_mem_span_range_basis_iff_finSupp]
    have hf_fin := (sl_mem_span_range_basis_iff_finSupp dirichletSinBasis f.1).mp
      ((SetLike.ext_iff.mp M_SL_eq_span_basis f.1).mp f.2)
    rw [mem_finSuppSubmodule_iff] at hf_fin ⊢
    refine hf_fin.subset fun k hk ↦ ?_
    simp only [Function.mem_support, ne_eq] at hk ⊢
    intro hfk; apply hk
    rw [slEmbedOp]; simp [diagWeightOp_apply, hfk]
  exact (SetLike.ext_iff.mp M_SL_eq_span_basis _).mpr hmem

/-- Transported Dirichlet Sturm–Liouville operator $L u = -u''$ on `M_SL →ₗ[ℂ] H_SL`. -/
noncomputable def slFormOp : M_SL →ₗ[ℂ] H_SL where
  toFun f := sturmLiouvilleRawOp 0 ⟨slEmbedOp f.1, slEmbedOp_mem f⟩
  map_add' f g := by
    have h := (sturmLiouvilleRawOp 0).map_add
      ⟨slEmbedOp f.1, slEmbedOp_mem f⟩ ⟨slEmbedOp g.1, slEmbedOp_mem g⟩
    convert h using 2; ext1; exact map_add slEmbedOp f.1 g.1
  map_smul' c f := by
    have h := (sturmLiouvilleRawOp 0).map_smul c ⟨slEmbedOp f.1, slEmbedOp_mem f⟩
    convert h using 2; ext1; exact map_smul slEmbedOp c f.1

/-- Verification of `(H1)` and `(H2)` for $L u = -u''$ on $L^2(0, \pi)$ (`main.tex:660–671`). -/
theorem sl_satisfies_H1_H2 :
    IsCompactEmbedding slEmbedOp ∧ SatisfiesH2 slEmbedOp slFormOp 1 (Real.cos 0) := by
  have hp := slUnshiftedLam_props
  refine ⟨sl_isCompactEmbedding_conj dirichletSinBasis hp.2.1 hp.2.2,
    sl_satisfiesH2_of_repr_diag dirichletSinBasis le_rfl Real.pi_div_two_pos hp.1 hp.2.1 hp.2.2 rfl
      M_SL_eq_span_basis slFormOp fun f ↦ ?_⟩
  ext k; rw [dirichletSinBasis.repr_apply_apply]
  change ⟪dirichletSinBasis k, sturmLiouvilleRawOp 0 ⟨slEmbedOp f.1, slEmbedOp_mem f⟩⟫_ℂ =
    diagWeightedOp slUnshiftedLam ⟨dirichletSinBasis.repr f.1, _⟩ k
  rw [sturmLiouvilleRawOp_repr, add_zero, diagWeightedOp_apply slUnshiftedLam hp.2.2,
    ← dirichletSinBasis.repr_apply_apply]
  have hrepr : dirichletSinBasis.repr (slEmbedOp f.1) =
      diagWeightOp slUnshiftedLam hp.2.2 (dirichletSinBasis.repr f.1) := by
    rw [slEmbedOp]; simp
  rw [hrepr]; rfl

/-- Form-theoretic inverse of the unshifted Sturm–Liouville operator $L u = -u''$ belongs to
$\mathfrak{S}^\star_{1/2}$ (`μ = 2`, Theorem 1). -/
theorem sl_theorem1_memSchattenStar_half :
    MemSchattenStar (1 / 2)
      (sectorialFormInv slEmbedOp dense_M_SL slFormOp sl_satisfies_H1_H2.2) := by
  have hH1 := sl_satisfies_H1_H2.1
  have hH2 := sl_satisfies_H1_H2.2
  have hp := slUnshiftedLam_props
  let c : ℕ → ℝ≥0 := fun n ↦ ⟨(n + 1 : ℝ)⁻¹, by positivity⟩
  have hc_anti : Antitone c := fun m n hmn ↦ NNReal.coe_le_coe.mp <|
    inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
  let D : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
    lp.diagonalCLM (p := 2) (lp.ofAntitone ℂ hc_anti)
  have hc_app (n : ℕ) : (lp.ofAntitone ℂ hc_anti) n = ((c n : ℝ) : ℂ) :=
    lp.ofAntitone_apply ℂ hc_anti n
  have hc_val (n : ℕ) : (c n : ℝ) = (n + 1 : ℝ)⁻¹ := rfl
  have hD_eq : diagWeightOp slUnshiftedLam hp.2.2 = D := by
    ext f n
    rw [diagWeightOp_apply, lp.diagonalCLM_apply, hc_app, hc_val]
    have hnorm : ‖slUnshiftedLam n‖ = (n + 1 : ℝ) ^ 2 := by
      rw [slUnshiftedLam, Complex.norm_real, sturmLiouvilleEig_def,
        Real.norm_of_nonneg (sq_nonneg _)]
    have hpow : ‖slUnshiftedLam n‖ ^ (-(1 / 2 : ℝ)) = (n + 1 : ℝ)⁻¹ := by
      rw [hnorm, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
      norm_num; exact Real.rpow_neg_one _
    rw [hpow]
  have hι_sv : ∀ n : ℕ, (slEmbedOp.singularValue n : ℝ) = (n + 1 : ℝ)⁻¹ := fun n ↦ by
    have hι_eq : slEmbedOp =
        dirichletSinBasis.repr.symm.toLinearIsometry.toContinuousLinearMap ∘L D ∘L
          dirichletSinBasis.repr.toLinearIsometry.toContinuousLinearMap := by
      rw [slEmbedOp, hD_eq]
    rw [hι_eq, ContinuousLinearMap.singularValue_comp_linearIsometryEquiv D
      dirichletSinBasis.repr dirichletSinBasis.repr.symm,
      lp.singularValue_diagonalCLM_ofAntitone hc_anti n]
    rfl
  have hRH_bd : ∃ c₁ > 0, ∃ c₂ > 0, ∀ n : ℕ,
      c₁ * (n + 1 : ℝ) ^ (-(2 : ℝ)) ≤
        ((realFormInv slEmbedOp dense_M_SL slFormOp hH2).singularValue n : ℝ) ∧
      ((realFormInv slEmbedOp dense_M_SL slFormOp hH2).singularValue n : ℝ) ≤
        c₂ * (n + 1 : ℝ) ^ (-(2 : ℝ)) := by
    refine ⟨1, zero_lt_one, 1, zero_lt_one, fun n ↦ ?_⟩
    obtain ⟨hlo, hhi⟩ := singularValue_realFormInv_equiv hH1 dense_M_SL hH2 n
    have hsq : ((n + 1 : ℝ)⁻¹) ^ 2 = (n + 1 : ℝ) ^ (-(2 : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
      norm_num
    have hlo' : 1 * (n + 1 : ℝ) ^ (-(2 : ℝ)) ≤
        ((realFormInv slEmbedOp dense_M_SL slFormOp hH2).singularValue n : ℝ) := by
      calc 1 * (n + 1 : ℝ) ^ (-(2 : ℝ))
          = 1⁻¹ * (slEmbedOp.singularValue n : ℝ) ^ 2 := by rw [inv_one, hι_sv n, hsq]
        _ ≤ _ := hlo
    have hhi' : ((realFormInv slEmbedOp dense_M_SL slFormOp hH2).singularValue n : ℝ) ≤
        1 * (n + 1 : ℝ) ^ (-(2 : ℝ)) := by
      calc ((realFormInv slEmbedOp dense_M_SL slFormOp hH2).singularValue n : ℝ)
          ≤ (Real.cos 0)⁻¹ * (slEmbedOp.singularValue n : ℝ) ^ 2 := hhi
        _ = 1 * (n + 1 : ℝ) ^ (-(2 : ℝ)) := by rw [Real.cos_zero, inv_one, hι_sv n, hsq]
    exact ⟨hlo', hhi'⟩
  exact theorem1_memSchattenStar_of_twoSided hH1 dense_M_SL hH2 (by norm_num : (0 : ℝ) < 2) hRH_bd

/-- Vanishing of `phiFun (1/2) κ` at the unshifted first Sturm–Liouville eigenvalue `λ₀ = 1`. -/
theorem phiFun_sturmLiouvilleEig_zero {κ : ℝ} (hκ : 0 < κ) :
    phiFun (1 / 2) κ (sturmLiouvilleEig 0 : ℂ) = 0 := by
  have h1 : (sturmLiouvilleEig 0 : ℂ) = 1 := by simp [sturmLiouvilleEig_def]
  rw [h1, phiFun_def, psiFun_def, Complex.log_one, mul_zero, Complex.log_zero, mul_zero,
    Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hκ.ne')]

/-- Quantitative bound $e^e < 16$ via Taylor series of $e^{17/25}$ (`n = 5`). -/
private theorem exp_exp_one_lt_sixteen : Real.exp (Real.exp 1) < 16 := by
  have h_e_lt : Real.exp 1 < 4 * (17 / 25 : ℝ) := by
    linarith [Real.exp_one_lt_d9]
  have h_part : Real.exp (17 / 25 : ℝ) < 2 := by
    have hbd := Real.exp_bound' (x := (17 / 25 : ℝ)) (by norm_num) (by norm_num)
      (n := 5) (by norm_num)
    have hsum : (∑ m ∈ Finset.range 5, (17 / 25 : ℝ) ^ m / m.factorial) +
        (17 / 25 : ℝ) ^ 5 * (5 + 1) / (Nat.factorial 5 * 5) < 2 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      norm_num [Nat.factorial]
    exact hbd.trans_lt hsum
  calc Real.exp (Real.exp 1)
      < Real.exp (4 * (17 / 25 : ℝ)) := Real.exp_lt_exp.mpr h_e_lt
    _ = (Real.exp (17 / 25 : ℝ)) ^ 4 := by
        rw [show (4 : ℝ) * (17 / 25 : ℝ) = ((4 : ℕ) : ℝ) * (17 / 25 : ℝ) by norm_num,
          Real.exp_nat_mul]
    _ < 2 ^ 4 := by gcongr
    _ = 16 := by norm_num

/-- Shifted Dirichlet Sturm–Liouville eigenvalues $\lambda_n = (n + 1)^2 + 16 > e^e$ of
`-u'' + 16 u`. -/
def slShiftedEig (n : ℕ) : ℝ := sturmLiouvilleEig n + 16

/-- Subtle functional-calculus eigenvalues `phiFun (1/2) κ (slShiftedEig n)` (`0 < κ`). -/
noncomputable def slSubtleEig (κ : ℝ) (n : ℕ) : ℂ :=
  phiFun (1 / 2) κ (slShiftedEig n : ℂ)

private theorem slSubtleEig_eq_ofReal {κ : ℝ} (n : ℕ) :
    slSubtleEig κ n =
      ((((slShiftedEig n) ^ (1 / 2 : ℝ) * Real.log (slShiftedEig n) *
        Real.log (Real.log (slShiftedEig n))) ^ κ : ℝ) : ℂ) := by
  have hx_ge : (17 : ℝ) ≤ slShiftedEig n := by
    rw [slShiftedEig, sturmLiouvilleEig_def]
    nlinarith [show (1 : ℝ) ≤ (n + 1 : ℝ) from by exact_mod_cast Nat.succ_pos n]
  have hx_pos : 0 < slShiftedEig n := by linarith
  have hl_gt : Real.exp 1 < Real.log (slShiftedEig n) := by
    have hlt : Real.exp (Real.exp 1) < slShiftedEig n :=
      lt_of_lt_of_le exp_exp_one_lt_sixteen (by linarith)
    rw [← Real.log_exp (Real.exp 1)]
    exact Real.log_lt_log (Real.exp_pos _) hlt
  have hl_pos : 0 < Real.log (slShiftedEig n) := (Real.exp_pos 1).trans hl_gt
  have hll_pos : 0 < Real.log (Real.log (slShiftedEig n)) := by
    rw [← Real.log_one]; exact Real.log_lt_log zero_lt_one
      ((Real.one_lt_exp_iff.mpr zero_lt_one).trans hl_gt)
  rw [slSubtleEig, phiFun_def, psiFun_def,
    ← Complex.ofReal_cpow hx_pos.le (1 / 2 : ℝ),
    ← Complex.ofReal_log hx_pos.le,
    ← Complex.ofReal_log hl_pos.le,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_cpow (by positivity) κ]

private theorem slSubtleEig_props {κ : ℝ} (hκ : 0 < κ) :
    (∀ n : ℕ, 0 < (slSubtleEig κ n).re) ∧
    (∀ n : ℕ, slSubtleEig κ n ∈ Complex.closedSector 0) ∧
    StrictMono (fun n : ℕ ↦ (slSubtleEig κ n).re) ∧
    Tendsto (fun n : ℕ ↦ ‖slSubtleEig κ n‖) atTop atTop ∧
    (∀ n : ℕ, example1Seq κ 16 n ≤ (slSubtleEig κ n).re ∧
      (slSubtleEig κ n).re ≤ 20 ^ κ * example1Seq κ 16 n) := by
  have hre (n : ℕ) : (slSubtleEig κ n).re =
      ((slShiftedEig n) ^ (1 / 2 : ℝ) * Real.log (slShiftedEig n) *
        Real.log (Real.log (slShiftedEig n))) ^ κ := by
    rw [slSubtleEig_eq_ofReal n, Complex.ofReal_re]
  have hx_ge (n : ℕ) : (17 : ℝ) ≤ slShiftedEig n := by
    rw [slShiftedEig, sturmLiouvilleEig_def]
    nlinarith [show (1 : ℝ) ≤ (n + 1 : ℝ) from by exact_mod_cast Nat.succ_pos n]
  have hl_gt (n : ℕ) : Real.exp 1 < Real.log (slShiftedEig n) := by
    have hlt : Real.exp (Real.exp 1) < slShiftedEig n :=
      lt_of_lt_of_le exp_exp_one_lt_sixteen (by linarith [hx_ge n])
    rw [← Real.log_exp (Real.exp 1)]; exact Real.log_lt_log (Real.exp_pos _) hlt
  have hll_pos (n : ℕ) : 0 < Real.log (Real.log (slShiftedEig n)) := by
    rw [← Real.log_one]; exact Real.log_lt_log zero_lt_one
      ((Real.one_lt_exp_iff.mpr zero_lt_one).trans (hl_gt n))
  have hpos (n : ℕ) : 0 < (slSubtleEig κ n).re := by
    rw [hre n]
    have hx_pos : 0 < slShiftedEig n := by linarith [hx_ge n]
    have hl_pos : 0 < Real.log (slShiftedEig n) := (Real.exp_pos 1).trans (hl_gt n)
    exact Real.rpow_pos_of_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos hx_pos _) hl_pos)
      (hll_pos n)) _
  have hsec (n : ℕ) : slSubtleEig κ n ∈ Complex.closedSector 0 := by
    rw [Complex.closedSector_zero_eq, slSubtleEig_eq_ofReal n]
    exact ⟨by simpa [slSubtleEig_eq_ofReal n] using (hpos n).le, Complex.ofReal_im _⟩
  have hstrict : StrictMono (fun n : ℕ ↦ (slSubtleEig κ n).re) := by
    intro m n hmn
    dsimp only; rw [hre m, hre n]
    have hlt_x : slShiftedEig m < slShiftedEig n := by
      rw [slShiftedEig, slShiftedEig, sturmLiouvilleEig_def, sturmLiouvilleEig_def]
      have hm1 : (0 : ℝ) < (m + 1 : ℝ) := by positivity
      have hmnR : (m + 1 : ℝ) < (n + 1 : ℝ) := by exact_mod_cast Nat.add_lt_add_right hmn 1
      nlinarith
    have hx_pos_m : 0 < slShiftedEig m := by linarith [hx_ge m]
    have hx_pos_n : 0 < slShiftedEig n := by linarith [hx_ge n]
    have hl_pos_m : 0 < Real.log (slShiftedEig m) := (Real.exp_pos 1).trans (hl_gt m)
    have hl_pos_n : 0 < Real.log (slShiftedEig n) := (Real.exp_pos 1).trans (hl_gt n)
    have h1 : (slShiftedEig m) ^ (1 / 2 : ℝ) < (slShiftedEig n) ^ (1 / 2 : ℝ) :=
      Real.rpow_lt_rpow hx_pos_m.le hlt_x (by positivity)
    have h2 : Real.log (slShiftedEig m) < Real.log (slShiftedEig n) :=
      Real.log_lt_log hx_pos_m hlt_x
    have h3 : Real.log (Real.log (slShiftedEig m)) < Real.log (Real.log (slShiftedEig n)) :=
      Real.log_lt_log hl_pos_m h2
    have hprod1 : (slShiftedEig m) ^ (1 / 2 : ℝ) * Real.log (slShiftedEig m) <
        (slShiftedEig n) ^ (1 / 2 : ℝ) * Real.log (slShiftedEig n) :=
      mul_lt_mul' h1.le h2 hl_pos_m.le (Real.rpow_pos_of_pos hx_pos_n _)
    have hprod : (slShiftedEig m) ^ (1 / 2 : ℝ) * Real.log (slShiftedEig m) *
        Real.log (Real.log (slShiftedEig m)) <
        (slShiftedEig n) ^ (1 / 2 : ℝ) * Real.log (slShiftedEig n) *
          Real.log (Real.log (slShiftedEig n)) :=
      mul_lt_mul' hprod1.le h3 (hll_pos m).le
        (mul_pos (Real.rpow_pos_of_pos hx_pos_n _) hl_pos_n)
    exact Real.rpow_lt_rpow (mul_nonneg (mul_nonneg (Real.rpow_nonneg hx_pos_m.le _)
      hl_pos_m.le) (hll_pos m).le) hprod hκ
  have hasymp (n : ℕ) : example1Seq κ 16 n ≤ (slSubtleEig κ n).re ∧
      (slSubtleEig κ n).re ≤ 20 ^ κ * example1Seq κ 16 n := by
    rw [hre n, example1Seq_def]
    have hx_pos_n : 0 < slShiftedEig n := by linarith [hx_ge n]
    have hl_pos_n : 0 < Real.log (slShiftedEig n) := (Real.exp_pos 1).trans (hl_gt n)
    have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hq_exp : Real.exp (Real.exp 1) < (n + 1 : ℝ) + 16 :=
      lt_of_lt_of_le exp_exp_one_lt_sixteen (by linarith)
    have h1_lo : (n + 1 : ℝ) ≤ (slShiftedEig n) ^ (1 / 2 : ℝ) := by
      rw [slShiftedEig, sturmLiouvilleEig_def, ← Real.sqrt_eq_rpow]
      exact Real.le_sqrt_of_sq_le (by linarith)
    have h1_hi : (slShiftedEig n) ^ (1 / 2 : ℝ) ≤ 5 * (n + 1 : ℝ) := by
      rw [slShiftedEig, sturmLiouvilleEig_def, ← Real.sqrt_eq_rpow]
      exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    have hq_le_x : (n + 1 : ℝ) + 16 ≤ slShiftedEig n := by
      rw [slShiftedEig, sturmLiouvilleEig_def]; nlinarith
    have hx_le_sq : slShiftedEig n ≤ ((n + 1 : ℝ) + 16) ^ 2 := by
      rw [slShiftedEig, sturmLiouvilleEig_def]; nlinarith
    have h2_lo : Real.log ((n + 1 : ℝ) + 16) ≤ Real.log (slShiftedEig n) :=
      Real.log_le_log (by linarith) hq_le_x
    have hlq_gt_e : Real.exp 1 < Real.log ((n + 1 : ℝ) + 16) := by
      rw [← Real.log_exp (Real.exp 1)]; exact Real.log_lt_log (Real.exp_pos _) hq_exp
    have hlq_pos : 0 < Real.log ((n + 1 : ℝ) + 16) := (Real.exp_pos 1).trans hlq_gt_e
    have h2_hi : Real.log (slShiftedEig n) ≤ 2 * Real.log ((n + 1 : ℝ) + 16) := by
      calc Real.log (slShiftedEig n)
          ≤ Real.log (((n + 1 : ℝ) + 16) ^ 2) := Real.log_le_log (by linarith [hx_ge n]) hx_le_sq
        _ = 2 * Real.log ((n + 1 : ℝ) + 16) := Real.log_pow _ 2
    have h3_lo : Real.log (Real.log ((n + 1 : ℝ) + 16)) ≤
        Real.log (Real.log (slShiftedEig n)) :=
      Real.log_le_log hlq_pos h2_lo
    have hllq_gt1 : 1 < Real.log (Real.log ((n + 1 : ℝ) + 16)) := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ < Real.log (Real.log ((n + 1 : ℝ) + 16)) := Real.log_lt_log (Real.exp_pos 1) hlq_gt_e
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log zero_lt_two (by linarith [Real.exp_one_gt_d9])
    have h3_hi : Real.log (Real.log (slShiftedEig n)) ≤
        2 * Real.log (Real.log ((n + 1 : ℝ) + 16)) := by
      calc Real.log (Real.log (slShiftedEig n))
          ≤ Real.log (2 * Real.log ((n + 1 : ℝ) + 16)) :=
            Real.log_le_log ((Real.exp_pos 1).trans (hl_gt n)) h2_hi
        _ = Real.log 2 + Real.log (Real.log ((n + 1 : ℝ) + 16)) :=
            Real.log_mul two_ne_zero hlq_pos.ne'
        _ ≤ 2 * Real.log (Real.log ((n + 1 : ℝ) + 16)) := by linarith
    have hbase_lo_nn : 0 ≤ (n + 1 : ℝ) * Real.log ((n + 1 : ℝ) + 16) *
        Real.log (Real.log ((n + 1 : ℝ) + 16)) :=
      mul_nonneg (mul_nonneg (by positivity) hlq_pos.le) (by linarith)
    have hbase_lo : (n + 1 : ℝ) * Real.log ((n + 1 : ℝ) + 16) *
        Real.log (Real.log ((n + 1 : ℝ) + 16)) ≤
        (slShiftedEig n) ^ (1 / 2 : ℝ) * Real.log (slShiftedEig n) *
          Real.log (Real.log (slShiftedEig n)) :=
      mul_le_mul (mul_le_mul h1_lo h2_lo hlq_pos.le (Real.rpow_nonneg hx_pos_n.le _))
        h3_lo (by linarith) (mul_nonneg (Real.rpow_nonneg hx_pos_n.le _) hl_pos_n.le)
    have hbase_hi : (slShiftedEig n) ^ (1 / 2 : ℝ) * Real.log (slShiftedEig n) *
        Real.log (Real.log (slShiftedEig n)) ≤
        20 * ((n + 1 : ℝ) * Real.log ((n + 1 : ℝ) + 16) *
          Real.log (Real.log ((n + 1 : ℝ) + 16))) := by
      have hm := mul_le_mul (mul_le_mul h1_hi h2_hi (Real.exp_pos 1 |>.trans (hl_gt n) |>.le)
        (by positivity)) h3_hi (hll_pos n).le (by positivity)
      exact hm.trans_eq (by ring)
    refine ⟨Real.rpow_le_rpow hbase_lo_nn hbase_lo hκ.le, ?_⟩
    exact (Real.rpow_le_rpow
      (mul_nonneg (mul_nonneg (Real.rpow_nonneg hx_pos_n.le _) hl_pos_n.le) (hll_pos n).le)
      hbase_hi hκ.le).trans_eq (Real.mul_rpow (by norm_num) hbase_lo_nn)
  have hnorm_eq (n : ℕ) : ‖slSubtleEig κ n‖ = (slSubtleEig κ n).re := by
    rw [slSubtleEig_eq_ofReal n, Complex.norm_real, Real.norm_of_nonneg, Complex.ofReal_re]
    simpa [slSubtleEig_eq_ofReal n] using (hpos n).le
  have htend : Tendsto (fun n : ℕ ↦ ‖slSubtleEig κ n‖) atTop atTop := by
    simp_rw [hnorm_eq]
    refine tendsto_atTop_mono (fun n ↦ (hasymp n).1) ?_
    refine tendsto_atTop_mono (fun n ↦ ?_) ((tendsto_rpow_atTop hκ).comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
    have hq_exp : Real.exp (Real.exp 1) < (n + 1 : ℝ) + 16 :=
      lt_of_lt_of_le exp_exp_one_lt_sixteen (by
        linarith [show (1 : ℝ) ≤ (n + 1 : ℝ) from by exact_mod_cast Nat.succ_pos n])
    have hlq : 1 < Real.log ((n + 1 : ℝ) + 16) := by
      calc (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
        _ = Real.log (Real.exp (Real.exp 1)) := (Real.log_exp _).symm
        _ < Real.log ((n + 1 : ℝ) + 16) := Real.log_lt_log (Real.exp_pos _) hq_exp
    have hllq : 1 ≤ Real.log (Real.log ((n + 1 : ℝ) + 16)) := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (Real.log ((n + 1 : ℝ) + 16)) :=
            (Real.log_lt_log (Real.exp_pos 1) (by
              calc Real.exp 1 = Real.log (Real.exp (Real.exp 1)) := (Real.log_exp _).symm
                _ < Real.log ((n + 1 : ℝ) + 16) := Real.log_lt_log (Real.exp_pos _) hq_exp)).le
    have hbase : (n + 1 : ℝ) ≤ (n + 1 : ℝ) * Real.log ((n + 1 : ℝ) + 16) *
        Real.log (Real.log ((n + 1 : ℝ) + 16)) :=
      (le_mul_of_one_le_right (by positivity) hlq.le).trans
        (le_mul_of_one_le_right (by positivity) hllq)
    rw [example1Seq_def]
    exact Real.rpow_le_rpow (by positivity) hbase hκ.le
  exact ⟨hpos, hsec, hstrict, htend, hasymp⟩

/-- Compact embedding for the subtle symbol `φ(L₁₆)` of `-u'' + 16 u` (`0 < κ`). -/
noncomputable def slSubtleEmbed (κ : ℝ) (hκ : 0 < κ) : H_SL →L[ℂ] H_SL :=
  dirichletSinBasis.repr.symm.toLinearIsometry.toContinuousLinearMap ∘L
    diagWeightOp (slSubtleEig κ) (slSubtleEig_props hκ).2.2.2.1 ∘L
    dirichletSinBasis.repr.toLinearIsometry.toContinuousLinearMap

private theorem slSubtleEmbed_mem (κ : ℝ) (hκ : 0 < κ) (f : M_SL) :
    slSubtleEmbed κ hκ f.1 ∈ M_SL := by
  have hmem : slSubtleEmbed κ hκ f.1 ∈ Submodule.span ℂ (Set.range dirichletSinBasis) := by
    rw [sl_mem_span_range_basis_iff_finSupp]
    have hf_fin := (sl_mem_span_range_basis_iff_finSupp dirichletSinBasis f.1).mp
      ((SetLike.ext_iff.mp M_SL_eq_span_basis f.1).mp f.2)
    rw [mem_finSuppSubmodule_iff] at hf_fin ⊢
    refine hf_fin.subset fun k hk ↦ ?_
    simp only [Function.mem_support, ne_eq] at hk ⊢
    intro hfk; apply hk
    rw [slSubtleEmbed]; simp [diagWeightOp_apply, hfk]
  exact (SetLike.ext_iff.mp M_SL_eq_span_basis _).mpr hmem

private theorem sl_mem_finSupp (f : M_SL) :
    dirichletSinBasis.repr f.1 ∈ finSuppSubmodule :=
  (sl_mem_span_range_basis_iff_finSupp dirichletSinBasis f.1).mp
    ((SetLike.ext_iff.mp M_SL_eq_span_basis f.1).mp f.2)

/-- Functional-calculus operator $\varphi(-u'' + 16 u)$ acting on `M_SL →ₗ[ℂ] H_SL`. -/
noncomputable def slSubtleFormOp (κ : ℝ) (_hκ : 0 < κ) : M_SL →ₗ[ℂ] H_SL where
  toFun f := dirichletSinBasis.repr.symm
    (diagWeightedOp (slSubtleEig κ) ⟨dirichletSinBasis.repr f.1, sl_mem_finSupp f⟩)
  map_add' f g := by
    rw [← map_add]; congr 1
    have hsub : (⟨dirichletSinBasis.repr (f + g).1, sl_mem_finSupp (f + g)⟩ : finSuppSubmodule) =
        ⟨dirichletSinBasis.repr f.1, sl_mem_finSupp f⟩ +
          ⟨dirichletSinBasis.repr g.1, sl_mem_finSupp g⟩ := Subtype.ext (map_add _ f.1 g.1)
    rw [hsub, map_add]
  map_smul' c f := by
    simp only [RingHom.id_apply, ← map_smul]; congr 1
    have hsub : (⟨dirichletSinBasis.repr (c • f).1, sl_mem_finSupp (c • f)⟩ : finSuppSubmodule) =
        c • ⟨dirichletSinBasis.repr f.1, sl_mem_finSupp f⟩ := Subtype.ext (map_smul _ c f.1)
    rw [hsub, map_smul]

/-- `(H1)` and `(H2)` for the subtle operator $\varphi(-u'' + 16 u)$ on `L²(0, π)`. -/
theorem slSubtle_satisfies_H1_H2 {κ : ℝ} (hκ : 0 < κ) :
    IsCompactEmbedding (slSubtleEmbed κ hκ) ∧
      SatisfiesH2 (slSubtleEmbed κ hκ) (slSubtleFormOp κ hκ) 1 (Real.cos 0) := by
  have hp := slSubtleEig_props hκ
  have hpos_norm : ∀ n, 0 < ‖slSubtleEig κ n‖ := fun n ↦
    lt_of_lt_of_le (hp.1 n) ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  refine ⟨sl_isCompactEmbedding_conj dirichletSinBasis hpos_norm hp.2.2.2.1,
    sl_satisfiesH2_of_repr_diag dirichletSinBasis le_rfl Real.pi_div_two_pos hp.2.1 hpos_norm
      hp.2.2.2.1 rfl M_SL_eq_span_basis (slSubtleFormOp κ hκ) fun f ↦ ?_⟩
  change dirichletSinBasis.repr (dirichletSinBasis.repr.symm _) = _
  rw [dirichletSinBasis.repr.apply_symm_apply]

/-- **Connected 1D Dirichlet Sturm–Liouville Theorem 3 (`main.tex` lines 660–671 & `\label{T3}`)**:
for every $0 < \kappa < 1$ such that $\alpha = 1/\kappa \notin \mathbb{N}$, the shifted Dirichlet
Sturm–Liouville operator $L_{16} u = -u'' + 16 u$ satisfies $L_{16} e_n = \lambda_n e_n$ with
$\lambda_n = (n + 1)^2 + 16 > e^e$, and the form-theoretic inverse $B_{\mathrm{SL}} =
R_{\varphi(L_{16})}$ of $\varphi(L_{16})$ on $L^2(0, \pi)$ satisfies `(H1)`/`(H2)`, is compact
and $0$-sectorial, has exact singular values $\varphi(\lambda_n)^{-1}$, belongs to
$\mathfrak{S}^\star_{1/\kappa}$, obeys the logarithmic-power condition of Theorem 3, and admits an
Abel–Lidskii `(S1)` basis expansion with power-type eigenvalue clustering gaps. -/
theorem sturmLiouville_subtle_theorem3 {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hα_nonint : ∀ k : ℕ, 1 / κ ≠ (k : ℝ)) :
    let hH2 := (slSubtle_satisfies_H1_H2 hκ0).2
    let B_SL := sectorialFormInv (slSubtleEmbed κ hκ0) dense_M_SL (slSubtleFormOp κ hκ0) hH2
    (∀ (n : ℕ) (hn : dirichletSinBasis n ∈ M_SL),
      sturmLiouvilleRawOp 16 ⟨dirichletSinBasis n, hn⟩ =
        (slShiftedEig n : ℂ) • dirichletSinBasis n) ∧
    IsCompactOperator B_SL ∧
    IsSectorialCLM B_SL 0 ∧
    (∀ n : ℕ, (B_SL.singularValue n : ℝ) = ((slSubtleEig κ n).re)⁻¹) ∧
    MemSchattenStar (1 / κ) B_SL ∧
    ((fun m : ℕ ↦ logPowDeriv (1 / (1 / κ)) (B_SL.singularValue m : ℝ)⁻¹) =o[atTop]
      (fun m : ℕ ↦ (m + 1 : ℝ) ^ (-1 / (1 / κ)))) ∧
    ∃ ev : ℕ → ℂ, ∃ N : ℕ → ℕ, ∃ K : ℝ, 0 < K ∧
      IsEigenvalueEnum B_SL ev ∧ SatisfiesS1 B_SL 0 (1 / κ) ev N ∧
      (∀ ν : ℕ, K * ‖ev (N (ν + 1) - 1)‖ ^ (1 / κ - 1) ≤
        ‖ev (N (ν + 1))‖⁻¹ - ‖ev (N (ν + 1) - 1)‖⁻¹) ∧
      (∀ ν q : ℕ, N ν < q → q < N (ν + 1) →
        ‖ev q‖⁻¹ - ‖ev (q - 1)‖⁻¹ ≤ K * ‖ev (q - 1)‖ ^ (1 / κ - 1)) := by
  intro hH2 B_SL
  have hp := slSubtleEig_props hκ0
  have hpos_norm : ∀ n, 0 < ‖slSubtleEig κ n‖ := fun n ↦
    lt_of_lt_of_le (hp.1 n) ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have hc_pos : ∀ n : ℕ, 0 ≤ ((slSubtleEig κ n).re)⁻¹ := fun n ↦ inv_nonneg.mpr (hp.1 n).le
  let c : ℕ → ℝ≥0 := fun n ↦ ⟨((slSubtleEig κ n).re)⁻¹, hc_pos n⟩
  have hc_anti : Antitone c := fun m n hmn ↦ NNReal.coe_le_coe.mp <|
    inv_anti₀ (hp.1 m) (hp.2.2.1.monotone hmn)
  let D : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
    lp.diagonalCLM (p := 2) (lp.ofAntitone ℂ hc_anti)
  have hι_b : ∀ n : ℕ, slSubtleEmbed κ hκ0 (dirichletSinBasis n) =
      ((‖slSubtleEig κ n‖ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) • dirichletSinBasis n := fun n ↦ by
    change dirichletSinBasis.repr.symm
      (diagWeightOp (slSubtleEig κ) hp.2.2.2.1 (dirichletSinBasis.repr (dirichletSinBasis n))) = _
    rw [dirichletSinBasis.repr_self]
    have hdiag : diagWeightOp (slSubtleEig κ) hp.2.2.2.1 (lp.single (2 : ℝ≥0∞) n (1 : ℂ)) =
        ((‖slSubtleEig κ n‖ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) • lp.single (2 : ℝ≥0∞) n (1 : ℂ) := by
      ext k; simp only [diagWeightOp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        lp.single_apply]
      by_cases hkn : k = n <;> simp [hkn]
    rw [hdiag, map_smul, dirichletSinBasis.repr_symm_single]
  have hL_b : ∀ (n : ℕ) (hn : dirichletSinBasis n ∈ M_SL),
      slSubtleFormOp κ hκ0 ⟨dirichletSinBasis n, hn⟩ =
        (slSubtleEig κ n * ((‖slSubtleEig κ n‖ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) •
          dirichletSinBasis n := fun n hn ↦ by
    let b₀ : finSuppSubmodule := ⟨dirichletSinBasis.repr (dirichletSinBasis n),
      (sl_mem_span_range_basis_iff_finSupp dirichletSinBasis _).mp
        ((SetLike.ext_iff.mp M_SL_eq_span_basis _).mp hn)⟩
    change dirichletSinBasis.repr.symm (diagWeightedOp (slSubtleEig κ) b₀) = _
    have hdiag : diagWeightedOp (slSubtleEig κ) b₀ =
        (slSubtleEig κ n * ((‖slSubtleEig κ n‖ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) •
          lp.single (2 : ℝ≥0∞) n (1 : ℂ) := by
      ext k
      let s₀ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single (2 : ℝ≥0∞) n (1 : ℂ)
      have hb0 : b₀.1 = s₀ := dirichletSinBasis.repr_self n
      have hb0k : b₀.1 k = s₀ k := by rw [hb0]
      rw [diagWeightedOp_apply (slSubtleEig κ) hp.2.2.2.1, diagWeightOp_apply, hb0k,
        lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      change _ = _ * s₀ k
      simp only [s₀, lp.single_apply]
      by_cases hkn : k = n <;> simp [hkn]
    rw [hdiag, map_smul, dirichletSinBasis.repr_symm_single]
  have hc_app (j : ℕ) : (lp.ofAntitone ℂ hc_anti) j = ((c j : ℝ) : ℂ) :=
    lp.ofAntitone_apply ℂ hc_anti j
  have hc_val (j : ℕ) : (c j : ℝ) = ((slSubtleEig κ j).re)⁻¹ := rfl
  have hD_b : ∀ m : ℕ, D (lp.single (2 : ℝ≥0∞) m (1 : ℂ)) =
      (slSubtleEig κ m)⁻¹ • lp.single (2 : ℝ≥0∞) m (1 : ℂ) := fun m ↦ by
    ext k
    rw [lp.diagonalCLM_apply, hc_app, hc_val, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, lp.single_apply]
    have hinv_c : (slSubtleEig κ m)⁻¹ = ((((slSubtleEig κ m).re)⁻¹ : ℝ) : ℂ) := by
      rw [slSubtleEig_eq_ofReal m, Complex.ofReal_re, Complex.ofReal_inv]
    rw [hinv_c]
    by_cases hkm : k = m <;> simp [hkm]
  have hB_eq : B_SL =
      dirichletSinBasis.repr.symm.toLinearIsometry.toContinuousLinearMap ∘L D ∘L
        dirichletSinBasis.repr.toLinearIsometry.toContinuousLinearMap :=
    sl_sectorialFormInv_diag_conj dirichletSinBasis M_SL_eq_span_basis dense_M_SL hH2
      hι_b hL_b hpos_norm D hD_b
  have hB_sv : ∀ n : ℕ, (B_SL.singularValue n : ℝ) = ((slSubtleEig κ n).re)⁻¹ := fun n ↦ by
    rw [hB_eq, ContinuousLinearMap.singularValue_comp_linearIsometryEquiv D
      dirichletSinBasis.repr dirichletSinBasis.repr.symm,
      lp.singularValue_diagonalCLM_ofAntitone hc_anti n]
    rfl
  have hB_comp : IsCompactOperator B_SL :=
    isCompactOperator_sectorialFormInv (slSubtle_satisfies_H1_H2 hκ0).1 dense_M_SL hH2
  have hB_sec : IsSectorialCLM B_SL 0 := by
    refine isSectorialCLM_iff.mpr ⟨le_rfl, Real.pi_div_two_pos, fun z hz ↦ ?_⟩
    obtain ⟨f, -, rfl⟩ := ContinuousLinearMap.mem_numericalRange_iff.mp hz
    rw [hB_eq]
    change ⟪f, dirichletSinBasis.repr.symm (D (dirichletSinBasis.repr f))⟫_ℂ ∈
      Complex.closedSector 0
    let x := dirichletSinBasis.repr f
    have hinner : ⟪f, dirichletSinBasis.repr.symm (D x)⟫_ℂ = ⟪x, D x⟫_ℂ := by
      rw [← dirichletSinBasis.repr.inner_map_map, dirichletSinBasis.repr.apply_symm_apply]
    rw [hinner, lp.inner_eq_tsum, Complex.closedSector_zero_eq]
    have hterm (n : ℕ) : ⟪x n, (D x) n⟫_ℂ = (((c n : ℝ) * ‖x n‖ ^ 2 : ℝ) : ℂ) := by
      rw [lp.diagonalCLM_apply, hc_app, RCLike.inner_apply', mul_comm (starRingEnd ℂ (x n)),
        mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_mul]
    have hsum_r : Summable (fun n : ℕ ↦ (c n : ℝ) * ‖x n‖ ^ 2) := by
      refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (c n).coe_nonneg (sq_nonneg _))
        (fun n ↦ mul_le_mul_of_nonneg_right (hc_anti (Nat.zero_le n)) (sq_nonneg _)) ?_
      have hx2 : Summable (fun n : ℕ ↦ ‖x n‖ ^ 2) := by
        simpa [Real.rpow_two] using
          (lp.memℓp x).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      exact hx2.mul_left (c 0 : ℝ)
    have hts : (∑' n : ℕ, ⟪x n, (D x) n⟫_ℂ) = ((∑' n : ℕ, (c n : ℝ) * ‖x n‖ ^ 2 : ℝ) : ℂ) := by
      simp_rw [hterm]
      exact (Complex.ofRealCLM.map_tsum hsum_r).symm
    rw [hts]
    change 0 ≤ ((∑' n : ℕ, (c n : ℝ) * ‖x n‖ ^ 2 : ℝ) : ℂ).re ∧
      ((∑' n : ℕ, (c n : ℝ) * ‖x n‖ ^ 2 : ℝ) : ℂ).im = 0
    rw [Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨tsum_nonneg fun n ↦ mul_nonneg (c n).coe_nonneg (sq_nonneg _), rfl⟩
  have hD_sch : MemSchattenStar (1 / κ) D := by
    have hq_exp : Real.exp (Real.exp 1) - 1 < (16 : ℝ) := by
      linarith [exp_exp_one_lt_sixteen]
    have hpow_eq (p : ℝ) : (fun n : ℕ ↦ (c n : ℝ) ^ p) =
        fun n : ℕ ↦ ((slSubtleEig κ n).re) ^ (-p) := funext fun n ↦ by
      change (((slSubtleEig κ n).re)⁻¹) ^ p = _
      rw [Real.inv_rpow (hp.1 n).le, Real.rpow_neg (hp.1 n).le]
    refine memSchattenStar_iff.mpr ⟨by positivity, fun ε hε ↦ ?_, ?_⟩
    · rw [lp.memSchatten_diagonalCLM_ofAntitone_iff hc_anti, hpow_eq]
      refine ⟨by positivity, Summable.of_nonneg_of_le
        (fun n ↦ Real.rpow_nonneg (hp.1 n).le _) (fun n ↦ ?_)
        (summable_example1Seq_rpow_neg_add hκ0 hq_exp hε)⟩
      exact Real.rpow_le_rpow_of_nonpos (example1Seq_pos hκ0 hq_exp n)
        (hp.2.2.2.2 n).1 (neg_nonpos.mpr (by positivity))
    · rw [lp.memSchatten_diagonalCLM_ofAntitone_iff hc_anti, hpow_eq]
      rintro ⟨_, hsum⟩
      have hcomp_s : Summable (fun n : ℕ ↦ (example1Seq κ 16 n) ^ (-(1 / κ))) := by
        have hconst : (0 : ℝ) < (20 ^ κ) ^ (1 / κ) := by positivity
        refine (hsum.mul_left ((20 ^ κ) ^ (1 / κ))).of_nonneg_of_le
          (fun n ↦ Real.rpow_nonneg (example1Seq_pos hκ0 hq_exp n).le _) fun n ↦ ?_
        have hle := Real.rpow_le_rpow_of_nonpos (hp.1 n) (hp.2.2.2.2 n).2
          (neg_nonpos.mpr (one_div_nonneg.mpr hκ0.le) : -(1 / κ) ≤ 0)
        rw [Real.mul_rpow (by positivity) (example1Seq_pos hκ0 hq_exp n).le] at hle
        have hmul := mul_le_mul_of_nonneg_left hle hconst.le
        rwa [← mul_assoc, ← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero,
          one_mul] at hmul
      exact not_summable_example1Seq_rpow_neg hκ0 hq_exp hcomp_s
  have hB_sch : MemSchattenStar (1 / κ) B_SL := by
    have hsv_eq : ∀ p : ℝ, (B_SL.MemSchatten p ↔ D.MemSchatten p) := fun p ↦ by
      rw [ContinuousLinearMap.memSchatten_iff, ContinuousLinearMap.memSchatten_iff]
      simp_rw [hB_eq, ContinuousLinearMap.singularValue_comp_linearIsometryEquiv D
        dirichletSinBasis.repr dirichletSinBasis.repr.symm]
    refine memSchattenStar_iff.mpr ⟨(memSchattenStar_iff.mp hD_sch).1,
      fun ε hε ↦ (hsv_eq _).mpr ((memSchattenStar_iff.mp hD_sch).2.1 ε hε),
      fun h ↦ (memSchattenStar_iff.mp hD_sch).2.2 ((hsv_eq _).mp h)⟩
  have hlog : (fun m : ℕ ↦ logPowDeriv (1 / (1 / κ)) (B_SL.singularValue m : ℝ)⁻¹) =o[atTop]
      (fun m : ℕ ↦ (m + 1 : ℝ) ^ (-1 / (1 / κ))) := by
    simp_rw [one_div_one_div, neg_div, one_div_one_div, hB_sv, inv_inv]
    refine logPowDeriv_isLittleO_of_asymp hκ0 (by norm_num : (0 : ℝ) ≤ 16)
      zero_lt_one (by positivity : (0 : ℝ) < 20 ^ κ)
      (Eventually.of_forall fun n ↦ ?_)
    simpa only [one_mul, example1Seq_def] using hp.2.2.2.2 n
  have hθ_lt : (0 : ℝ) < Real.pi / (2 * (1 / κ)) := by positivity
  obtain ⟨ev, N, K, hK, hev, hS1, hgap, hclus⟩ := theorem3_abelLidskii_with_gaps hB_comp hB_sec
    (by positivity) hα_nonint hθ_lt hB_sch hlog
  exact ⟨fun n hn ↦ by simpa [slShiftedEig] using sturmLiouvilleRawOp_basis 16 n hn,
    hB_comp, hB_sec, hB_sv, hB_sch, hlog, ev, N, K, hK, hev, hS1, hgap, hclus⟩

/-- Concrete unparameterized instance of `sturmLiouville_subtle_theorem3` at `κ = 2 / 3`
(`α = 3 / 2 ∉ ℕ`). -/
theorem sturmLiouville_subtle_theorem3_concrete :
    let hκ : (0 : ℝ) < 2 / 3 := by norm_num
    let hH2 := (slSubtle_satisfies_H1_H2 hκ).2
    let B_SL := sectorialFormInv (slSubtleEmbed (2 / 3) hκ) dense_M_SL
      (slSubtleFormOp (2 / 3) hκ) hH2
    IsCompactOperator B_SL ∧ IsSectorialCLM B_SL 0 ∧ MemSchattenStar (3 / 2) B_SL ∧
      ∃ ev : ℕ → ℂ, ∃ N : ℕ → ℕ, ∃ K : ℝ, 0 < K ∧
        IsEigenvalueEnum B_SL ev ∧ SatisfiesS1 B_SL 0 (3 / 2) ev N := by
  have h := sturmLiouville_subtle_theorem3 (κ := 2 / 3) (by norm_num) (by norm_num) fun k hk ↦ by
    norm_num at hk; have h3 : (3 : ℝ) = 2 * (k : ℝ) := by linarith
    have hk_int : (3 : ℤ) = 2 * (k : ℤ) := by exact_mod_cast h3
    omega
  obtain ⟨-, hcomp, hsec, -, hsch, -, ev, N, K, hK, hev, hS1, -⟩ := h
  rw [show (1 : ℝ) / (2 / 3 : ℝ) = 3 / 2 by norm_num] at hsch hS1
  exact ⟨hcomp, hsec, hsch, ev, N, K, hK, hev, hS1⟩

end SturmLiouvilleFull

/-! ### 2. Additional Errata Counterexamples (`main.tex` lines 1117, 835, 837/1111) -/

section AdditionalErrata

private theorem lp2_norm_sq_eq_tsum' (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    ‖x‖ ^ 2 = ∑' n : ℕ, ‖x n‖ ^ 2 := by
  have hinner : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by
    simpa only [RCLike.re_to_complex] using
      (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) x).symm
  have hhas : HasSum (fun n : ℕ ↦ ‖x n‖ ^ 2) (⟪x, x⟫_ℂ).re :=
    (Complex.reCLM.hasSum (lp.hasSum_inner x x)).congr_fun fun n ↦ by
      rw [Complex.reCLM_apply]
      simpa only [RCLike.re_to_complex] using InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (x n)
  rw [← hinner, hhas.tsum_eq]

/-- **Erratum counterexample for `main.tex` line 1117 (`f ∈ R(B)`)**:
literal restriction of the polar-series angle condition `|arg⟪e_n, f⟫ - arg⟪g_n, f⟫| < θ` to
`f ∈ R(B)` (`main.tex` line 1117) fails to imply sectoriality even under every explicit
assumption of `Example 2` (`main.tex` lines 780--784, 1111--1118): compact operator
`B ∈ 𝔖^\star_{3/2}`, strictly positive antitone singular values
`s_n = ((n + 2) ln(n + 2))^{-2/3}` with `s_n = o((n + 1)^{-2/3})`, orthonormal eigenvectors
`e_n = u_{n+1}` of `|B|` (`B^* B e_n = s_n^2 e_n`), and `g_n = U e_n` for the unitary swap
`U` of coordinates `0` and `1` on `\ell^2(ℕ, ℂ)`. For every `f ∈ R(B)`, `⟪e_0, f⟫ = 0` and
`⟪e_n, f⟫ = ⟪g_n, f⟫` (`n ≥ 1`), so the range condition holds vacuously/`= 0 < π/4`, yet at
`f_0 = u_0 - u_1` one has `⟪f_0, B f_0⟫ = -s_0 < 0`, so `¬ IsSectorialCLM B (π/4)`
(`isSectorialCLM_of_polar_series_arg` repairs this by quantifying over all `f ∈ H`). -/
theorem erratum_L1117_polar_range_insufficient :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (e g : ℕ → H) (s : ℕ → ℝ) (B : H →L[ℂ] H) (U : H ≃ₗᵢ[ℂ] H) (ρ : ℝ),
      0 < ρ ∧ IsCompactOperator B ∧ MemSchattenStar ρ B ∧
      Orthonormal ℂ e ∧ Orthonormal ℂ g ∧ (∀ n : ℕ, g n = U (e n)) ∧
      (∀ n : ℕ, 0 < s n) ∧ Antitone s ∧ (∀ n : ℕ, (B.singularValue n : ℝ) = s n) ∧
      ((fun n : ℕ ↦ (B.singularValue n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n + 1 : ℝ) ^ (-1 / ρ))) ∧
      (∀ n : ℕ, B.adjoint (B (e n)) = (((s n) ^ 2 : ℝ) : ℂ) • e n) ∧
      (∀ f : H, HasSum (fun n : ℕ ↦ ((s n : ℂ) * ⟪e n, f⟫_ℂ) • g n) (B f)) ∧
      (∀ f ∈ Set.range B, ∀ n : ℕ, ⟪e n, f⟫_ℂ ≠ 0 → ⟪g n, f⟫_ℂ ≠ 0 →
        |(⟪e n, f⟫_ℂ).arg - (⟪g n, f⟫_ℂ).arg| < Real.pi / 4) ∧
      ¬ IsSectorialCLM B (Real.pi / 4) := by
  let H := lp (fun _ : ℕ ↦ ℂ) 2
  have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  let ρ : ℝ := 3 / 2
  have hρ : (0 : ℝ) < ρ := by norm_num
  let U : H ≃ₗᵢ[ℂ] H :=
    { toFun := fun x ↦ ⟨fun n ↦ x (Equiv.swap 0 1 n), memℓp_gen <|
        (Equiv.swap (0 : ℕ) 1).summable_iff.mpr ((memℓp_gen_iff hp2).mp x.2)⟩
      invFun := fun x ↦ ⟨fun n ↦ x (Equiv.swap 0 1 n), memℓp_gen <|
        (Equiv.swap (0 : ℕ) 1).summable_iff.mpr ((memℓp_gen_iff hp2).mp x.2)⟩
      left_inv := fun x ↦ lp.ext <| funext fun n ↦ by simp [Equiv.swap_apply_self]
      right_inv := fun x ↦ lp.ext <| funext fun n ↦ by simp [Equiv.swap_apply_self]
      map_add' := fun _ _ ↦ lp.ext rfl
      map_smul' := fun _ _ ↦ lp.ext rfl
      norm_map' := fun x ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        rw [lp2_norm_sq_eq_tsum', lp2_norm_sq_eq_tsum']
        exact (Equiv.swap (0 : ℕ) 1).tsum_eq (fun n ↦ ‖x n‖ ^ 2) }
  let srFun : H → ℕ → ℂ := fun x n ↦ match n with | 0 => 0 | k + 1 => x k
  have hsr_mem (x : H) : Memℓp (srFun x) 2 := memℓp_gen <|
    (summable_nat_add_iff (f := fun n ↦ ‖srFun x n‖ ^ (2 : ℝ≥0∞).toReal) 1).mp <| by
      simpa [srFun] using (memℓp_gen_iff hp2).mp x.2
  let S_R : H →ₗᵢ[ℂ] H :=
    { toFun := fun x ↦ ⟨srFun x, hsr_mem x⟩
      map_add' := fun x y ↦ lp.ext <| funext fun n ↦ by
        cases n with
        | zero => exact (add_zero (0 : ℂ)).symm
        | succ k => rfl
      map_smul' := fun c x ↦ lp.ext <| funext fun n ↦ by
        cases n with
        | zero => exact (smul_zero c).symm
        | succ k => rfl
      norm_map' := fun x ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        rw [lp2_norm_sq_eq_tsum', lp2_norm_sq_eq_tsum']
        change (∑' n : ℕ, ‖srFun x n‖ ^ 2) = ∑' n : ℕ, ‖x n‖ ^ 2
        have hs : Summable (fun n : ℕ ↦ ‖srFun x n‖ ^ 2) := by
          have h0 := (memℓp_gen_iff hp2).mp (hsr_mem x)
          simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h0
          exact h0
        rw [hs.tsum_eq_zero_add]
        simp [srFun] }
  have hsl_mem (x : H) : Memℓp (fun n ↦ x (n + 1)) 2 := memℓp_gen <|
    (summable_nat_add_iff (f := fun n ↦ ‖x n‖ ^ (2 : ℝ≥0∞).toReal) 1).mpr
      ((memℓp_gen_iff hp2).mp x.2)
  let S_L : H →L[ℂ] H := LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun n ↦ x (n + 1), hsl_mem x⟩
      map_add' := fun _ _ ↦ lp.ext rfl
      map_smul' := fun _ _ ↦ lp.ext rfl }
    1 fun x ↦ by
      rw [one_mul]; refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [lp2_norm_sq_eq_tsum', lp2_norm_sq_eq_tsum']
      have hs : Summable (fun n : ℕ ↦ ‖x n‖ ^ 2) := by
        have h0 := (memℓp_gen_iff hp2).mp x.2
        simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h0
        exact h0
      rw [hs.tsum_eq_zero_add]
      exact le_add_of_nonneg_left (sq_nonneg _)
  let D : H →L[ℂ] H := example2Op ρ
  let Uc : H →L[ℂ] H := U.toLinearIsometry.toContinuousLinearMap
  let Usc : H →L[ℂ] H := U.symm.toLinearIsometry.toContinuousLinearMap
  let B : H →L[ℂ] H := Uc ∘L S_R.toContinuousLinearMap ∘L D ∘L S_L
  let u : ℕ → H := fun n ↦ lp.single (2 : ℝ≥0∞) n (1 : ℂ)
  let e : ℕ → H := fun n ↦ u (n + 1)
  let g : ℕ → H := fun n ↦ U (e n)
  let s : ℕ → ℝ := fun n ↦ (example2SV ρ n : ℝ)
  have hu_coord (m j : ℕ) : (u m) j = if j = m then 1 else 0 := by
    simp [u, lp.single_apply, Pi.single_apply]
  have hu_orth : Orthonormal ℂ u := orthonormal_iff_ite.mpr fun m n ↦ by
    rw [lp.inner_eq_tsum, tsum_eq_single m (fun k hk ↦ by simp [hu_coord, hk])]
    simp [hu_coord]
  have he_orth : Orthonormal ℂ e := hu_orth.comp _ Nat.succ_injective
  have hg_orth : Orthonormal ℂ g := orthonormal_iff_ite.mpr fun m n ↦ by
    simpa [g, U.inner_map_map] using orthonormal_iff_ite.mp he_orth m n
  have hs_pos : ∀ n : ℕ, 0 < s n := fun n ↦ NNReal.coe_pos.mpr (example2SV_pos ρ n)
  have hs_anti : Antitone s := fun _ _ hmn ↦
    NNReal.coe_le_coe.mpr (example2SV_antitone hρ hmn)
  have hUSR_norm : ‖Uc ∘L S_R.toContinuousLinearMap‖₊ ≤ 1 :=
    ContinuousLinearMap.opNNNorm_le_bound _ (1 : ℝ≥0) fun x ↦ by
      change ‖U (S_R x)‖₊ ≤ (1 : ℝ≥0) * ‖x‖₊
      rw [one_mul, ← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm, U.norm_map, S_R.norm_map]
  have hSL_norm : ‖S_L‖₊ ≤ 1 := by
    rw [← NNReal.coe_le_coe]
    exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hSLU_norm : ‖S_L ∘L Usc‖₊ ≤ 1 :=
    ContinuousLinearMap.opNNNorm_le_bound _ (1 : ℝ≥0) fun x ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_mul, NNReal.coe_one, one_mul, coe_nnNorm,
        ContinuousLinearMap.comp_apply]
      have h1 : ‖S_L‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
      calc ‖S_L (Usc x)‖
          ≤ ‖S_L‖ * ‖Usc x‖ := S_L.le_opNorm _
        _ ≤ 1 * ‖x‖ := by
            rw [show ‖Usc x‖ = ‖x‖ from U.symm.norm_map x]
            exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ = ‖x‖ := one_mul _
  have hSR_norm : ‖S_R.toContinuousLinearMap‖₊ ≤ 1 :=
    ContinuousLinearMap.opNNNorm_le_bound _ (1 : ℝ≥0) fun x ↦ by
      rw [← NNReal.coe_le_coe]; simp
  have hD_eq : D = (S_L ∘L Usc) ∘L B ∘L S_R.toContinuousLinearMap := by
    refine ContinuousLinearMap.ext fun x ↦ lp.ext <| funext fun n ↦ ?_
    change D x n = (S_L (U.symm (U (S_R (D (S_L (S_R x))))))) n
    rw [U.symm_apply_apply]
    have hSLSR (y : H) : S_L (S_R y) = y := lp.ext <| funext fun k ↦ rfl
    rw [hSLSR, hSLSR]
  have hB_sv_nn (n : ℕ) : B.singularValue n = example2SV ρ n := by
    have hle1 : B.singularValue n ≤ D.singularValue n := by
      have h := ContinuousLinearMap.singularValue_comp_comp_le
        (Uc ∘L S_R.toContinuousLinearMap) D S_L n
      calc B.singularValue n
          ≤ ‖Uc ∘L S_R.toContinuousLinearMap‖₊ * D.singularValue n * ‖S_L‖₊ := h
        _ ≤ 1 * D.singularValue n * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right hUSR_norm zero_le) hSL_norm zero_le zero_le
        _ = D.singularValue n := by simp
    have hle2 : D.singularValue n ≤ B.singularValue n := by
      have h : ((S_L ∘L Usc).comp (B.comp S_R.toContinuousLinearMap)).singularValue n ≤
          ‖S_L ∘L Usc‖₊ * B.singularValue n * ‖S_R.toContinuousLinearMap‖₊ :=
        ContinuousLinearMap.singularValue_comp_comp_le
          (S_L ∘L Usc) B S_R.toContinuousLinearMap n
      rw [← hD_eq] at h
      calc D.singularValue n
          ≤ ‖S_L ∘L Usc‖₊ * B.singularValue n * ‖S_R.toContinuousLinearMap‖₊ := h
        _ ≤ 1 * B.singularValue n * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right hSLU_norm zero_le) hSR_norm zero_le zero_le
        _ = B.singularValue n := by simp
    exact (le_antisymm hle1 hle2).trans (example2Op_singularValue hρ n)
  have hB_sv (n : ℕ) : (B.singularValue n : ℝ) = s n := by rw [hB_sv_nn]
  obtain ⟨_, _, hD_sch, hD_o⟩ := example2Op_theorem2_cond hρ
  have hB_mem_iff (p : ℝ) : B.MemSchatten p ↔ D.MemSchatten p := by
    dsimp only [D]
    simp only [ContinuousLinearMap.memSchatten_iff, hB_sv_nn, example2Op_singularValue hρ]
  have hB_sch : MemSchattenStar ρ B := by
    rw [memSchattenStar_iff]
    rw [memSchattenStar_iff] at hD_sch
    exact ⟨hD_sch.1, fun ε hε ↦ (hB_mem_iff (ρ + ε)).mpr (hD_sch.2.1 ε hε),
      fun h ↦ hD_sch.2.2 ((hB_mem_iff ρ).mp h)⟩
  have hB_comp : IsCompactOperator B := hB_sch.isCompactOperator
  have hB_o : (fun n : ℕ ↦ (B.singularValue n : ℝ)) =o[atTop]
      (fun n : ℕ ↦ (n + 1 : ℝ) ^ (-1 / ρ)) := by
    refine hD_o.congr (fun n ↦ ?_) (fun _ ↦ rfl)
    rw [example2Op_singularValue hρ n, hB_sv_nn]
  have hu_inner (y : H) (k : ℕ) : ⟪u k, y⟫_ℂ = y k := by
    rw [lp.inner_eq_tsum, tsum_eq_single k (fun j hj ↦ by
      rw [RCLike.inner_apply', hu_coord k j]; simp [hj])]
    rw [RCLike.inner_apply', hu_coord k k]; simp
  have hD_apply (y : H) (k : ℕ) : D y k = (s k : ℂ) * y k := by
    dsimp only [D]
    rw [example2Op_of_pos hρ, lp.diagonalCLM_apply, lp.ofAntitone_apply]; rfl
  have hB_adj_e (n : ℕ) : B.adjoint (B (e n)) = (((s n) ^ 2 : ℝ) : ℂ) • e n := by
    refine ext_inner_left ℂ fun z ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    have hSLe : S_L (e n) = u n := lp.ext <| funext fun k ↦ by
      change (u (n + 1)) (k + 1) = u n k
      simp [hu_coord, Nat.add_right_cancel_iff]
    have hDu : D (u n) = (s n : ℂ) • u n := lp.ext <| funext fun k ↦ by
      rw [hD_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hu_coord]
      by_cases hkn : k = n <;> simp [hkn]
    have hSRu : S_R ((s n : ℂ) • u n) = (s n : ℂ) • e n := by
      rw [map_smul]; congr 1
      refine lp.ext <| funext fun k ↦ ?_
      cases k with
      | zero => simp [S_R, srFun, e, hu_coord]
      | succ k => simp [S_R, srFun, e, hu_coord]
    have hBe : B (e n) = U (S_R ((s n : ℂ) • u n)) := by
      change U (S_R (D (S_L (e n)))) = _
      rw [hSLe, hDu]
    rw [show B z = U (S_R (D (S_L z))) from rfl, hBe, U.inner_map_map, S_R.inner_map_map,
      inner_smul_right, ← inner_conj_symm (D (S_L z)) (u n), hu_inner, hD_apply,
      show S_L z n = z (n + 1) from rfl, map_mul, Complex.conj_ofReal, inner_smul_right,
      ← inner_conj_symm z (e n), hu_inner]
    push_cast; ring
  have hsum : ∀ f : H, HasSum (fun n : ℕ ↦ ((s n : ℂ) * ⟪e n, f⟫_ℂ) • g n) (B f) := fun f ↦ by
    let y : H := D (S_L f)
    have hy : HasSum (fun n : ℕ ↦ y n • u n) y := by
      refine (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ∞) y).congr_fun fun n ↦ ?_
      ext k
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hu_coord, lp.coeFn_single]
      by_cases hkn : k = n <;> simp [hkn]
    have hUSR := (Uc ∘L S_R.toContinuousLinearMap).hasSum hy
    refine hUSR.congr_fun fun n ↦ ?_
    have hSRu : S_R (u n) = e n := lp.ext <| funext fun k ↦ by
      cases k with
      | zero => simp [S_R, srFun, e, hu_coord]
      | succ k => simp [S_R, srFun, e, hu_coord]
    have hyn : y n = (s n : ℂ) * ⟪e n, f⟫_ℂ := by
      change D (S_L f) n = _
      rw [hD_apply, hu_inner]
      rfl
    change _ = U (S_R (y n • u n))
    rw [map_smul, map_smul, hSRu, hyn]
  have hrange : ∀ f ∈ Set.range B, ∀ n : ℕ, ⟪e n, f⟫_ℂ ≠ 0 → ⟪g n, f⟫_ℂ ≠ 0 →
      |(⟪e n, f⟫_ℂ).arg - (⟪g n, f⟫_ℂ).arg| < Real.pi / 4 := by
    rintro _ ⟨x, rfl⟩ n hen _
    cases n with
    | zero =>
      exfalso; apply hen
      rw [show e 0 = u 1 from rfl, hu_inner]
      change (U (S_R (D (S_L x)))) 1 = 0
      change (S_R (D (S_L x))) (Equiv.swap 0 1 1) = 0
      simp [S_R, srFun]
    | succ k =>
      have hge : g (k + 1) = e (k + 1) := by
        change U (u (k + 2)) = u (k + 2)
        refine lp.ext <| funext fun j ↦ ?_
        change u (k + 2) (Equiv.swap 0 1 j) = u (k + 2) j
        have hsw : Equiv.swap (0 : ℕ) 1 j = k + 2 ↔ j = k + 2 := by
          rcases eq_or_ne j 0 with rfl | hj0
          · simp
          · rcases eq_or_ne j 1 with rfl | hj1
            · simp
            · rw [Equiv.swap_apply_of_ne_of_ne hj0 hj1]
        simp [hu_coord, hsw]
      rw [hge, sub_self, abs_zero]
      exact div_pos Real.pi_pos (by norm_num)
  have hnot : ¬ IsSectorialCLM B (Real.pi / 4) := by
    intro hsec
    let f₀ : H := u 0 - u 1
    have hf₀_ne : f₀ ≠ 0 := fun h0 ↦ by
      have h := congrArg (fun z : H ↦ ⟪u 0, z⟫_ℂ) h0
      have h01 : ⟪u 0, u 1⟫_ℂ = 0 := by simpa using orthonormal_iff_ite.mp hu_orth 0 1
      have h00 : ⟪u 0, u 0⟫_ℂ = 1 := by simpa using orthonormal_iff_ite.mp hu_orth 0 0
      simp only [f₀, inner_sub_right, inner_zero_right, h00, h01] at h
      norm_num at h
    have hmem : ⟪f₀, B f₀⟫_ℂ ∈ Complex.closedSector (Real.pi / 4) := by
      rw [isSectorialCLM_iff] at hsec
      have hnorm_pos : 0 < ‖f₀‖ := norm_pos_iff.mpr hf₀_ne
      have hpos_r : (0 : ℝ) < ‖f₀‖ ^ 2 := sq_pos_of_pos hnorm_pos
      have hnr : ⟪((‖f₀‖⁻¹ : ℝ) : ℂ) • f₀, B (((‖f₀‖⁻¹ : ℝ) : ℂ) • f₀)⟫_ℂ ∈
          B.numericalRange :=
        ContinuousLinearMap.mem_numericalRange_iff.mpr
          ⟨((‖f₀‖⁻¹ : ℝ) : ℂ) • f₀, by
            rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
              inv_mul_cancel₀ hnorm_pos.ne'], rfl⟩
      have hz' := hsec.2.2 hnr
      have hsc : ⟪((‖f₀‖⁻¹ : ℝ) : ℂ) • f₀, B (((‖f₀‖⁻¹ : ℝ) : ℂ) • f₀)⟫_ℂ =
          (((‖f₀‖ ^ 2)⁻¹ : ℝ) : ℂ) * ⟪f₀, B f₀⟫_ℂ := by
        rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
          ← Complex.ofReal_mul, ← mul_inv, ← sq, Complex.ofReal_inv]
      rw [hsc] at hz'
      have h2 := (mem_closedSector_iff_tan (by positivity : 0 ≤ Real.pi / 4)
        (by linarith [Real.pi_pos])).mp hz'
      rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul] at h2
      have hre : 0 ≤ (⟪f₀, B f₀⟫_ℂ).re := nonneg_of_mul_nonneg_right h2.1 (inv_pos.mpr hpos_r)
      have him : |(⟪f₀, B f₀⟫_ℂ).im| ≤ Real.tan (Real.pi / 4) * (⟪f₀, B f₀⟫_ℂ).re := by
        have him2 := h2.2
        rw [abs_mul, abs_of_pos (inv_pos.mpr hpos_r)] at him2
        exact le_of_mul_le_mul_left (him2.trans_eq (by ring)) (inv_pos.mpr hpos_r)
      exact (mem_closedSector_iff_tan (by positivity : 0 ≤ Real.pi / 4)
        (by linarith [Real.pi_pos])).mpr ⟨hre, him⟩
    have hSLf0 : S_L f₀ = -u 0 := lp.ext <| funext fun k ↦ by
      cases k with
      | zero => simp [S_L, f₀, hu_coord]
      | succ k => simp [S_L, f₀, hu_coord]
    have hBf0 : B f₀ = (-(s 0 : ℂ)) • u 0 := by
      change U (S_R (D (S_L f₀))) = _
      rw [hSLf0, map_neg, show D (u 0) = (s 0 : ℂ) • u 0 from lp.ext <| funext fun k ↦ by
        rw [hD_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hu_coord]
        by_cases hk : k = 0 <;> simp [hk],
        map_neg, map_smul, map_neg, map_smul]
      rw [← neg_smul, show U (S_R (u 0)) = u 0 from lp.ext <| funext fun j ↦ by
        change (S_R (u 0)) (Equiv.swap 0 1 j) = u 0 j
        rcases eq_or_ne j 0 with rfl | hj0
        · simp [S_R, srFun, hu_coord]
        · rcases eq_or_ne j 1 with rfl | hj1
          · simp [S_R, srFun, hu_coord]
          · rw [Equiv.swap_apply_of_ne_of_ne hj0 hj1]
            cases j with
            | zero => exact absurd rfl hj0
            | succ m =>
              have hm : m ≠ 0 := by omega
              simp [S_R, srFun, hu_coord, hm]]
    have hval : ⟪f₀, B f₀⟫_ℂ = -(s 0 : ℂ) := by
      have hf0u0 : ⟪f₀, u 0⟫_ℂ = 1 := by
        rw [← inner_conj_symm f₀ (u 0), hu_inner]
        simp [f₀, hu_coord]
      rw [hBf0, inner_smul_right, hf0u0, mul_one]
    rw [hval] at hmem
    have hre := ((mem_closedSector_iff_tan (by positivity : 0 ≤ Real.pi / 4)
      (by linarith [Real.pi_pos])).mp hmem).1
    rw [Complex.neg_re, Complex.ofReal_re, neg_nonneg] at hre
    linarith [hs_pos 0]
  exact ⟨H, inferInstance, inferInstance, inferInstance, e, g, s, B, U, ρ,
    hρ, hB_comp, hB_sch, he_orth, hg_orth, fun _ ↦ rfl, hs_pos, hs_anti, hB_sv, hB_o,
    hB_adj_e, hsum, hrange, hnot⟩

/-- **Erratum counterexample for `main.tex` line 835 (`s_m⁻¹` vs `s_m`)**:
`main.tex` line 835 prints $s_m^{-1}(B) = o(m^{-1/\rho}) \implies$
$n(r)/r^\rho \to 0$, an inverted-exponent typo for $s_m(B) = o(m^{-1/\rho})$. For every
$\rho > 0$, `example2Op ρ` is compact, $0$-sectorial, in $\mathfrak{S}^\star_\rho$, satisfies
$s_m(B) = o((m+1)^{-1/\rho})$ and $n(r)/r^\rho \to 0$, while
`(s_m(B))⁻¹ =o[atTop] (m+1)^{-1/ρ}` is false because $s_m(B)^{-1} \to \infty$ whereas
$(m+1)^{-1/\rho} \to 0$. -/
theorem erratum_L835_singularValue_inv_typo {ρ : ℝ} (hρ : 0 < ρ) :
    IsCompactOperator (example2Op ρ) ∧ IsSectorialCLM (example2Op ρ) 0 ∧
      MemSchattenStar ρ (example2Op ρ) ∧
      ((fun m : ℕ ↦ ((example2Op ρ).singularValue m : ℝ)) =o[atTop]
        (fun m : ℕ ↦ (m + 1 : ℝ) ^ (-1 / ρ))) ∧
      Tendsto (fun r : ℝ ↦ countingFun (example2Op ρ) r / r ^ ρ) atTop (𝓝 0) ∧
      ¬ ((fun m : ℕ ↦ ((example2Op ρ).singularValue m : ℝ)⁻¹) =o[atTop]
        (fun m : ℕ ↦ (m + 1 : ℝ) ^ (-1 / ρ))) := by
  obtain ⟨hcomp, hsec, hsch, ho⟩ := example2Op_theorem2_cond hρ
  have hcnt := countingFun_div_rpow_tendsto_zero_of_isLittleO hcomp hρ ho
  refine ⟨hcomp, hsec, hsch, ho, hcnt, fun hinv ↦ ?_⟩
  obtain ⟨M₀, hM₀⟩ := ((Asymptotics.isLittleO_iff.mp hinv) one_pos).exists_forall_of_atTop
  have h0_pos : 0 < ((example2Op ρ).singularValue 0 : ℝ) := by
    rw [example2Op_singularValue hρ 0]; exact example2SV_pos ρ 0
  have hle_m : ∀ m ≥ M₀, ((example2Op ρ).singularValue m : ℝ)⁻¹ ≤
      (m + 1 : ℝ) ^ (-1 / ρ) := fun m hm ↦ by
    have h := hM₀ m hm
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (NNReal.coe_nonneg _)),
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), one_mul] at h
    exact h
  have hlim_rhs : Tendsto (fun m : ℕ ↦ (m + 1 : ℝ) ^ (-1 / ρ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (one_div_pos.mpr hρ)).comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))) |>.congr
      fun m ↦ by simp [neg_div]
  obtain ⟨M₁, hM₁⟩ := (hlim_rhs.eventually (gt_mem_nhds
    (inv_pos.mpr h0_pos))).exists_forall_of_atTop
  let m := max M₀ M₁
  have hm_ge : ((example2Op ρ).singularValue 0 : ℝ)⁻¹ ≤
      ((example2Op ρ).singularValue m : ℝ)⁻¹ :=
    inv_anti₀ (by rw [example2Op_singularValue hρ m]; exact example2SV_pos ρ m)
      ((example2Op ρ).antitone_singularValue (Nat.zero_le m))
  have hm_lt : ((example2Op ρ).singularValue m : ℝ)⁻¹ < ((example2Op ρ).singularValue 0 : ℝ)⁻¹ :=
    (hle_m m (le_max_left _ _)).trans_lt (hM₁ m (le_max_right _ _))
  linarith

/-- **Erratum note for `main.tex` lines 837 and 1111 (`m = 1` in `(m ln m)^{-1/ρ}`)**:
with 1-based indexing `m ∈ ℕ = {1, 2, ...}`, `(m ln m)^{-1/ρ}` has `1 * ln 1 = 0` at `m = 1`
(producing `0^{-1/ρ}`), whereas starting at `m = 2` (equivalently `(n + 2) ln (n + 2)` for
`n : ℕ`) yields strictly positive terms for all `n`. -/
theorem erratum_L837_one_log_one {ρ : ℝ} (hρ : 0 < ρ) :
    (1 : ℝ) * Real.log 1 = 0 ∧ -1 / ρ < 0 ∧
      ∀ n : ℕ, 0 < ((n + 2 : ℝ) * Real.log (n + 2 : ℝ)) ^ (-1 / ρ) := by
  refine ⟨by simp, div_neg_of_neg_of_pos (by norm_num) hρ, fun n ↦ Real.rpow_pos_of_pos ?_ _⟩
  have h2 : (1 : ℝ) < (n + 2 : ℝ) := by exact_mod_cast Nat.succ_lt_succ (Nat.succ_pos n)
  exact mul_pos (by positivity) (Real.log_pos h2)

end AdditionalErrata

end

end Papers.arxiv_2303_11627
