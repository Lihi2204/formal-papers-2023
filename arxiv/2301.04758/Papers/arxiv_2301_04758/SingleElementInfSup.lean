module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Olivier, Terry S. Haut, "High-Order
   Mixed Finite Element Variable Eddington Factor Methods", arXiv:2301.04758,
   https://arxiv.org/abs/2301.04758. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_04758.LocalDeRham

/-!
# Single-Element Inf-Sup and Spurious Mode Characterization on $[0, 1]^2$

This module formalizes the lowest-order single-element span and divergence nullspace
characterizations for $\mathrm{RT}_0, W_1, Y_0, Y_1$, the $W_1 \times Y_1$ checkerboard adjoint
nullspace $N(\mathbf{D}^T)$, and the $W_1 \times Y_0$ discrete inf-sup solvability, spurious
divergence modes $N_{\mathrm{spurious}}$, and direct-sum decomposition
$N(\mathbf{D}) = N(\nabla \cdot W_1) \oplus N_{\mathrm{spurious}}$ on $\hat{K} = [0, 1]^2$ from
Samuel Olivier and Terry S. Haut, *High-Order Mixed Finite Element Variable Eddington Factor
Methods* (`arXiv:2301.04758`).

## Main declarations

* **Lowest-order spans & divergence nullspaces**:
  `Papers.arxiv_2301_04758.refDG_zero_eq_span`, `Papers.arxiv_2301_04758.refDG_one_eq_span`,
  `Papers.arxiv_2301_04758.refRT_zero_eq_span`, `Papers.arxiv_2301_04758.refH1Vec_one_eq_span`,
  `Papers.arxiv_2301_04758.map_polyDiv_refRT_zero`,
  `Papers.arxiv_2301_04758.map_polyDiv_refH1Vec_one_eq_span`,
  `Papers.arxiv_2301_04758.refRT_zero_inf_ker_polyDiv_eq_span`,
  `Papers.arxiv_2301_04758.refH1Vec_one_inf_ker_polyDiv_eq_span`,
  `Papers.arxiv_2301_04758.refRT_zero_inf_ker_polyDiv_lt_refH1Vec_one_inf_ker_polyDiv`.
* **Case $W_1 \times Y_1$ (no spurious modes, singular $N(\mathbf{D}^T)$)**:
  `Papers.arxiv_2301_04758.divBilinForm_eq_zero_iff_polyDiv_eq_zero_of_mem_refH1Vec_one`,
  `Papers.arxiv_2301_04758.checkerboardPoly`,
  `Papers.arxiv_2301_04758.checkerboardPoly_mem_refDG_one`,
  `Papers.arxiv_2301_04758.checkerboardPoly_ne_zero`,
  `Papers.arxiv_2301_04758.adjoint_nullspace_refH1Vec_one_refDG_one`,
  `Papers.arxiv_2301_04758.exists_ne_zero_mem_refDG_one_divBilinForm_eq_zero`.
* **Case $W_1 \times Y_0$ (solvable, spurious modes, direct sum)**:
  `Papers.arxiv_2301_04758.infSup_refH1Vec_one_refDG_zero`,
  `Papers.arxiv_2301_04758.massOrtho_div_refH1Vec_one_refDG_zero_eq_span`,
  `Papers.arxiv_2301_04758.spuriousModesW1Y0`, `Papers.arxiv_2301_04758.discreteDivKerW1Y0`,
  `Papers.arxiv_2301_04758.spuriousModesW1Y0_le_discreteDivKerW1Y0`,
  `Papers.arxiv_2301_04758.polyDiv_ne_zero_of_mem_spuriousModesW1Y0`,
  `Papers.arxiv_2301_04758.disjoint_ker_polyDiv_spuriousModesW1Y0`,
  `Papers.arxiv_2301_04758.discreteDivKerW1Y0_eq_sup`,
  `Papers.arxiv_2301_04758.discreteDivKerW1Y0_ne_union`.

## Source correspondence

* `doc.tex` (`arXiv:2301.04758`):
  * Section 4.3 (, lines 418–425) and Appendix B.2
    (, lines 1798–1859): lowest-order spans, divergence images and
    nullspaces, $W_1 \times Y_1$ checkerboard adjoint nullspace, and $W_1 \times Y_0$ spurious
    modes and direct-sum decomposition.

## Formalization Notes

* Appendix B.2 (, line 1849, `arXiv:2301.04758`) writes
  $N(\mathbf{D}) = N(\nabla \cdot W_1) \cup N_{\mathrm{spurious}}$ with a literal set union
  rather than the direct sum $N(\nabla \cdot W_1) \oplus N_{\mathrm{spurious}}$. We prove the
  exact direct-sum decomposition (`disjoint_ker_polyDiv_spuriousModesW1Y0`,
  `discreteDivKerW1Y0_eq_sup`) and exhibit a counterexample to literal set union
  (`discreteDivKerW1Y0_ne_union`).
-/

@[expose] public section

namespace Papers.arxiv_2301_04758

open MvPolynomial

/-! ### 1. Lowest-Order Spans and Divergence Nullspaces on $[0, 1]^2$ -/

private noncomputable abbrev m00 : Fin 2 →₀ ℕ := 0
private noncomputable abbrev m10 : Fin 2 →₀ ℕ := Finsupp.single 0 1
private noncomputable abbrev m01 : Fin 2 →₀ ℕ := Finsupp.single 1 1
private noncomputable abbrev m11 : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1

private lemma eq_quad_of_mem_QSpace_one_one {f : MvPolynomial (Fin 2) ℝ} (hf : f ∈ QSpace 1 1) :
    f = f.coeff m00 • (1 : MvPolynomial (Fin 2) ℝ) + f.coeff m10 • X 0 +
      f.coeff m01 • X 1 + f.coeff m11 • (X 0 * X 1) := by
  have hsub : f.support ⊆ {m00, m10, m01, m11} := fun s hs ↦ by
    have h := mem_QSpace_iff.mp hf s hs; simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases (by omega : s 0 = 0 ∨ s 0 = 1) with h0 | h0 <;>
      rcases (by omega : s 1 = 0 ∨ s 1 = 1) with h1 | h1
    · left; ext i; fin_cases i <;> simp [m00, h0, h1]
    · right; right; left; ext i; fin_cases i <;> simp [m01, h0, h1]
    · right; left; ext i; fin_cases i <;> simp [m10, h0, h1]
    · right; right; right; ext i; fin_cases i <;> simp [m11, h0, h1]
  have h00_not : m00 ∉ ({m10, m01, m11} : Finset (Fin 2 →₀ ℕ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h ↦ by simpa [m00, m10] using DFunLike.congr_fun h 0,
      fun h ↦ by simpa [m00, m01] using DFunLike.congr_fun h 1,
      fun h ↦ by simpa [m00, m11] using DFunLike.congr_fun h 0⟩
  have h10_not : m10 ∉ ({m01, m11} : Finset (Fin 2 →₀ ℕ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h ↦ by simpa [m10, m01] using DFunLike.congr_fun h 0,
      fun h ↦ by simpa [m10, m11] using DFunLike.congr_fun h 1⟩
  have h01_ne : m01 ≠ m11 := fun h ↦ by simpa [m01, m11] using DFunLike.congr_fun h 0
  conv_lhs => rw [f.as_sum]
  rw [Finset.sum_subset hsub (fun s _ hs ↦ by rw [MvPolynomial.notMem_support_iff.mp hs, map_zero]),
    Finset.sum_insert h00_not, Finset.sum_insert h10_not, Finset.sum_pair h01_ne]
  have hm11 : MvPolynomial.monomial m11 (f.coeff m11) = f.coeff m11 • (X 0 * X 1) := by
    have hx : (X 0 * X 1 : MvPolynomial (Fin 2) ℝ) = MvPolynomial.monomial m11 1 := by
      rw [← pow_one (X 0), ← pow_one (X 1), X_pow_eq_monomial, X_pow_eq_monomial,
        monomial_mul_monomial, one_mul]
    rw [hx, smul_monomial, smul_eq_mul, mul_one]
  rw [monomial_zero', ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, pow_one, pow_one, hm11]
  simp only [smul_eq_C_mul, mul_one]; ring

private lemma eq_C_coeff_of_mem_QSpace_zero_zero {f : MvPolynomial (Fin 2) ℝ}
    (hf : f ∈ QSpace 0 0) : f = MvPolynomial.C (f.coeff m00) := by
  have h := eq_quad_of_mem_QSpace_one_one (QSpace_mono (Nat.zero_le 1) (Nat.zero_le 1) hf)
  rw [coeff_eq_zero_of_gt hf m10 (Or.inl (by simp)), coeff_eq_zero_of_gt hf m01 (Or.inr (by simp)),
    coeff_eq_zero_of_gt hf m11 (Or.inl (by simp))] at h
  simpa [smul_eq_C_mul] using h

private lemma eq_lin_X0_of_mem_QSpace_one_zero {f : MvPolynomial (Fin 2) ℝ}
    (hf : f ∈ QSpace 1 0) :
    f = f.coeff m00 • (1 : MvPolynomial (Fin 2) ℝ) + f.coeff m10 • X 0 := by
  have h := eq_quad_of_mem_QSpace_one_one (QSpace_mono le_rfl (Nat.zero_le 1) hf)
  rw [coeff_eq_zero_of_gt hf m01 (Or.inr (by simp)), coeff_eq_zero_of_gt hf m11 (Or.inr (by simp))]
    at h
  simpa using h

private lemma eq_lin_X1_of_mem_QSpace_zero_one {f : MvPolynomial (Fin 2) ℝ}
    (hf : f ∈ QSpace 0 1) :
    f = f.coeff m00 • (1 : MvPolynomial (Fin 2) ℝ) + f.coeff m01 • X 1 := by
  have h := eq_quad_of_mem_QSpace_one_one (QSpace_mono (Nat.zero_le 1) le_rfl hf)
  rw [coeff_eq_zero_of_gt hf m10 (Or.inl (by simp)), coeff_eq_zero_of_gt hf m11 (Or.inl (by simp))]
    at h
  simpa using h

private lemma one_mem_QSpace (m n : ℕ) : (1 : MvPolynomial (Fin 2) ℝ) ∈ QSpace m n := by
  simpa using X_pow_mul_X_pow_mem_QSpace_iff.mpr ⟨Nat.zero_le m, Nat.zero_le n⟩

private lemma X0_mem_QSpace {m n : ℕ} (hm : 1 ≤ m) : (X 0 : MvPolynomial (Fin 2) ℝ) ∈ QSpace m n :=
  by simpa using X_pow_mul_X_pow_mem_QSpace_iff.mpr ⟨hm, Nat.zero_le n⟩

private lemma X1_mem_QSpace {m n : ℕ} (hn : 1 ≤ n) : (X 1 : MvPolynomial (Fin 2) ℝ) ∈ QSpace m n :=
  by simpa using X_pow_mul_X_pow_mem_QSpace_iff.mpr ⟨Nat.zero_le m, hn⟩

private lemma X0_mul_X1_mem_QSpace {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (X 0 * X 1 : MvPolynomial (Fin 2) ℝ) ∈ QSpace m n := by
  simpa using X_pow_mul_X_pow_mem_QSpace_iff.mpr ⟨hm, hn⟩

/-- Explicit span characterization of the constant DG space `Y_0 = \mathrm{span}\{1\}`. -/
theorem refDG_zero_eq_span : refDG 0 = Submodule.span ℝ {(1 : MvPolynomial (Fin 2) ℝ)} := by
  refine le_antisymm (fun f hf ↦ ?_) (Submodule.span_le.mpr ?_)
  · rw [eq_C_coeff_of_mem_QSpace_zero_zero hf, Submodule.mem_span_singleton]
    exact ⟨f.coeff m00, by rw [smul_eq_C_mul, mul_one]⟩
  · rw [Set.singleton_subset_iff]; exact one_mem_QSpace 0 0

/-- Explicit span characterization of the bilinear DG space
`Y_1 = \mathrm{span}\{1, x, y, xy\}`. -/
theorem refDG_one_eq_span : refDG 1 = Submodule.span ℝ {1, X 0, X 1, X 0 * X 1} := by
  refine le_antisymm (fun f hf ↦ ?_) (Submodule.span_le.mpr ?_)
  · rw [eq_quad_of_mem_QSpace_one_one hf]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_ <;>
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · rintro g (rfl | rfl | rfl | rfl)
    exacts [one_mem_QSpace 1 1, X0_mem_QSpace le_rfl, X1_mem_QSpace le_rfl,
      X0_mul_X1_mem_QSpace le_rfl le_rfl]

/-- Explicit span characterization of the lowest-order Raviart–Thomas space
`\mathrm{RT}_0 = \mathrm{span}\{(1,0), (x,0), (0,1), (0,y)\}`. -/
theorem refRT_zero_eq_span :
    refRT 0 = Submodule.span ℝ {![1, 0], ![X 0, 0], ![0, 1], ![0, X 1]} := by
  refine le_antisymm (fun v hv ↦ ?_) (Submodule.span_le.mpr ?_)
  · rcases mem_refRT_iff.mp hv with ⟨hv0, hv1⟩
    have hv_eq : v = (v 0).coeff m00 • ![1, 0] + (v 0).coeff m10 • ![X 0, 0] +
        (v 1).coeff m00 • ![0, 1] + (v 1).coeff m01 • ![0, X 1] := funext fun i ↦ by
      fin_cases i
      · simpa using eq_lin_X0_of_mem_QSpace_one_zero hv0
      · simpa using eq_lin_X1_of_mem_QSpace_zero_one hv1
    rw [hv_eq]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_ <;>
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · rintro g (rfl | rfl | rfl | rfl)
    exacts [mem_refRT_iff.mpr ⟨one_mem_QSpace 1 0, Submodule.zero_mem _⟩,
      mem_refRT_iff.mpr ⟨X0_mem_QSpace le_rfl, Submodule.zero_mem _⟩,
      mem_refRT_iff.mpr ⟨Submodule.zero_mem _, one_mem_QSpace 0 1⟩,
      mem_refRT_iff.mpr ⟨Submodule.zero_mem _, X1_mem_QSpace le_rfl⟩]

/-- Explicit span characterization of the bilinear `H^1` vector space `W_1`. -/
theorem refH1Vec_one_eq_span :
    refH1Vec 1 = Submodule.span ℝ
      {![1, 0], ![X 0, 0], ![X 1, 0], ![X 0 * X 1, 0],
       ![0, 1], ![0, X 0], ![0, X 1], ![0, X 0 * X 1]} := by
  refine le_antisymm (fun v hv ↦ ?_) (Submodule.span_le.mpr ?_)
  · rcases mem_refH1Vec_iff.mp hv with ⟨hv0, hv1⟩
    have hv_eq : v =
        ((v 0).coeff m00 • ![1, 0] + (v 0).coeff m10 • ![X 0, 0] +
          (v 0).coeff m01 • ![X 1, 0] + (v 0).coeff m11 • ![X 0 * X 1, 0]) +
        ((v 1).coeff m00 • ![0, 1] + (v 1).coeff m10 • ![0, X 0] +
          (v 1).coeff m01 • ![0, X 1] + (v 1).coeff m11 • ![0, X 0 * X 1]) := funext fun i ↦ by
      fin_cases i
      · simpa using eq_quad_of_mem_QSpace_one_one hv0
      · simpa using eq_quad_of_mem_QSpace_one_one hv1
    rw [hv_eq]
    refine Submodule.add_mem _ ?_ ?_ <;>
      (refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_ <;>
        exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · rintro g (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [mem_refH1Vec_iff.mpr ⟨one_mem_QSpace 1 1, Submodule.zero_mem _⟩,
      mem_refH1Vec_iff.mpr ⟨X0_mem_QSpace le_rfl, Submodule.zero_mem _⟩,
      mem_refH1Vec_iff.mpr ⟨X1_mem_QSpace le_rfl, Submodule.zero_mem _⟩,
      mem_refH1Vec_iff.mpr ⟨X0_mul_X1_mem_QSpace le_rfl le_rfl, Submodule.zero_mem _⟩,
      mem_refH1Vec_iff.mpr ⟨Submodule.zero_mem _, one_mem_QSpace 1 1⟩,
      mem_refH1Vec_iff.mpr ⟨Submodule.zero_mem _, X0_mem_QSpace le_rfl⟩,
      mem_refH1Vec_iff.mpr ⟨Submodule.zero_mem _, X1_mem_QSpace le_rfl⟩,
      mem_refH1Vec_iff.mpr ⟨Submodule.zero_mem _, X0_mul_X1_mem_QSpace le_rfl le_rfl⟩]

/-- Lowest-order Raviart–Thomas divergence identity `\nabla \cdot \mathrm{RT}_0 = Y_0`. -/
theorem map_polyDiv_refRT_zero : Submodule.map FiniteElement.polyDiv (refRT 0) = refDG 0 :=
  map_polyDiv_refRT 0

/-- Explicit span characterization of `\nabla \cdot W_1 = \mathrm{span}\{1, x, y\}`. -/
theorem map_polyDiv_refH1Vec_one_eq_span :
    Submodule.map FiniteElement.polyDiv (refH1Vec 1) = Submodule.span ℝ {1, X 0, X 1} := by
  rw [map_polyDiv_refH1Vec_succ 0]
  refine le_antisymm (sup_le ?_ ?_) (Submodule.span_le.mpr ?_)
  · intro f hf; rw [eq_lin_X1_of_mem_QSpace_zero_one hf]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · intro f hf; rw [eq_lin_X0_of_mem_QSpace_one_zero hf]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · rintro g (rfl | rfl | rfl)
    exacts [Submodule.mem_sup_left (one_mem_QSpace 0 1),
      Submodule.mem_sup_right (X0_mem_QSpace le_rfl),
      Submodule.mem_sup_left (X1_mem_QSpace le_rfl)]

private lemma pderiv0_quad (a b c d : ℝ) :
    MvPolynomial.pderiv 0 (a • (1 : MvPolynomial (Fin 2) ℝ) + b • X 0 + c • X 1 +
      d • (X 0 * X 1)) = b • 1 + d • X 1 := by
  simp [MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]

private lemma pderiv1_quad (a b c d : ℝ) :
    MvPolynomial.pderiv 1 (a • (1 : MvPolynomial (Fin 2) ℝ) + b • X 0 + c • X 1 +
      d • (X 0 * X 1)) = c • 1 + d • X 0 := by
  simp [MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]

private lemma eq_zero_of_lin_eq_zero {a b c : ℝ}
    (h : a • (1 : MvPolynomial (Fin 2) ℝ) + b • X 0 + c • X 1 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have h00 : a = 0 := by simpa [smul_eq_C_mul] using congrArg (MvPolynomial.eval ![0, 0]) h
  have h10 : a + b = 0 := by simpa [smul_eq_C_mul] using congrArg (MvPolynomial.eval ![1, 0]) h
  have h01 : a + c = 0 := by simpa [smul_eq_C_mul] using congrArg (MvPolynomial.eval ![0, 1]) h
  exact ⟨h00, by linarith, by linarith⟩

/-- Explicit span characterization of the divergence nullspace of `\mathrm{RT}_0`:
`N(\nabla \cdot \mathrm{RT}_0) = \mathrm{span}\{(-x, y), (0, 1), (1, 0)\}`. -/
theorem refRT_zero_inf_ker_polyDiv_eq_span :
    refRT 0 ⊓ LinearMap.ker FiniteElement.polyDiv =
      Submodule.span ℝ {![-X 0, X 1], ![0, 1], ![1, 0]} := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rintro v ⟨hv_rt, hv_ker⟩; rcases mem_refRT_iff.mp hv_rt with ⟨hv0, hv1⟩
    change FiniteElement.polyDiv v = 0 at hv_ker; rw [polyDiv_fin2] at hv_ker
    obtain ⟨a0, b0, hv0_eq⟩ : ∃ a0 b0 : ℝ, v 0 = a0 • 1 + b0 • X 0 :=
      ⟨_, _, eq_lin_X0_of_mem_QSpace_one_zero hv0⟩
    obtain ⟨a1, c1, hv1_eq⟩ : ∃ a1 c1 : ℝ, v 1 = a1 • 1 + c1 • X 1 :=
      ⟨_, _, eq_lin_X1_of_mem_QSpace_zero_one hv1⟩
    have hp0 : MvPolynomial.pderiv 0 (v 0) = b0 • 1 := by rw [hv0_eq]; simp
    have hp1 : MvPolynomial.pderiv 1 (v 1) = c1 • 1 := by rw [hv1_eq]; simp
    rw [hp0, hp1, ← add_smul] at hv_ker
    have hc_eq : b0 = -c1 := eq_neg_of_add_eq_zero_left
      (eq_zero_of_lin_eq_zero (b := 0) (c := 0) (by simpa using hv_ker)).1
    let w : Fin 2 → MvPolynomial (Fin 2) ℝ := c1 • ![-X 0, X 1] + a1 • ![0, 1] + a0 • ![1, 0]
    have hv_decomp : v = w := funext fun i ↦ by
      fin_cases i
      · change v 0 = w 0; rw [hv0_eq, hc_eq]
        simp only [w, Pi.add_apply, Pi.smul_apply, Matrix.cons_val_zero, smul_neg, neg_smul,
          smul_zero, add_zero]; abel
      · change v 1 = w 1; rw [hv1_eq]
        simp only [w, Pi.add_apply, Pi.smul_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          smul_zero, add_zero]; abel
    rw [hv_decomp]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_ <;>
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · intro g hg; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl
    · exact ⟨mem_refRT_iff.mpr ⟨Submodule.neg_mem _ (X0_mem_QSpace le_rfl), X1_mem_QSpace le_rfl⟩,
        LinearMap.mem_ker.mpr (by rw [polyDiv_fin2]; simp)⟩
    · exact ⟨mem_refRT_iff.mpr ⟨Submodule.zero_mem _, one_mem_QSpace 0 1⟩,
        LinearMap.mem_ker.mpr (by rw [polyDiv_fin2]; simp)⟩
    · exact ⟨mem_refRT_iff.mpr ⟨one_mem_QSpace 1 0, Submodule.zero_mem _⟩,
        LinearMap.mem_ker.mpr (by rw [polyDiv_fin2]; simp)⟩

/-- Explicit span characterization of the divergence nullspace of `W_1`:
`N(\nabla \cdot W_1) = \mathrm{span}\{(-x, y), (0, 1), (1, 0), (0, x), (y, 0)\}`. -/
theorem refH1Vec_one_inf_ker_polyDiv_eq_span :
    refH1Vec 1 ⊓ LinearMap.ker FiniteElement.polyDiv =
      Submodule.span ℝ {![-X 0, X 1], ![0, 1], ![1, 0], ![0, X 0], ![X 1, 0]} := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rintro v ⟨hv_h1, hv_ker⟩; rcases mem_refH1Vec_iff.mp hv_h1 with ⟨hv0, hv1⟩
    change FiniteElement.polyDiv v = 0 at hv_ker; rw [polyDiv_fin2] at hv_ker
    obtain ⟨a0, b0, c0, d0, hv0_eq⟩ : ∃ a0 b0 c0 d0 : ℝ,
        v 0 = a0 • 1 + b0 • X 0 + c0 • X 1 + d0 • (X 0 * X 1) :=
      ⟨_, _, _, _, eq_quad_of_mem_QSpace_one_one hv0⟩
    obtain ⟨a1, b1, c1, d1, hv1_eq⟩ : ∃ a1 b1 c1 d1 : ℝ,
        v 1 = a1 • 1 + b1 • X 0 + c1 • X 1 + d1 • (X 0 * X 1) :=
      ⟨_, _, _, _, eq_quad_of_mem_QSpace_one_one hv1⟩
    have hp0 := (congrArg (MvPolynomial.pderiv 0) hv0_eq).trans (pderiv0_quad a0 b0 c0 d0)
    have hp1 := (congrArg (MvPolynomial.pderiv 1) hv1_eq).trans (pderiv1_quad a1 b1 c1 d1)
    have hlin : (b0 + c1) • (1 : MvPolynomial (Fin 2) ℝ) + d1 • X 0 + d0 • X 1 = 0 := by
      calc (b0 + c1) • (1 : MvPolynomial (Fin 2) ℝ) + d1 • X 0 + d0 • X 1
          = (b0 • 1 + d0 • X 1) + (c1 • 1 + d1 • X 0) := by rw [add_smul]; abel
        _ = MvPolynomial.pderiv 0 (v 0) + MvPolynomial.pderiv 1 (v 1) := by rw [hp0, hp1]
        _ = 0 := hv_ker
    rcases eq_zero_of_lin_eq_zero hlin with ⟨hsum0, hd1, hd0⟩
    have hc_eq : b0 = -c1 := eq_neg_of_add_eq_zero_left hsum0
    let w : Fin 2 → MvPolynomial (Fin 2) ℝ :=
      c1 • ![-X 0, X 1] + a1 • ![0, 1] + a0 • ![1, 0] + b1 • ![0, X 0] + c0 • ![X 1, 0]
    have hv_decomp : v = w := funext fun i ↦ by
      fin_cases i
      · change v 0 = w 0; rw [hv0_eq, hc_eq, hd0]
        simp only [w, Pi.add_apply, Pi.smul_apply, Matrix.cons_val_zero, smul_neg, neg_smul,
          zero_smul, smul_zero, add_zero]; abel
      · change v 1 = w 1; rw [hv1_eq, hd1]
        simp only [w, Pi.add_apply, Pi.smul_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          zero_smul, smul_zero, add_zero]; abel
    rw [hv_decomp]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.add_mem _ ?_ ?_) ?_) ?_) ?_ <;>
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · intro g hg; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    have hx1_0 : MvPolynomial.pderiv (0 : Fin 2) (X 1 : MvPolynomial (Fin 2) ℝ) = 0 :=
      MvPolynomial.pderiv_X_of_ne (by decide)
    have hx0_1 : MvPolynomial.pderiv (1 : Fin 2) (X 0 : MvPolynomial (Fin 2) ℝ) = 0 :=
      MvPolynomial.pderiv_X_of_ne (by decide)
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · exact ⟨mem_refH1Vec_iff.mpr ⟨Submodule.neg_mem _ (X0_mem_QSpace le_rfl),
        X1_mem_QSpace le_rfl⟩, LinearMap.mem_ker.mpr (by rw [polyDiv_fin2]; simp)⟩
    · exact ⟨mem_refH1Vec_iff.mpr ⟨Submodule.zero_mem _, one_mem_QSpace 1 1⟩,
        LinearMap.mem_ker.mpr (by rw [polyDiv_fin2]; simp)⟩
    · exact ⟨mem_refH1Vec_iff.mpr ⟨one_mem_QSpace 1 1, Submodule.zero_mem _⟩,
        LinearMap.mem_ker.mpr (by rw [polyDiv_fin2]; simp)⟩
    · exact ⟨mem_refH1Vec_iff.mpr ⟨Submodule.zero_mem _, X0_mem_QSpace le_rfl⟩,
        LinearMap.mem_ker.mpr (by rw [polyDiv_fin2]; simp [hx0_1])⟩
    · exact ⟨mem_refH1Vec_iff.mpr ⟨X1_mem_QSpace le_rfl, Submodule.zero_mem _⟩,
        LinearMap.mem_ker.mpr (by rw [polyDiv_fin2]; simp [hx1_0])⟩

/-- Strict inclusion `N(\nabla \cdot \mathrm{RT}_0) < N(\nabla \cdot W_1)`. -/
theorem refRT_zero_inf_ker_polyDiv_lt_refH1Vec_one_inf_ker_polyDiv :
    refRT 0 ⊓ LinearMap.ker FiniteElement.polyDiv <
      refH1Vec 1 ⊓ LinearMap.ker FiniteElement.polyDiv := by
  rw [refRT_zero_inf_ker_polyDiv_eq_span, refH1Vec_one_inf_ker_polyDiv_eq_span]
  refine lt_of_le_of_ne (Submodule.span_mono fun x hx ↦ ?_) fun heq ↦ ?_
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    rcases hx with rfl | rfl | rfl <;> simp
  · have hmem : (![X 1, 0] : Fin 2 → MvPolynomial (Fin 2) ℝ) ∈
        Submodule.span ℝ {![-X 0, X 1], ![0, 1], ![1, 0], ![0, X 0], ![X 1, 0]} :=
      Submodule.subset_span (by simp)
    rw [← heq, ← refRT_zero_inf_ker_polyDiv_eq_span] at hmem
    have h := X_pow_mul_X_pow_mem_QSpace_iff (a := 0) (b := 1) (m := 1) (n := 0)
    exact (by simpa using h.not.mpr (by omega) : (X 1 : MvPolynomial (Fin 2) ℝ) ∉ QSpace 1 0)
      (mem_refRT_iff.mp hmem.1).1

/-! ### 2. Case $W_1 \times Y_1$: No Spurious Modes, Singular Adjoint Nullspace $N(D^T)$ -/

/-- Absence of spurious modes for `W_1 \times Y_1` ($N(D) = N(\nabla \cdot W_1)$): for
`v ∈ refH1Vec 1`, `D(u, v) = 0` for all `u ∈ refDG 1` if and only if `polyDiv v = 0`. -/
theorem divBilinForm_eq_zero_iff_polyDiv_eq_zero_of_mem_refH1Vec_one
    {v : Fin 2 → MvPolynomial (Fin 2) ℝ} (hv : v ∈ refH1Vec 1) :
    (∀ u ∈ refDG 1, divBilinForm u v = 0) ↔ FiniteElement.polyDiv v = 0 := by
  refine ⟨fun h ↦ ?_, fun hdiv u _ ↦ by
    rw [divBilinForm_def, hdiv, mul_zero, unitSquareIntegral_zero]⟩
  have h0 := h (FiniteElement.polyDiv v)
    ((map_polyDiv_refH1Vec_succ_lt_refDG_succ 0).le (Submodule.mem_map_of_mem hv))
  rwa [divBilinForm_eq_l2BilinForm_polyDiv, l2BilinForm_self_eq_zero_iff] at h0

/-- The checkerboard pressure mode `1/4 - (1/2) x - (1/2) y + x y ∈ Y_1` spanning the adjoint
nullspace `N(D^T)` for the `W_1 \times Y_1` discretization on `[0, 1]^2`. -/
noncomputable def checkerboardPoly : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.C (1 / 4 : ℝ) - MvPolynomial.C (1 / 2 : ℝ) * X 0 -
    MvPolynomial.C (1 / 2 : ℝ) * X 1 + X 0 * X 1

theorem checkerboardPoly_def :
    checkerboardPoly = MvPolynomial.C (1 / 4 : ℝ) - MvPolynomial.C (1 / 2 : ℝ) * X 0 -
      MvPolynomial.C (1 / 2 : ℝ) * X 1 + X 0 * X 1 := rfl

private lemma checkerboardPoly_eq_quad :
    checkerboardPoly = (1 / 4 : ℝ) • (1 : MvPolynomial (Fin 2) ℝ) + (-1 / 2 : ℝ) • X 0 +
      (-1 / 2 : ℝ) • X 1 + (1 : ℝ) • (X 0 * X 1) := by
  rw [checkerboardPoly_def, show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, smul_eq_C_mul, smul_eq_C_mul,
    smul_eq_C_mul, one_smul, mul_one, map_neg]; ring

/-- `checkerboardPoly` belongs to the bilinear DG space `Y_1`. -/
theorem checkerboardPoly_mem_refDG_one : checkerboardPoly ∈ refDG 1 := by
  rw [checkerboardPoly_eq_quad]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ (one_mem_QSpace 1 1)) (Submodule.smul_mem _ _ (X0_mem_QSpace le_rfl)))
    (Submodule.smul_mem _ _ (X1_mem_QSpace le_rfl)))
    (Submodule.smul_mem _ _ (X0_mul_X1_mem_QSpace le_rfl le_rfl))

/-- `checkerboardPoly` is nonzero in `MvPolynomial (Fin 2) ℝ`. -/
theorem checkerboardPoly_ne_zero : checkerboardPoly ≠ 0 := fun h0 ↦ by
  have hev := congrArg (MvPolynomial.eval ![0, 0]) h0; simp [checkerboardPoly_def] at hev

private lemma int_X0 : unitSquareIntegral (X 0) = 1 / 2 := by
  simpa using (unitSquareIntegral_X_pow_mul_X_pow 1 0).trans (by norm_num)

private lemma int_X1 : unitSquareIntegral (X 1) = 1 / 2 := by
  simpa using (unitSquareIntegral_X_pow_mul_X_pow 0 1).trans (by norm_num)

private lemma unitSquareIntegral_quad (a b c d : ℝ) :
    unitSquareIntegral (a • (1 : MvPolynomial (Fin 2) ℝ) + b • X 0 + c • X 1 +
      d • (X 0 * X 1)) = a + b / 2 + c / 2 + d / 4 := by
  have h11 : unitSquareIntegral (X 0 * X 1) = 1 / 4 := by
    simpa using (unitSquareIntegral_X_pow_mul_X_pow 1 1).trans (by norm_num)
  rw [unitSquareIntegral_add, unitSquareIntegral_add, unitSquareIntegral_add,
    unitSquareIntegral_smul, unitSquareIntegral_smul, unitSquareIntegral_smul,
    unitSquareIntegral_smul, unitSquareIntegral_one, int_X0, int_X1, h11]; ring

private lemma l2BilinForm_quad_one (a b c d : ℝ) :
    l2BilinForm (a • (1 : MvPolynomial (Fin 2) ℝ) + b • X 0 + c • X 1 + d • (X 0 * X 1)) 1 =
      a + b / 2 + c / 2 + d / 4 := by rw [l2BilinForm_def, mul_one, unitSquareIntegral_quad]

private lemma l2BilinForm_quad_X0 (a b c d : ℝ) :
    l2BilinForm (a • (1 : MvPolynomial (Fin 2) ℝ) + b • X 0 + c • X 1 + d • (X 0 * X 1)) (X 0) =
      a / 2 + b / 3 + c / 4 + d / 6 := by
  have h20 : unitSquareIntegral (X 0 ^ 2) = 1 / 3 := by
    simpa using (unitSquareIntegral_X_pow_mul_X_pow 2 0).trans (by norm_num)
  have h11 : unitSquareIntegral (X 0 * X 1) = 1 / 4 := by
    simpa using (unitSquareIntegral_X_pow_mul_X_pow 1 1).trans (by norm_num)
  have h21 : unitSquareIntegral (X 0 ^ 2 * X 1) = 1 / 6 := by
    simpa using (unitSquareIntegral_X_pow_mul_X_pow 2 1).trans (by norm_num)
  rw [l2BilinForm_def, show (a • (1 : MvPolynomial (Fin 2) ℝ) + b • X 0 + c • X 1 +
      d • (X 0 * X 1)) * X 0 = a • X 0 + b • X 0 ^ 2 + c • (X 0 * X 1) + d • (X 0 ^ 2 * X 1) by
    simp only [smul_eq_C_mul]; ring, unitSquareIntegral_add, unitSquareIntegral_add,
    unitSquareIntegral_add, unitSquareIntegral_smul, unitSquareIntegral_smul,
    unitSquareIntegral_smul, unitSquareIntegral_smul, int_X0, h20, h11, h21]; ring

private lemma l2BilinForm_quad_X1 (a b c d : ℝ) :
    l2BilinForm (a • (1 : MvPolynomial (Fin 2) ℝ) + b • X 0 + c • X 1 + d • (X 0 * X 1)) (X 1) =
      a / 2 + b / 4 + c / 3 + d / 6 := by
  have h02 : unitSquareIntegral (X 1 ^ 2) = 1 / 3 := by
    simpa using (unitSquareIntegral_X_pow_mul_X_pow 0 2).trans (by norm_num)
  have h11 : unitSquareIntegral (X 0 * X 1) = 1 / 4 := by
    simpa using (unitSquareIntegral_X_pow_mul_X_pow 1 1).trans (by norm_num)
  have h12 : unitSquareIntegral (X 0 * X 1 ^ 2) = 1 / 6 := by
    simpa using (unitSquareIntegral_X_pow_mul_X_pow 1 2).trans (by norm_num)
  rw [l2BilinForm_def, show (a • (1 : MvPolynomial (Fin 2) ℝ) + b • X 0 + c • X 1 +
      d • (X 0 * X 1)) * X 1 = a • X 1 + b • (X 0 * X 1) + c • X 1 ^ 2 + d • (X 0 * X 1 ^ 2) by
    simp only [smul_eq_C_mul]; ring, unitSquareIntegral_add, unitSquareIntegral_add,
    unitSquareIntegral_add, unitSquareIntegral_smul, unitSquareIntegral_smul,
    unitSquareIntegral_smul, unitSquareIntegral_smul, int_X1, h11, h02, h12]; ring

/-- Exact characterization of the adjoint nullspace `N(D^T)` for `W_1 \times Y_1` on `[0, 1]^2`:
for `u ∈ refDG 1`, `D(u, v) = 0` for all `v ∈ refH1Vec 1` iff `u = α • checkerboardPoly` for some
`α : ℝ`. -/
theorem adjoint_nullspace_refH1Vec_one_refDG_one {u : MvPolynomial (Fin 2) ℝ} (hu : u ∈ refDG 1) :
    (∀ v ∈ refH1Vec 1, divBilinForm u v = 0) ↔ ∃ α : ℝ, u = α • checkerboardPoly := by
  have hspan_equiv : (∀ v ∈ refH1Vec 1, divBilinForm u v = 0) ↔
      l2BilinForm u 1 = 0 ∧ l2BilinForm u (X 0) = 0 ∧ l2BilinForm u (X 1) = 0 := by
    refine ⟨fun hall ↦ ?_, fun ⟨h1, hx, hy⟩ v hv ↦ ?_⟩
    · have hdiv_mem : ∀ w ∈ Submodule.map FiniteElement.polyDiv (refH1Vec 1),
          l2BilinForm u w = 0 := by rintro _ ⟨v, hv, rfl⟩; exact hall v hv
      rw [map_polyDiv_refH1Vec_one_eq_span] at hdiv_mem
      exact ⟨hdiv_mem 1 (Submodule.subset_span (by simp)),
        hdiv_mem (X 0) (Submodule.subset_span (by simp)),
        hdiv_mem (X 1) (Submodule.subset_span (by simp))⟩
    · have hw : FiniteElement.polyDiv v ∈ Submodule.span ℝ {1, X 0, X 1} :=
        map_polyDiv_refH1Vec_one_eq_span ▸ Submodule.mem_map_of_mem hv
      rw [divBilinForm_eq_l2BilinForm_polyDiv]
      refine Submodule.span_induction (p := fun w _ ↦ l2BilinForm u w = 0)
        (by rintro z (rfl | rfl | rfl); exacts [h1, hx, hy]) (l2BilinForm_zero_right u)
        (fun _ _ _ _ h₁ h₂ ↦ by rw [l2BilinForm_add_right, h₁, h₂, add_zero])
        (fun c _ _ hz ↦ by rw [l2BilinForm_smul_right, hz, mul_zero]) hw
  rw [hspan_equiv]
  refine ⟨fun ⟨h1, hx, hy⟩ ↦ ?_, ?_⟩
  · obtain ⟨a, b, c, α, hu_abcd⟩ : ∃ a b c α : ℝ,
        u = a • (1 : MvPolynomial (Fin 2) ℝ) + b • X 0 + c • X 1 + α • (X 0 * X 1) :=
      ⟨_, _, _, _, eq_quad_of_mem_QSpace_one_one hu⟩
    have h1' : a + b / 2 + c / 2 + α / 4 = 0 := by
      simpa only [l2BilinForm_quad_one] using (congrArg (l2BilinForm · 1) hu_abcd).symm.trans h1
    have hx' : a / 2 + b / 3 + c / 4 + α / 6 = 0 := by
      simpa only [l2BilinForm_quad_X0] using (congrArg (l2BilinForm · (X 0)) hu_abcd).symm.trans hx
    have hy' : a / 2 + b / 4 + c / 3 + α / 6 = 0 := by
      simpa only [l2BilinForm_quad_X1] using (congrArg (l2BilinForm · (X 1)) hu_abcd).symm.trans hy
    have ha : a = α * (1 / 4) := by linarith
    have hb : b = α * (-1 / 2) := by linarith
    have hc : c = α * (-1 / 2) := by linarith
    exact ⟨α, by rw [hu_abcd, ha, hb, hc, checkerboardPoly_eq_quad]; simp [smul_add, smul_smul]⟩
  · rintro ⟨α, rfl⟩
    rw [l2BilinForm_smul_left, l2BilinForm_smul_left, l2BilinForm_smul_left,
      checkerboardPoly_eq_quad, l2BilinForm_quad_one, l2BilinForm_quad_X0, l2BilinForm_quad_X1]
    constructor <;> [norm_num; constructor <;> norm_num]

/-- Failure of the single-element discrete inf-sup condition for `W_1 \times Y_1`: there exists a
nonzero pressure mode `u ∈ refDG 1` satisfying `D(u, v) = 0` for all `v ∈ refH1Vec 1`. -/
theorem exists_ne_zero_mem_refDG_one_divBilinForm_eq_zero :
    ∃ u ∈ refDG 1, u ≠ 0 ∧ ∀ v ∈ refH1Vec 1, divBilinForm u v = 0 :=
  ⟨checkerboardPoly, checkerboardPoly_mem_refDG_one, checkerboardPoly_ne_zero,
    (adjoint_nullspace_refH1Vec_one_refDG_one checkerboardPoly_mem_refDG_one).mpr
      ⟨1, (one_smul ℝ checkerboardPoly).symm⟩⟩

/-! ### 3. Case $W_1 \times Y_0$: Solvability, Spurious Modes, and Direct-Sum Nullspace -/

/-- Single-element discrete inf-sup solvability ($N(D^T) = \{0\}$) for `W_1 \times Y_0`. -/
theorem infSup_refH1Vec_one_refDG_zero {u : MvPolynomial (Fin 2) ℝ} (hu : u ∈ refDG 0) :
    (∀ v ∈ refH1Vec 1, divBilinForm u v = 0) ↔ u = 0 := by
  refine ⟨fun h ↦ ?_, fun h v _ ↦ by simp [h]⟩
  rcases Submodule.mem_map.mp ((refDG_lt_map_polyDiv_refH1Vec_succ 0).le hu) with ⟨v, hv, hv_eq⟩
  have h0 := h v hv
  rwa [divBilinForm_eq_l2BilinForm_polyDiv, hv_eq, l2BilinForm_self_eq_zero_iff] at h0

/-- The mass-orthogonal divergence subspace `N(M) \subset \nabla \cdot W_1` against `Y_0` is
spanned by `x - 1/2` and `y - 1/2`. -/
theorem massOrtho_div_refH1Vec_one_refDG_zero_eq_span :
    { w : MvPolynomial (Fin 2) ℝ |
      w ∈ Submodule.map FiniteElement.polyDiv (refH1Vec 1) ∧
        ∀ u ∈ refDG 0, l2BilinForm u w = 0 } =
      ((Submodule.span ℝ
        {X (0 : Fin 2) - MvPolynomial.C (1 / 2 : ℝ),
         X (1 : Fin 2) - MvPolynomial.C (1 / 2 : ℝ)} :
          Submodule ℝ (MvPolynomial (Fin 2) ℝ)) : Set (MvPolynomial (Fin 2) ℝ)) := by
  ext w; simp only [Set.mem_ofPred_eq, SetLike.mem_coe]
  let g0 : MvPolynomial (Fin 2) ℝ := X 0 - MvPolynomial.C (1 / 2 : ℝ)
  let g1 : MvPolynomial (Fin 2) ℝ := X 1 - MvPolynomial.C (1 / 2 : ℝ)
  refine ⟨fun ⟨hw_div, hw_ortho⟩ ↦ ?_, fun hw_span ↦ ?_⟩
  · have hw_q11 : w ∈ refDG 1 := (map_polyDiv_refH1Vec_succ_lt_refDG_succ 0).le hw_div
    have hw11_zero : w.coeff m11 = 0 := by
      rw [map_polyDiv_refH1Vec_succ 0] at hw_div
      rcases Submodule.mem_sup.mp hw_div with ⟨a, ha, b, hb, rfl⟩
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        coeff_eq_zero_of_gt ha m11 (Or.inl (by simp)),
        coeff_eq_zero_of_gt hb m11 (Or.inr (by simp)), add_zero]
    obtain ⟨c0, cx, cy, hw_eq⟩ : ∃ c0 cx cy : ℝ, w = c0 • 1 + cx • X 0 + cy • X 1 :=
      ⟨_, _, _, by
        have h := eq_quad_of_mem_QSpace_one_one hw_q11
        rw [hw11_zero, zero_smul, add_zero] at h; exact h⟩
    have hint0 : unitSquareIntegral w = 0 := by
      have h := hw_ortho 1 (one_mem_QSpace 0 0); rwa [l2BilinForm_def, one_mul] at h
    have hquad_int := unitSquareIntegral_quad c0 cx cy 0
    simp only [zero_smul, add_zero, zero_div] at hquad_int; rw [← hw_eq, hint0] at hquad_int
    have ha_eq : c0 = -(cx * (1 / 2) + cy * (1 / 2)) := by linarith
    have hw_span_eq : w = cx • g0 + cy • g1 := by
      rw [hw_eq, ha_eq]; simp only [g0, g1, smul_eq_C_mul, map_neg, map_add, map_mul]; ring
    rw [hw_span_eq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [g0])))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [g1])))
  · have hhalf : MvPolynomial.C (1 / 2 : ℝ) = (1 / 2 : ℝ) • (1 : MvPolynomial (Fin 2) ℝ) := by
      rw [smul_eq_C_mul, mul_one]
    have hg0_div : g0 ∈ Submodule.map FiniteElement.polyDiv (refH1Vec 1) := by
      rw [map_polyDiv_refH1Vec_one_eq_span, show g0 = X 0 - MvPolynomial.C (1 / 2 : ℝ) from rfl,
        hhalf]
      exact Submodule.sub_mem _ (Submodule.subset_span (by simp))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    have hg1_div : g1 ∈ Submodule.map FiniteElement.polyDiv (refH1Vec 1) := by
      rw [map_polyDiv_refH1Vec_one_eq_span, show g1 = X 1 - MvPolynomial.C (1 / 2 : ℝ) from rfl,
        hhalf]
      exact Submodule.sub_mem _ (Submodule.subset_span (by simp))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    have hg0_int : unitSquareIntegral g0 = 0 := by
      rw [show g0 = X 0 - MvPolynomial.C (1 / 2 : ℝ) from rfl, unitSquareIntegral_sub,
        int_X0, unitSquareIntegral_C, sub_self]
    have hg1_int : unitSquareIntegral g1 = 0 := by
      rw [show g1 = X 1 - MvPolynomial.C (1 / 2 : ℝ) from rfl, unitSquareIntegral_sub,
        int_X1, unitSquareIntegral_C, sub_self]
    refine ⟨Submodule.span_induction (by rintro z (rfl | rfl); exacts [hg0_div, hg1_div])
      (Submodule.zero_mem _) (fun _ _ _ _ ↦ Submodule.add_mem _)
      (fun c _ _ ↦ Submodule.smul_mem _ c) hw_span, fun u hu ↦ ?_⟩
    rw [eq_C_coeff_of_mem_QSpace_zero_zero hu, l2BilinForm_def, ← smul_eq_C_mul,
      unitSquareIntegral_smul]
    have hw_int : unitSquareIntegral w = 0 :=
      Submodule.span_induction (by rintro z (rfl | rfl); exacts [hg0_int, hg1_int])
        unitSquareIntegral_zero
        (fun _ _ _ _ h₁ h₂ ↦ by rw [unitSquareIntegral_add, h₁, h₂, add_zero])
        (fun c _ _ hz ↦ by rw [unitSquareIntegral_smul, hz, mul_zero]) hw_span
    rw [hw_int, mul_zero]

/-- The 2-dimensional space `N_{\mathrm{spurious}}` of non-physical spurious vector modes in `W_1`
associated with the `W_1 \times Y_0` pairing on `[0, 1]^2`. -/
noncomputable def spuriousModesW1Y0 : Submodule ℝ (Fin 2 → MvPolynomial (Fin 2) ℝ) :=
  Submodule.span ℝ
    {![X 0 * (X 1 - MvPolynomial.C (1 / 2 : ℝ)), 0],
     ![0, (X 0 - MvPolynomial.C (1 / 2 : ℝ)) * X 1]}

theorem spuriousModesW1Y0_def :
    spuriousModesW1Y0 = Submodule.span ℝ
      {![X 0 * (X 1 - MvPolynomial.C (1 / 2 : ℝ)), 0],
       ![0, (X 0 - MvPolynomial.C (1 / 2 : ℝ)) * X 1]} := rfl

/-- Discrete divergence nullspace `N(D) = \{v \in W_1 \mid \forall u \in Y_0, D(u, v) = 0\}` of the
`W_1 \times Y_0` pairing on `[0, 1]^2`. -/
noncomputable def discreteDivKerW1Y0 : Submodule ℝ (Fin 2 → MvPolynomial (Fin 2) ℝ) where
  carrier := { v | v ∈ refH1Vec 1 ∧ ∀ u ∈ refDG 0, divBilinForm u v = 0 }
  add_mem' ha hb := ⟨Submodule.add_mem _ ha.1 hb.1, fun u hu ↦ by
    rw [divBilinForm_add_right, ha.2 u hu, hb.2 u hu, add_zero]⟩
  zero_mem' := ⟨Submodule.zero_mem _, fun u _ ↦ divBilinForm_zero_right u⟩
  smul_mem' c _ hv := ⟨Submodule.smul_mem _ c hv.1, fun u hu ↦ by
    rw [divBilinForm_smul_right, hv.2 u hu, mul_zero]⟩

@[simp, grind =] theorem mem_discreteDivKerW1Y0_iff {v : Fin 2 → MvPolynomial (Fin 2) ℝ} :
    v ∈ discreteDivKerW1Y0 ↔ v ∈ refH1Vec 1 ∧ ∀ u ∈ refDG 0, divBilinForm u v = 0 := Iff.rfl

private lemma polyDiv_spurious_gen0 :
    FiniteElement.polyDiv ![X 0 * (X 1 - MvPolynomial.C (1 / 2 : ℝ)), 0] =
      X 1 - MvPolynomial.C (1 / 2 : ℝ) := by
  rw [polyDiv_fin2]; simp [MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]

private lemma polyDiv_spurious_gen1 :
    FiniteElement.polyDiv ![0, (X 0 - MvPolynomial.C (1 / 2 : ℝ)) * X 1] =
      X 0 - MvPolynomial.C (1 / 2 : ℝ) := by
  rw [polyDiv_fin2]; simp [MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]

/-- Every spurious mode belongs to the discrete divergence nullspace `discreteDivKerW1Y0`. -/
theorem spuriousModesW1Y0_le_discreteDivKerW1Y0 :
    spuriousModesW1Y0 ≤ discreteDivKerW1Y0 := by
  rw [spuriousModesW1Y0_def, Submodule.span_le]
  have hhalf_x0 : MvPolynomial.C (1 / 2 : ℝ) * X 0 ∈ QSpace 1 1 := by
    rw [← smul_eq_C_mul]; exact Submodule.smul_mem (QSpace 1 1) (1 / 2 : ℝ) (X0_mem_QSpace le_rfl)
  have hhalf_x1 : MvPolynomial.C (1 / 2 : ℝ) * X 1 ∈ QSpace 1 1 := by
    rw [← smul_eq_C_mul]; exact Submodule.smul_mem (QSpace 1 1) (1 / 2 : ℝ) (X1_mem_QSpace le_rfl)
  rintro v (rfl | rfl)
  · refine ⟨mem_refH1Vec_iff.mpr ⟨?_, Submodule.zero_mem _⟩, fun u hu ↦ ?_⟩
    · rw [mul_sub, mul_comm (X 0) (MvPolynomial.C (1 / 2 : ℝ))]
      exact Submodule.sub_mem _ (X0_mul_X1_mem_QSpace le_rfl le_rfl) hhalf_x0
    · rw [divBilinForm_def, polyDiv_spurious_gen0, eq_C_coeff_of_mem_QSpace_zero_zero hu,
        ← smul_eq_C_mul, unitSquareIntegral_smul, unitSquareIntegral_sub, int_X1,
        unitSquareIntegral_C, sub_self, mul_zero]
  · refine ⟨mem_refH1Vec_iff.mpr ⟨Submodule.zero_mem _, ?_⟩, fun u hu ↦ ?_⟩
    · rw [sub_mul]; exact Submodule.sub_mem _ (X0_mul_X1_mem_QSpace le_rfl le_rfl) hhalf_x1
    · rw [divBilinForm_def, polyDiv_spurious_gen1, eq_C_coeff_of_mem_QSpace_zero_zero hu,
        ← smul_eq_C_mul, unitSquareIntegral_smul, unitSquareIntegral_sub, int_X0,
        unitSquareIntegral_C, sub_self, mul_zero]

/-- Every nonzero element `v ∈ spuriousModesW1Y0` has strictly nonzero pointwise polynomial
divergence `polyDiv v ≠ 0` while satisfying `D(u, v) = 0` for all `u ∈ refDG 0`. -/
theorem polyDiv_ne_zero_of_mem_spuriousModesW1Y0 {v : Fin 2 → MvPolynomial (Fin 2) ℝ}
    (hv : v ∈ spuriousModesW1Y0) (hv_ne : v ≠ 0) : FiniteElement.polyDiv v ≠ 0 := by
  let s0 : Fin 2 → MvPolynomial (Fin 2) ℝ := ![X 0 * (X 1 - MvPolynomial.C (1 / 2 : ℝ)), 0]
  let s1 : Fin 2 → MvPolynomial (Fin 2) ℝ := ![0, (X 0 - MvPolynomial.C (1 / 2 : ℝ)) * X 1]
  have hdecomp : ∃ α β : ℝ, v = α • s0 + β • s1 := by
    rw [spuriousModesW1Y0_def] at hv
    refine Submodule.span_induction ?_ ⟨0, 0, by simp⟩
      (fun _ _ _ _ ⟨α₁, β₁, h₁⟩ ⟨α₂, β₂, h₂⟩ ↦
        ⟨α₁ + α₂, β₁ + β₂, by rw [h₁, h₂, add_smul, add_smul]; abel⟩)
      (fun c _ _ ⟨α, β, h⟩ ↦ ⟨c * α, c * β, by rw [h, smul_add, mul_smul, mul_smul]⟩) hv
    rintro z (rfl | rfl); exacts [⟨1, 0, by simp [s0]⟩, ⟨0, 1, by simp [s1]⟩]
  rcases hdecomp with ⟨α, β, rfl⟩; intro hdiv0
  rw [map_add, map_smul, map_smul, polyDiv_spurious_gen0, polyDiv_spurious_gen1] at hdiv0
  have hlin : (-(α * (1 / 2) + β * (1 / 2))) • (1 : MvPolynomial (Fin 2) ℝ) +
      β • X 0 + α • X 1 = 0 := by
    calc (-(α * (1 / 2) + β * (1 / 2))) • (1 : MvPolynomial (Fin 2) ℝ) + β • X 0 + α • X 1
        = α • (X 1 - MvPolynomial.C (1 / 2 : ℝ)) + β • (X 0 - MvPolynomial.C (1 / 2 : ℝ)) := by
          simp only [smul_eq_C_mul, map_neg, map_add, map_mul]; ring
      _ = 0 := hdiv0
  rcases eq_zero_of_lin_eq_zero hlin with ⟨_, hβ, hα⟩; exact hv_ne (by simp [hα, hβ])

/-- Disjointness of `N(\nabla \cdot W_1)` and `N_{\mathrm{spurious}}` in `W_1`. -/
theorem disjoint_ker_polyDiv_spuriousModesW1Y0 :
    Disjoint (refH1Vec 1 ⊓ LinearMap.ker FiniteElement.polyDiv) spuriousModesW1Y0 := by
  rw [Submodule.disjoint_def]; intro v hv_ker hv_spur; by_contra hv_ne
  exact polyDiv_ne_zero_of_mem_spuriousModesW1Y0 hv_spur hv_ne (LinearMap.mem_ker.mp hv_ker.2)

/-- Exact direct-sum decomposition of the discrete divergence nullspace for `W_1 \times Y_0`:
`discreteDivKerW1Y0 = (refH1Vec 1 ⊓ LinearMap.ker polyDiv) ⊔ spuriousModesW1Y0`. -/
theorem discreteDivKerW1Y0_eq_sup :
    discreteDivKerW1Y0 =
      (refH1Vec 1 ⊓ LinearMap.ker FiniteElement.polyDiv) ⊔ spuriousModesW1Y0 := by
  refine le_antisymm (fun v hv ↦ ?_) (sup_le ?_ spuriousModesW1Y0_le_discreteDivKerW1Y0)
  · rcases mem_discreteDivKerW1Y0_iff.mp hv with ⟨hv_h1, hv_ortho⟩
    have hw_mem : FiniteElement.polyDiv v ∈
        ({ w : MvPolynomial (Fin 2) ℝ |
          w ∈ Submodule.map FiniteElement.polyDiv (refH1Vec 1) ∧
            ∀ u ∈ refDG 0, l2BilinForm u w = 0 } : Set (MvPolynomial (Fin 2) ℝ)) :=
      ⟨Submodule.mem_map_of_mem hv_h1, fun u hu ↦ hv_ortho u hu⟩
    rw [massOrtho_div_refH1Vec_one_refDG_zero_eq_span, SetLike.mem_coe] at hw_mem
    have hex_spur : ∃ vs ∈ spuriousModesW1Y0,
        FiniteElement.polyDiv vs = FiniteElement.polyDiv v := by
      refine Submodule.span_induction ?_ ⟨0, Submodule.zero_mem _, map_zero _⟩
        (fun _ _ _ _ ⟨vs₁, hvs₁, hd₁⟩ ⟨vs₂, hvs₂, hd₂⟩ ↦
          ⟨vs₁ + vs₂, Submodule.add_mem _ hvs₁ hvs₂, by rw [map_add, hd₁, hd₂]⟩)
        (fun c _ _ ⟨vs, hvs, hd⟩ ↦
          ⟨c • vs, Submodule.smul_mem _ c hvs, by rw [map_smul, hd]⟩) hw_mem
      rintro z (rfl | rfl)
      · exact ⟨![0, (X 0 - MvPolynomial.C (1 / 2 : ℝ)) * X 1],
          Submodule.subset_span (by simp), polyDiv_spurious_gen1⟩
      · exact ⟨![X 0 * (X 1 - MvPolynomial.C (1 / 2 : ℝ)), 0],
          Submodule.subset_span (by simp), polyDiv_spurious_gen0⟩
    rcases hex_spur with ⟨vs, hvs_spur, hvs_div⟩
    have hdiff_ker : v - vs ∈ refH1Vec 1 ⊓ LinearMap.ker FiniteElement.polyDiv :=
      ⟨Submodule.sub_mem _ hv_h1 (spuriousModesW1Y0_le_discreteDivKerW1Y0 hvs_spur).1,
        LinearMap.mem_ker.mpr (by rw [map_sub, hvs_div, sub_self])⟩
    exact sub_add_cancel v vs ▸ Submodule.add_mem_sup hdiff_ker hvs_spur
  · rintro v ⟨hv_h1, hv_ker⟩
    exact ⟨hv_h1, fun u _ ↦ by
      rw [divBilinForm_def, LinearMap.mem_ker.mp hv_ker, mul_zero, unitSquareIntegral_zero]⟩

/-- Counterexample showing that the literal set union
`N(\nabla \cdot W_1) \cup N_{\mathrm{spurious}}` is strictly smaller than the subspace
`discreteDivKerW1Y0 = N(\nabla \cdot W_1) \oplus N_{\mathrm{spurious}}`, witnessed by
`(1 + x(y - 1/2), 0)`. -/
theorem discreteDivKerW1Y0_ne_union :
    (discreteDivKerW1Y0 : Set (Fin 2 → MvPolynomial (Fin 2) ℝ)) ≠
      ((refH1Vec 1 ⊓ LinearMap.ker FiniteElement.polyDiv :
          Submodule ℝ (Fin 2 → MvPolynomial (Fin 2) ℝ)) :
        Set (Fin 2 → MvPolynomial (Fin 2) ℝ)) ∪
      (spuriousModesW1Y0 : Set (Fin 2 → MvPolynomial (Fin 2) ℝ)) := by
  intro heq
  let v₀ : Fin 2 → MvPolynomial (Fin 2) ℝ := ![1, 0]
  let v₁ : Fin 2 → MvPolynomial (Fin 2) ℝ := ![X 0 * (X 1 - MvPolynomial.C (1 / 2 : ℝ)), 0]
  have hv₀_ker : v₀ ∈ refH1Vec 1 ⊓ LinearMap.ker FiniteElement.polyDiv := by
    rw [refH1Vec_one_inf_ker_polyDiv_eq_span]; exact Submodule.subset_span (by simp [v₀])
  have hv₁_spur : v₁ ∈ spuriousModesW1Y0 := Submodule.subset_span (by simp [v₁])
  have hsum_mem : v₀ + v₁ ∈ (discreteDivKerW1Y0 : Set (Fin 2 → MvPolynomial (Fin 2) ℝ)) := by
    rw [SetLike.mem_coe, discreteDivKerW1Y0_eq_sup]; exact Submodule.add_mem_sup hv₀_ker hv₁_spur
  rw [heq, Set.mem_union, SetLike.mem_coe, SetLike.mem_coe] at hsum_mem
  rcases hsum_mem with hker | hspur
  · have hv₁_zero : v₁ = 0 := Submodule.disjoint_def.mp disjoint_ker_polyDiv_spuriousModesW1Y0 v₁
      (by simpa using Submodule.sub_mem _ hker hv₀_ker) hv₁_spur
    have hdiv := congrArg FiniteElement.polyDiv hv₁_zero
    rw [polyDiv_spurious_gen0, map_zero] at hdiv
    have hev := congrArg (MvPolynomial.eval ![0, 0]) hdiv; simp at hev
  · have hv₀_zero : v₀ = 0 := Submodule.disjoint_def.mp disjoint_ker_polyDiv_spuriousModesW1Y0 v₀
      hv₀_ker (by simpa using Submodule.sub_mem _ hspur hv₁_spur)
    have hev := congrArg (fun f ↦ MvPolynomial.eval ![0, 0] (f 0)) hv₀_zero; simp [v₀] at hev

end Papers.arxiv_2301_04758
