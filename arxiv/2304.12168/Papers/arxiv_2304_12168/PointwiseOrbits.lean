module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Chun Lau and Bahman Kalantari,
"On the Performance of a Novel Class of Linear System Solvers and Comparison with
State-of-The-Art Algorithms", arXiv:2304.12168 (v1), https://arxiv.org/abs/2304.12168.
Original paper copyright (c) 2023 Chun Lau and Bahman Kalantari, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.LinearAlgebra.End.Cyclic
public import Papers.arxiv_2304_12168.CenteringConvergence

/-!
# Pointwise Krylov Minimal-Polynomial Orbits of the Centering Triangle Algorithm

Formalizes the Section 3.3 pointwise CTA residual orbit theorem (lines 406–415) of Lau and
Kalantari (`arXiv:2304.12168v1`), proved under standard Lean axioms.

## Main declarations
- `Papers.arxiv_2304_12168.vectorMinpoly`, `Papers.arxiv_2304_12168.vectorMinpolyDeg`,
  `Papers.arxiv_2304_12168.posKrylovDeg`
- `Papers.arxiv_2304_12168.norm_ctaResidualStep_strictAntiOn_posKrylovDeg`,
  `Papers.arxiv_2304_12168.norm_ctaResidualStep_strictAntiOn_of_mem_range`
- `Papers.arxiv_2304_12168.exists_toEuclideanLin_eq_iff_ctaResidualStep_eq_zero_symm`,
  `Papers.arxiv_2304_12168.normal_solvable_exclusively_iff_ctaResidualStep_symm`,
  `Papers.arxiv_2304_12168.exists_toEuclideanLin_eq_iff_ctaResidualStep_eq_zero_gen`,
  `Papers.arxiv_2304_12168.normal_solvable_exclusively_iff_ctaResidualStep_gen`
- `Papers.arxiv_2304_12168.ctaIterOps_vectorMinpolyDeg_le`,
  `Papers.arxiv_2304_12168.exists_not_strictAnti_ctaResidualStep_of_unsolvable_fin_two`

## Source correspondence
- Section 3.3 pointwise minimal-polynomial theorem, parts (i)–(iii) and `O(N s + s^3)` complexity
  remark (lines 406–415).

## Formalization notes
- Section 3.3, line 408 (part i): strict residual decrease `‖r_0‖ > ‖F_1(r_0)‖ > ⋯ > ‖F_s(r_0)‖`
  up to `s = vectorMinpolyDeg H r₀` holds when `A x = b` is solvable (`r₀ ∈ range H`, proved in
  `norm_ctaResidualStep_strictAntiOn_of_mem_range`). When `A x = b` is unsolvable (`r₀ ∉ range H`),
  `vectorMinpoly H r₀` carries an extra factor of `X` (`posKrylovDeg H r₀ = s - 1`), so strict
  decrease holds up to `s - 1` (`norm_ctaResidualStep_strictAntiOn_posKrylovDeg`) and stagnates at
  `F_{s - 1}(r₀) = F_s(r₀) = (I - H H⁺) r₀`
  (`exists_not_strictAnti_ctaResidualStep_of_unsolvable_fin_two`).
-/

public section

namespace Papers.arxiv_2304_12168

open Matrix Polynomial
open scoped Matrix ComplexOrder InnerProductSpace Matrix.Norms.L2Operator

section Main
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

private lemma isSymm_of_psd {k : Type*} {H : Matrix k k ℝ} (hH : H.PosSemidef) : H.IsSymm := by
  rw [IsSymm, ← conjTranspose_eq_transpose_of_trivial, hH.isHermitian.eq]

private lemma psd_mul_transpose {k l : Type*} [Finite k] [Fintype l] (A : Matrix k l ℝ) :
    (A * Aᵀ).PosSemidef := by simpa only [ctaGenMatrix_def] using posSemidef_ctaGenMatrix A

private lemma mul_mem_residualPolySet {t₁ t₂ : ℕ} {p₁ p₂ : ℝ[X]}
    (hp₁ : p₁ ∈ Polynomial.residualPolySet ℝ t₁) (hp₂ : p₂ ∈ Polynomial.residualPolySet ℝ t₂) :
    p₁ * p₂ ∈ Polynomial.residualPolySet ℝ (t₁ + t₂) := by
  rw [Polynomial.mem_residualPolySet_iff, Polynomial.mem_degreeLE] at hp₁ hp₂ ⊢
  exact ⟨(degree_mul_le p₁ p₂).trans ((add_le_add hp₁.1 hp₂.1).trans_eq (by norm_cast)),
    by rw [eval_mul, hp₁.2, hp₂.2, one_mul]⟩

private lemma mul_pinv_of_mem_range {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    (hb : b ∈ LinearMap.range A.toEuclideanLin) : (A * A.pinv).toEuclideanLin b = b := by
  rcases hb with ⟨u, rfl⟩
  exact (isLeastSquaresSol_iff_toEuclideanLin_eq.mp
    (isLeastSquaresSol_of_toEuclideanLin_eq rfl)).symm

/-- Minimal polynomial of `r₀` with respect to `H` on its cyclic Krylov submodule. -/
noncomputable def vectorMinpoly (H : Matrix m m ℝ) (r₀ : EuclideanSpace ℝ m) : ℝ[X] :=
  let f : Module.End ℝ (EuclideanSpace ℝ m) := H.toEuclideanLin
  minpoly ℝ (f.restrict (f.krylovSubmodule_mem_invtSubmodule r₀))

/-- Unfolded definition of `vectorMinpoly` as the restricted Krylov minimal polynomial. -/
theorem vectorMinpoly_def (H : Matrix m m ℝ) (r₀ : EuclideanSpace ℝ m) :
    vectorMinpoly H r₀ = let f : Module.End ℝ (EuclideanSpace ℝ m) := H.toEuclideanLin
      minpoly ℝ (f.restrict (f.krylovSubmodule_mem_invtSubmodule r₀)) := by rfl

/-- Degree `s` of `vectorMinpoly H r₀`. -/
noncomputable def vectorMinpolyDeg (H : Matrix m m ℝ) (r₀ : EuclideanSpace ℝ m) : ℕ :=
  (vectorMinpoly H r₀).natDegree

/-- `vectorMinpolyDeg H r₀` is `(vectorMinpoly H r₀).natDegree`. -/
theorem vectorMinpolyDeg_def (H : Matrix m m ℝ) (r₀ : EuclideanSpace ℝ m) :
    vectorMinpolyDeg H r₀ = (vectorMinpoly H r₀).natDegree := by rfl

/-- Positive-range Krylov minimal-polynomial degree `vectorMinpolyDeg H ((H * H.pinv) r₀)`. -/
noncomputable def posKrylovDeg (H : Matrix m m ℝ) (r₀ : EuclideanSpace ℝ m) : ℕ :=
  vectorMinpolyDeg H ((H * H.pinv).toEuclideanLin r₀)

/-- `posKrylovDeg H r₀` is `vectorMinpolyDeg H ((H * H.pinv).toEuclideanLin r₀)`. -/
theorem posKrylovDeg_def (H : Matrix m m ℝ) (r₀ : EuclideanSpace ℝ m) :
    posKrylovDeg H r₀ = vectorMinpolyDeg H ((H * H.pinv).toEuclideanLin r₀) := by rfl

private lemma isCyclicVector_restrict_krylov (H : Matrix m m ℝ) (r₀ : EuclideanSpace ℝ m) :
    let f : Module.End ℝ (EuclideanSpace ℝ m) := H.toEuclideanLin
    Module.End.IsCyclicVector (f.restrict (f.krylovSubmodule_mem_invtSubmodule r₀))
      ⟨r₀, f.mem_krylovSubmodule_self r₀⟩ := by
  intro f; set W := f.krylovSubmodule r₀
  set g : Module.End ℝ W := f.restrict (f.krylovSubmodule_mem_invtSubmodule r₀)
  let v₀ : W := ⟨r₀, f.mem_krylovSubmodule_self r₀⟩
  rw [Module.End.isCyclicVector_iff_surjective_krylovEval]; rintro ⟨x, hx⟩
  obtain ⟨p, rfl⟩ := Module.End.mem_krylovSubmodule_iff_exists_aeval.mp hx
  have hinter : W.subtype ∘ₗ g = f ∘ₗ W.subtype := by ext ⟨y, hy⟩; rfl
  refine ⟨p, W.subtype_injective ?_⟩
  have hc := LinearMap.congr_fun (Module.End.comp_krylovEval_of_intertwine hinter v₀) p
  rwa [LinearMap.comp_apply, Module.End.krylovEval_apply f] at hc

/-- The vector minimal polynomial `vectorMinpoly H r₀` is monic. -/
theorem monic_vectorMinpoly (H : Matrix m m ℝ) (r₀ : EuclideanSpace ℝ m) :
    (vectorMinpoly H r₀).Monic := by
  rw [vectorMinpoly_def]; exact minpoly.monic (LinearMap.isIntegral _)

/-- `vectorMinpolyDeg H r₀` equals the dimension of the cyclic Krylov submodule of `r₀`. -/
theorem vectorMinpolyDeg_eq_finrank (H : Matrix m m ℝ) (r₀ : EuclideanSpace ℝ m) :
    vectorMinpolyDeg H r₀ =
      Module.finrank ℝ (Module.End.krylovSubmodule H.toEuclideanLin r₀) := by
  rw [vectorMinpolyDeg_def, vectorMinpoly_def]
  exact (isCyclicVector_restrict_krylov H r₀).natDegree_minpoly_eq_finrank

/-- `vectorMinpolyDeg H r₀ = 0` if and only if `r₀ = 0`. -/
@[simp, grind =] theorem vectorMinpolyDeg_eq_zero_iff (H : Matrix m m ℝ)
    (r₀ : EuclideanSpace ℝ m) : vectorMinpolyDeg H r₀ = 0 ↔ r₀ = 0 := by
  rw [vectorMinpolyDeg_eq_finrank, Submodule.finrank_eq_zero]
  refine ⟨fun hb ↦ ?_, fun hr₀ ↦ by rw [hr₀, Module.End.krylovSubmodule_zero_right]⟩
  have hm := Module.End.mem_krylovSubmodule_self H.toEuclideanLin r₀
  rwa [hb, Submodule.mem_bot] at hm

/-- `vectorMinpolyDeg H r₀` never exceeds the ambient dimension `Fintype.card m`. -/
theorem vectorMinpolyDeg_le_card (H : Matrix m m ℝ) (r₀ : EuclideanSpace ℝ m) :
    vectorMinpolyDeg H r₀ ≤ Fintype.card m := by
  rw [vectorMinpolyDeg_eq_finrank]
  exact (Submodule.finrank_le _).trans_eq (finrank_euclideanSpace (𝕜 := ℝ) (ι := m))

/-- When `r₀ ∈ range H`, `posKrylovDeg H r₀` coincides with `vectorMinpolyDeg H r₀`. -/
theorem posKrylovDeg_eq_vectorMinpolyDeg_of_mem_range {H : Matrix m m ℝ}
    {r₀ : EuclideanSpace ℝ m} (hr₀ : r₀ ∈ LinearMap.range H.toEuclideanLin) :
    posKrylovDeg H r₀ = vectorMinpolyDeg H r₀ := by
  rw [posKrylovDeg_def, mul_pinv_of_mem_range hr₀]

/-- `vectorMinpoly H r₀` divides `p` if and only if `p(H) r₀ = 0`. -/
theorem vectorMinpoly_dvd_iff (H : Matrix m m ℝ) (r₀ : EuclideanSpace ℝ m) (p : ℝ[X]) :
    vectorMinpoly H r₀ ∣ p ↔ (Polynomial.aeval H p).toEuclideanLin r₀ = 0 := by
  set f : Module.End ℝ (EuclideanSpace ℝ m) := H.toEuclideanLin
  set W := f.krylovSubmodule r₀
  set g : Module.End ℝ W := f.restrict (f.krylovSubmodule_mem_invtSubmodule r₀)
  let v₀ : W := ⟨r₀, f.mem_krylovSubmodule_self r₀⟩
  have hinter : W.subtype ∘ₗ g = f ∘ₗ W.subtype := by ext ⟨y, hy⟩; rfl
  rw [vectorMinpoly_def, ← Ideal.mem_span_singleton,
    ← (isCyclicVector_restrict_krylov H r₀).krylovAnnihilator_eq_span_minpoly,
    Module.End.mem_krylovAnnihilator_iff, ← W.subtype_injective.eq_iff, map_zero,
    ← Module.End.krylovEval_apply]
  change (W.subtype ∘ₗ g.krylovEval v₀) p = 0 ↔ _
  rw [LinearMap.congr_fun (Module.End.comp_krylovEval_of_intertwine hinter v₀) p,
    Module.End.krylovEval_apply, Matrix.aeval_toEuclideanLin_eq]; rfl

private lemma eq_zero_of_ker_and_range {H : Matrix m m ℝ} (hH : H.IsSymm)
    {v : EuclideanSpace ℝ m} (hk : H.toEuclideanLin v = 0)
    (hr : v ∈ LinearMap.range H.toEuclideanLin) : v = 0 :=
  inner_self_eq_zero.mp (inner_eq_zero_of_toEuclideanLin_eq_zero_of_mem_range hH hk hr)

private lemma aeval_mem_range {H : Matrix m m ℝ} {w : EuclideanSpace ℝ m}
    (hw : w ∈ LinearMap.range H.toEuclideanLin) (p : ℝ[X]) :
    (Polynomial.aeval H p).toEuclideanLin w ∈ LinearMap.range H.toEuclideanLin := by
  rcases hw with ⟨z, rfl⟩
  have hc : Polynomial.aeval H p * H = H * Polynomial.aeval H p := by
    simpa using ((Commute.all (X : ℝ[X]) p).map (Polynomial.aeval H)).symm.eq
  exact ⟨(Polynomial.aeval H p).toEuclideanLin z, by
    simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, hc]⟩

/-- For symmetric `H` and `w ∈ range H`, `F_t(w) = 0` iff `vectorMinpolyDeg H w ≤ t`. -/
theorem ctaResidualStep_eq_zero_iff_of_mem_range {H : Matrix m m ℝ} (hH : H.IsSymm)
    {w : EuclideanSpace ℝ m} (hw : w ∈ LinearMap.range H.toEuclideanLin) (t : ℕ) :
    ctaResidualStep H t w = 0 ↔ vectorMinpolyDeg H w ≤ t := by
  refine ⟨fun h0 ↦ ?_, fun hle ↦ ?_⟩
  · have hm := ctaResidualPoly_mem_residualPolySet H t w
    rw [Polynomial.mem_residualPolySet_iff, Polynomial.mem_degreeLE] at hm
    have hne : ctaResidualPoly H t w ≠ 0 := fun hp0 ↦ by simpa [hp0] using hm.2
    rw [vectorMinpolyDeg_def]
    exact (Polynomial.natDegree_le_of_dvd ((vectorMinpoly_dvd_iff H w _).mpr
      ((aeval_ctaResidualPoly_toEuclideanLin H t w).trans h0)) hne).trans
      (natDegree_le_of_degree_le hm.1)
  · have hc : (vectorMinpoly H w).eval 0 ≠ 0 := fun hev ↦ by
      obtain ⟨q, hq⟩ : X ∣ vectorMinpoly H w := by
        simpa using (Polynomial.dvd_iff_isRoot (p := vectorMinpoly H w) (a := 0)).mpr hev
      have hq0 : q ≠ 0 := fun h0 ↦ (monic_vectorMinpoly H w).ne_zero (by rw [hq, h0, mul_zero])
      have hact : H.toEuclideanLin ((Polynomial.aeval H q).toEuclideanLin w) = 0 := by
        have h0 := (vectorMinpoly_dvd_iff H w _).mp dvd_rfl
        rwa [hq, map_mul, aeval_X, toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply] at h0
      have hdeg := Polynomial.natDegree_le_of_dvd ((vectorMinpoly_dvd_iff H w q).mpr
        (eq_zero_of_ker_and_range hH hact (aeval_mem_range hw q))) hq0
      have heq : (vectorMinpoly H w).natDegree = q.natDegree + 1 := by
        rw [hq, Polynomial.natDegree_mul X_ne_zero hq0, natDegree_X, add_comm]
      omega
    set μ := vectorMinpoly H w; have hle' : μ.natDegree ≤ t := vectorMinpolyDeg_def H w ▸ hle
    let p : ℝ[X] := C (μ.eval 0)⁻¹ * μ
    have hp : p ∈ Polynomial.residualPolySet ℝ t := by
      rw [Polynomial.mem_residualPolySet_iff, Polynomial.mem_degreeLE]
      refine ⟨(degree_mul_le _ _).trans ((add_le_add degree_C_le degree_le_natDegree).trans
        (by simpa using WithBot.coe_le_coe.mpr hle')), by simp [p, inv_mul_cancel₀ hc]⟩
    have hp0 : (Polynomial.aeval H p).toEuclideanLin w = 0 := by
      rw [show p = C (μ.eval 0)⁻¹ * μ from rfl, map_mul, aeval_C,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, toEuclideanLin, map_smul,
        LinearMap.smul_apply, ← toEuclideanLin, (vectorMinpoly_dvd_iff H w _).mp dvd_rfl,
        smul_zero]
    have hn := norm_ctaResidualStep_le_of_mem_residualPolySet H t w hp
    rw [hp0, norm_zero] at hn; exact norm_eq_zero.mp (le_antisymm hn (norm_nonneg _))

/-- For symmetric `H` and `r₀ ∉ range H`, `vectorMinpoly H r₀ = X * vectorMinpoly H (H H⁺ r₀)` and
`vectorMinpolyDeg H r₀ = posKrylovDeg H r₀ + 1`. -/
theorem vectorMinpoly_eq_X_mul_of_not_mem_range {H : Matrix m m ℝ} (hH : H.IsSymm)
    {r₀ : EuclideanSpace ℝ m} (hr₀ : r₀ ∉ LinearMap.range H.toEuclideanLin) :
    vectorMinpoly H r₀ = X * vectorMinpoly H ((H * H.pinv).toEuclideanLin r₀) ∧
      vectorMinpolyDeg H r₀ = posKrylovDeg H r₀ + 1 := by
  obtain ⟨hsplit, hr_ker, hr_ran, -⟩ := ker_range_decomp_of_isSymm hH r₀
  set rKer := (1 - H * H.pinv).toEuclideanLin r₀; set rRan := (H * H.pinv).toEuclideanLin r₀
  have hrKer_ne : rKer ≠ 0 := fun h0 ↦ hr₀ (by rw [hsplit, h0, zero_add]; exact hr_ran)
  set μ₁ := vectorMinpoly H rRan
  have haeval_ker : ∀ q : ℝ[X],
      (Polynomial.aeval H q).toEuclideanLin rKer = (q.eval 0) • rKer := fun q ↦ by
    obtain ⟨u, hu⟩ : X ∣ q - C (q.eval 0) := by
      simpa using (Polynomial.dvd_iff_isRoot (p := q - C (q.eval 0)) (a := 0)).mpr (by simp)
    have hq : q = C (q.eval 0) + u * X := by rw [mul_comm u X, ← hu]; ring
    conv_lhs => rw [hq]
    rw [map_add, map_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one, toEuclideanLin,
      map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, toLpLin_one,
      LinearMap.id_apply, toLpLin_mul_same, LinearMap.comp_apply,
      show toLpLin 2 2 H rKer = H.toEuclideanLin rKer from rfl, hr_ker, map_zero, add_zero]
  have hdvd : ∀ q : ℝ[X], vectorMinpoly H r₀ ∣ q ↔ X * μ₁ ∣ q := fun q ↦ by
    rw [vectorMinpoly_dvd_iff]; conv_lhs => rw [hsplit, map_add, haeval_ker]
    refine ⟨fun hsum ↦ ?_, fun ⟨s, hs⟩ ↦ ?_⟩
    · have h1 : (q.eval 0) • rKer = 0 := eq_zero_of_ker_and_range hH
        (by rw [map_smul, hr_ker, smul_zero])
        (eq_neg_of_add_eq_zero_left hsum ▸ Submodule.neg_mem _ (aeval_mem_range hr_ran q))
      rw [h1, zero_add] at hsum
      have hq0 : q.eval 0 = 0 := (smul_eq_zero.mp h1).resolve_right hrKer_ne
      obtain ⟨s, rfl⟩ : X ∣ q := by simpa using (Polynomial.dvd_iff_isRoot (p := q)).mpr hq0
      have hact : H.toEuclideanLin ((Polynomial.aeval H s).toEuclideanLin rRan) = 0 := by
        rwa [map_mul, aeval_X, toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply] at hsum
      exact mul_dvd_mul_left X ((vectorMinpoly_dvd_iff H rRan s).mpr
        (eq_zero_of_ker_and_range hH hact (aeval_mem_range hr_ran s)))
    · have hq0 : q.eval 0 = 0 := by rw [hs]; simp
      have hμq := (vectorMinpoly_dvd_iff H rRan q).mp (hs ▸ dvd_mul_of_dvd_left
        (dvd_mul_left μ₁ X) s)
      rw [hq0, zero_smul, hμq, add_zero]
  have heq := Polynomial.eq_of_monic_of_associated (monic_vectorMinpoly H r₀)
    (monic_X.mul (monic_vectorMinpoly H rRan))
    (associated_of_dvd_dvd ((hdvd _).mpr dvd_rfl) ((hdvd _).mp dvd_rfl))
  refine ⟨heq, ?_⟩
  rw [vectorMinpolyDeg_def, posKrylovDeg_def, vectorMinpolyDeg_def, heq,
    Polynomial.natDegree_mul X_ne_zero (monic_vectorMinpoly H rRan).ne_zero]
  rw [natDegree_X, add_comm]

/-- For symmetric `H`, `posKrylovDeg H r₀ ≤ vectorMinpolyDeg H r₀`. -/
theorem posKrylovDeg_le_vectorMinpolyDeg {H : Matrix m m ℝ} (hH : H.IsSymm)
    (r₀ : EuclideanSpace ℝ m) : posKrylovDeg H r₀ ≤ vectorMinpolyDeg H r₀ := by
  by_cases hr₀ : r₀ ∈ LinearMap.range H.toEuclideanLin
  · exact (posKrylovDeg_eq_vectorMinpolyDeg_of_mem_range hr₀).le
  · have h := (vectorMinpoly_eq_X_mul_of_not_mem_range hH hr₀).2; omega

/-- Increasing CTA order by `1` strictly reduces residual norm whenever `H (F_t(r₀)) ≠ 0`. -/
theorem norm_ctaResidualStep_succ_lt_of_toEuclideanLin_ne_zero {H : Matrix m m ℝ}
    (hH : H.PosSemidef) {t : ℕ} {r₀ : EuclideanSpace ℝ m}
    (h : H.toEuclideanLin (ctaResidualStep H t r₀) ≠ 0) :
    ‖ctaResidualStep H (t + 1) r₀‖ < ‖ctaResidualStep H t r₀‖ := by
  let u := ctaResidualStep H t r₀; let p := ctaResidualPoly H 1 u * ctaResidualPoly H t r₀
  have hp : p ∈ Polynomial.residualPolySet ℝ (t + 1) :=
    Nat.add_comm 1 t ▸ mul_mem_residualPolySet (ctaResidualPoly_mem_residualPolySet H 1 u)
      (ctaResidualPoly_mem_residualPolySet H t r₀)
  have hev : (Polynomial.aeval H p).toEuclideanLin r₀ = ctaResidualStep H 1 u := by
    rw [show p = ctaResidualPoly H 1 u * ctaResidualPoly H t r₀ from rfl, map_mul, toEuclideanLin,
      toLpLin_mul_same, LinearMap.comp_apply, ← toEuclideanLin,
      aeval_ctaResidualPoly_toEuclideanLin, aeval_ctaResidualPoly_toEuclideanLin]
  exact (norm_ctaResidualStep_le_of_mem_residualPolySet H (t + 1) r₀ hp).trans_lt
    (hev ▸ norm_ctaResidualStep_one_lt_of_toEuclideanLin_ne_zero hH h)

/-- For symmetric `H`, `H (F_t(r₀)) = 0` (equivalently `F_t(r₀) = (I - H H⁺) r₀`) holds if and
only if `posKrylovDeg H r₀ ≤ t`. -/
theorem toEuclideanLin_ctaResidualStep_eq_zero_iff {H : Matrix m m ℝ} (hH : H.IsSymm)
    (r₀ : EuclideanSpace ℝ m) (t : ℕ) :
    (H.toEuclideanLin (ctaResidualStep H t r₀) = 0 ↔ posKrylovDeg H r₀ ≤ t) ∧
      (ctaResidualStep H t r₀ = (1 - H * H.pinv).toEuclideanLin r₀ ↔ posKrylovDeg H r₀ ≤ t) := by
  obtain ⟨hsplit, hr_ker, hr_ran, -⟩ := ker_range_decomp_of_isSymm hH r₀
  set rKer := (1 - H * H.pinv).toEuclideanLin r₀; set rRan := (H * H.pinv).toEuclideanLin r₀
  have hstep : ctaResidualStep H t r₀ = rKer + ctaResidualStep H t rRan := by
    conv_lhs => rw [hsplit]
    exact ctaResidualStep_add_left_of_toEuclideanLin_eq_zero hH hr_ker rRan t
  have hran_s : ctaResidualStep H t rRan ∈ LinearMap.range H.toEuclideanLin :=
    aeval_ctaResidualPoly_toEuclideanLin H t rRan ▸ aeval_mem_range hr_ran _
  refine ⟨?_, by rw [hstep, add_eq_left, posKrylovDeg_def,
    ctaResidualStep_eq_zero_iff_of_mem_range hH hr_ran t]⟩
  rw [hstep, map_add, hr_ker, zero_add, posKrylovDeg_def,
    ← ctaResidualStep_eq_zero_iff_of_mem_range hH hr_ran t]
  exact ⟨fun h0 ↦ eq_zero_of_ker_and_range hH h0 hran_s, fun h0 ↦ by rw [h0, map_zero]⟩

/-- Universal pointwise CTA residual strict decrease up to `posKrylovDeg` and stagnation at the
orthogonal kernel projection `(I - H H⁺) r₀` thereafter. -/
theorem norm_ctaResidualStep_strictAntiOn_posKrylovDeg {H : Matrix m m ℝ} (hH : H.PosSemidef)
    (r₀ : EuclideanSpace ℝ m) :
    (∀ ⦃t₁ t₂ : ℕ⦄, t₁ < t₂ → t₂ ≤ posKrylovDeg H r₀ →
        ‖ctaResidualStep H t₂ r₀‖ < ‖ctaResidualStep H t₁ r₀‖) ∧
      ∀ ⦃t : ℕ⦄, posKrylovDeg H r₀ ≤ t →
        ctaResidualStep H t r₀ = (1 - H * H.pinv).toEuclideanLin r₀ := by
  have hSymm := isSymm_of_psd hH
  refine ⟨fun t₁ t₂ ht₁₂ ht₂ ↦ ?_,
    fun t ht ↦ ((toEuclideanLin_ctaResidualStep_eq_zero_iff hSymm r₀ t).2).mpr ht⟩
  have hne : H.toEuclideanLin (ctaResidualStep H t₁ r₀) ≠ 0 := fun h0 ↦ by
    have hle := ((toEuclideanLin_ctaResidualStep_eq_zero_iff hSymm r₀ t₁).1).mp h0; omega
  exact (norm_ctaResidualStep_anti H r₀ (Nat.succ_le_of_lt ht₁₂)).trans_lt
    (norm_ctaResidualStep_succ_lt_of_toEuclideanLin_ne_zero hH hne)

/-- When `r₀ ∈ range H` and `H.PosSemidef`, `‖F_t(r₀)‖` strictly decreases up to
`vectorMinpolyDeg H r₀` and vanishes identically thereafter. -/
theorem norm_ctaResidualStep_strictAntiOn_of_mem_range {H : Matrix m m ℝ} (hH : H.PosSemidef)
    {r₀ : EuclideanSpace ℝ m} (hr₀ : r₀ ∈ LinearMap.range H.toEuclideanLin) :
    (∀ ⦃t₁ t₂ : ℕ⦄, t₁ < t₂ → t₂ ≤ vectorMinpolyDeg H r₀ →
        ‖ctaResidualStep H t₂ r₀‖ < ‖ctaResidualStep H t₁ r₀‖) ∧
      ∀ ⦃t : ℕ⦄, vectorMinpolyDeg H r₀ ≤ t → ctaResidualStep H t r₀ = 0 := by
  obtain ⟨hs, hc⟩ := norm_ctaResidualStep_strictAntiOn_posKrylovDeg hH r₀
  rw [posKrylovDeg_eq_vectorMinpolyDeg_of_mem_range hr₀] at hs hc
  refine ⟨hs, fun t ht ↦ (hc ht).trans ?_⟩
  rw [toEuclideanLin, map_sub, toLpLin_one, LinearMap.sub_apply, LinearMap.id_apply,
    ← toEuclideanLin, mul_pinv_of_mem_range hr₀, sub_self]

private lemma mem_range_iff_step_eq_zero {H : Matrix m m ℝ} (hH : H.IsSymm)
    (r₀ : EuclideanSpace ℝ m) :
    r₀ ∈ LinearMap.range H.toEuclideanLin ↔ ctaResidualStep H (vectorMinpolyDeg H r₀) r₀ = 0 := by
  rw [((toEuclideanLin_ctaResidualStep_eq_zero_iff hH r₀ (vectorMinpolyDeg H r₀)).2).mpr
    (posKrylovDeg_le_vectorMinpolyDeg hH r₀)]
  obtain ⟨hsplit, -, hr_ran, -⟩ := ker_range_decomp_of_isSymm hH r₀
  refine ⟨fun hm ↦ ?_, fun h0 ↦ by rw [h0, zero_add] at hsplit; exact hsplit ▸ hr_ran⟩
  rw [mul_pinv_of_mem_range hm] at hsplit; exact add_eq_right.mp hsplit.symm

private lemma exists_normal_sol (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) :
    ∃ x, (Aᵀ * A).toEuclideanLin x = Aᵀ.toEuclideanLin b :=
  ⟨A.pinv.toEuclideanLin b,
    isLeastSquaresSol_iff_transpose_normal_eq.mp (isLeastSquaresSol_pinv A b)⟩

/-- For positive semidefinite `A`, `A x = b` is solvable if and only if `F_s(r₀) = 0` at
`s = vectorMinpolyDeg A r₀`. -/
theorem exists_toEuclideanLin_eq_iff_ctaResidualStep_eq_zero_symm {A : Matrix m m ℝ}
    (hA : A.PosSemidef) (b x₀ : EuclideanSpace ℝ m) :
    (∃ x, A.toEuclideanLin x = b) ↔
      ctaResidualStep A (vectorMinpolyDeg A (A.linearResidual b x₀))
        (A.linearResidual b x₀) = 0 := by
  rw [← mem_range_iff_step_eq_zero (isSymm_of_psd hA)]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x - x₀, by rw [linearResidual_def, ← hx, map_sub]⟩,
    fun ⟨z, hz⟩ ↦ ⟨x₀ + z, by rw [map_add, hz, linearResidual_def, add_sub_cancel]⟩⟩

/-- For positive semidefinite `A`, the normal equation is solvable while `A x = b` is unsolvable
if and only if `F_s(r₀) ≠ 0` and `Aᵀ F_s(r₀) = 0` at `s = vectorMinpolyDeg A r₀`. -/
theorem normal_solvable_exclusively_iff_ctaResidualStep_symm {A : Matrix m m ℝ}
    (hA : A.PosSemidef) (b x₀ : EuclideanSpace ℝ m) :
    let r₀ := A.linearResidual b x₀; let s := vectorMinpolyDeg A r₀
    ((∃ x, (Aᵀ * A).toEuclideanLin x = Aᵀ.toEuclideanLin b) ∧ ¬ ∃ x, A.toEuclideanLin x = b) ↔
      ctaResidualStep A s r₀ ≠ 0 ∧ Aᵀ.toEuclideanLin (ctaResidualStep A s r₀) = 0 := by
  intro r₀ s; have hSymm := isSymm_of_psd hA
  have hAT : Aᵀ.toEuclideanLin (ctaResidualStep A s r₀) = 0 := by
    rw [hSymm.eq]; exact ((toEuclideanLin_ctaResidualStep_eq_zero_iff hSymm r₀ s).1).mpr
      (posKrylovDeg_le_vectorMinpolyDeg hSymm r₀)
  have hiff := exists_toEuclideanLin_eq_iff_ctaResidualStep_eq_zero_symm hA b x₀
  exact ⟨fun ⟨_, hns⟩ ↦ ⟨hiff.not.mp hns, hAT⟩,
    fun ⟨hne, _⟩ ↦ ⟨exists_normal_sol A b, hiff.not.mpr hne⟩⟩

private lemma range_mul_transpose_self_eq (A : Matrix m n ℝ) :
    LinearMap.range (A * Aᵀ).toEuclideanLin = LinearMap.range A.toEuclideanLin := by
  have hid : (A * Aᵀ) * A.pinvᵀ = A := by
    have hH : (A.pinv * A)ᵀ = A.pinv * A := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using (isHermitian_pinv_mul A).eq
    rw [Matrix.mul_assoc, ← transpose_mul, hH, ← Matrix.mul_assoc, mul_pinv_mul_self]
  ext y; refine ⟨fun ⟨w, hw⟩ ↦ ⟨Aᵀ.toEuclideanLin w, ?_⟩,
    fun ⟨u, hu⟩ ↦ ⟨A.pinvᵀ.toEuclideanLin u, ?_⟩⟩
  · simp only [← hw, toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
  · simp only [← hu, toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, hid]

/-- General `A x = b` is solvable if and only if `F_s(r₀) = 0` with respect to `H = A * Aᵀ` at
`s = vectorMinpolyDeg H r₀`. -/
theorem exists_toEuclideanLin_eq_iff_ctaResidualStep_eq_zero_gen (A : Matrix m n ℝ)
    (b : EuclideanSpace ℝ m) (x₀ : EuclideanSpace ℝ n) :
    (∃ x, A.toEuclideanLin x = b) ↔
      ctaResidualStep (A * Aᵀ) (vectorMinpolyDeg (A * Aᵀ) (A.linearResidual b x₀))
        (A.linearResidual b x₀) = 0 := by
  rw [← mem_range_iff_step_eq_zero (isSymm_of_psd (psd_mul_transpose A)),
    range_mul_transpose_self_eq]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x - x₀, by rw [linearResidual_def, ← hx, map_sub]⟩,
    fun ⟨z, hz⟩ ↦ ⟨x₀ + z, by rw [map_add, hz, linearResidual_def, add_sub_cancel]⟩⟩

/-- For rectangular `A`, the normal equation is solvable while `A x = b` is unsolvable if and only
if `F_s(r₀) ≠ 0` and `Aᵀ F_s(r₀) = 0` with respect to `H = A * Aᵀ`. -/
theorem normal_solvable_exclusively_iff_ctaResidualStep_gen (A : Matrix m n ℝ)
    (b : EuclideanSpace ℝ m) (x₀ : EuclideanSpace ℝ n) :
    let r₀ := A.linearResidual b x₀; let H := A * Aᵀ; let s := vectorMinpolyDeg H r₀
    ((∃ x, (Aᵀ * A).toEuclideanLin x = Aᵀ.toEuclideanLin b) ∧ ¬ ∃ x, A.toEuclideanLin x = b) ↔
      ctaResidualStep H s r₀ ≠ 0 ∧ Aᵀ.toEuclideanLin (ctaResidualStep H s r₀) = 0 := by
  intro r₀ H s; have hSymm := isSymm_of_psd (psd_mul_transpose A)
  have hAT : Aᵀ.toEuclideanLin (ctaResidualStep H s r₀) = 0 :=
    transpose_toEuclideanLin_eq_zero_of_mul_transpose_self
      (((toEuclideanLin_ctaResidualStep_eq_zero_iff hSymm r₀ s).1).mpr
        (posKrylovDeg_le_vectorMinpolyDeg hSymm r₀))
  have hiff := exists_toEuclideanLin_eq_iff_ctaResidualStep_eq_zero_gen A b x₀
  exact ⟨fun ⟨_, hns⟩ ↦ ⟨hiff.not.mp hns, hAT⟩,
    fun ⟨hne, _⟩ ↦ ⟨exists_normal_sol A b, hiff.not.mpr hne⟩⟩

omit [DecidableEq n] in
/-- Krylov degree bound `A.nnz * s + s ^ 3 ≤ (card m) ^ 2 * (card m + card n)`. -/
theorem nnz_mul_add_pow_three_vectorMinpolyDeg_le (A : Matrix m n ℝ) (H : Matrix m m ℝ)
    (r₀ : EuclideanSpace ℝ m) :
    let s := vectorMinpolyDeg H r₀
    A.nnz * s + s ^ 3 ≤ (Fintype.card m) ^ 2 * (Fintype.card m + Fintype.card n) := by
  intro s; have hs := vectorMinpolyDeg_le_card H r₀
  have h1 : A.nnz * s ≤ (Fintype.card m) ^ 2 * Fintype.card n :=
    (Nat.mul_le_mul A.nnz_le_card_mul hs).trans_eq (by ring)
  have h2 : s ^ 3 ≤ (Fintype.card m) ^ 2 * Fintype.card m :=
    (Nat.pow_le_pow_left hs 3).trans_eq (by ring)
  exact (Nat.add_le_add h1 h2).trans_eq (by ring)

omit [DecidableEq n] in
/-- Bound `ctaIterOps A (vectorMinpolyDeg H r₀) ≤ 2 * (card m) ^ 2 * (card m + card n)`. -/
theorem ctaIterOps_vectorMinpolyDeg_le (A : Matrix m n ℝ) (H : Matrix m m ℝ)
    (r₀ : EuclideanSpace ℝ m) :
    ctaIterOps A (vectorMinpolyDeg H r₀) ≤
      2 * (Fintype.card m) ^ 2 * (Fintype.card m + Fintype.card n) :=
  (ctaIterOps_le_two_mul A _).trans ((Nat.mul_le_mul_left 2
    (nnz_mul_add_pow_three_vectorMinpolyDeg_le A H r₀)).trans_eq (by ring))
end Main

/-- Concrete `Fin 2` counterexample to strict decrease at `s` when `A x = b` is unsolvable. -/
theorem exists_not_strictAnti_ctaResidualStep_of_unsolvable_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(1 : ℝ), 0]
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let r₀ : EuclideanSpace ℝ (Fin 2) := A.linearResidual b 0
    A.PosSemidef ∧ A * Aᵀ = A ∧ r₀ ≠ 0 ∧ ¬ (∃ x, A.toEuclideanLin x = b) ∧
      vectorMinpolyDeg A r₀ = 2 ∧ ‖ctaResidualStep A 1 r₀‖ = 1 ∧
      ‖ctaResidualStep A 2 r₀‖ = 1 ∧ ¬ (‖ctaResidualStep A 2 r₀‖ < ‖ctaResidualStep A 1 r₀‖) := by
  dsimp only; set A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(1 : ℝ), 0]
  set b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hAct : ∀ u v : ℝ, A.toEuclideanLin (WithLp.toLp 2 ![u, v]) = WithLp.toLp 2 ![u, 0] :=
    fun u v ↦ WithLp.ofLp_injective 2
      (by ext i; fin_cases i <;> simp [A, toLpLin_apply, mulVec_diagonal])
  have hAA : A * Aᵀ = A := by
    rw [diagonal_transpose, diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hSymm : A.IsSymm := isSymm_diagonal _
  have hunsolv : ¬ ∃ x, A.toEuclideanLin x = b := fun ⟨x, hx⟩ ↦ by
    simpa [A, b, toLpLin_apply, mulVec_diagonal] using congrArg (fun v ↦ v.ofLp 1) hx
  have hb_eq : b = e₁ + e₀ := WithLp.ofLp_injective 2 (by ext i; fin_cases i <;> simp [b, e₀, e₁])
  have he₁_k : A.toEuclideanLin e₁ = 0 :=
    (hAct 0 1).trans (WithLp.ofLp_injective 2 (by ext i; fin_cases i <;> simp))
  have he₀_1 : ctaResidualStep A 1 e₀ = 0 :=
    ctaResidualStep_one_of_eigenvector_ne_zero one_ne_zero (by simpa [e₀] using hAct 1 0)
  have he₀_2 : ctaResidualStep A 2 e₀ = 0 := norm_le_zero_iff.mp
    ((norm_ctaResidualStep_anti A e₀ (by decide : 1 ≤ 2)).trans_eq (by rw [he₀_1, norm_zero]))
  have hn_e₁ : ‖e₁‖ = 1 := by
    have hsq : ‖e₁‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e₁]
    nlinarith [norm_nonneg e₁]
  have hF1 : ‖ctaResidualStep A 1 b‖ = 1 := by
    rw [hb_eq, ctaResidualStep_add_left_of_toEuclideanLin_eq_zero hSymm he₁_k e₀ 1, he₀_1,
      add_zero, hn_e₁]
  have hF2 : ‖ctaResidualStep A 2 b‖ = 1 := by
    rw [hb_eq, ctaResidualStep_add_left_of_toEuclideanLin_eq_zero hSymm he₁_k e₀ 2, he₀_2,
      add_zero, hn_e₁]
  have hpos : posKrylovDeg A b ≠ 0 := fun h0 ↦ by
    have hAb := ((toEuclideanLin_ctaResidualStep_eq_zero_iff hSymm b 0).1).mpr h0.le
    rw [ctaResidualStep_zero_order, hAct 1 1] at hAb
    simpa using congrArg (fun v ↦ v.ofLp 0) hAb
  have hs : vectorMinpolyDeg A b = 2 := by
    have h1 := (vectorMinpoly_eq_X_mul_of_not_mem_range hSymm (fun ⟨x, hx⟩ ↦ hunsolv ⟨x, hx⟩)).2
    have h2 : vectorMinpolyDeg A b ≤ 2 := by simpa using vectorMinpolyDeg_le_card A b
    omega
  rw [linearResidual_zero_right A b]
  exact ⟨hAA ▸ psd_mul_transpose A, hAA,
    fun h0 ↦ by simpa [b] using congrArg (fun v ↦ v.ofLp 0) h0, hunsolv, hs, hF1, hF2,
    by rw [hF1, hF2]; exact lt_irrefl 1⟩

end Papers.arxiv_2304_12168
