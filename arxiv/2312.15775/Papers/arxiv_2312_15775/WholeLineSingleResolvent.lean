module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kamila Dębowska, Irina L. Nizhnik,
   "Spectral analysis of self-adjoint first order differential operators with nonlocal
   potentials", arXiv:2312.15775, https://arxiv.org/abs/2312.15775, DOI:
   https://doi.org/10.1007/s11253-025-02542-9. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_15775.PointMomentumEquiv
public import Papers.arxiv_2312_15775.WholeLineNonlocal

/-!
# Single-Potential Whole-Line Momentum Operators and Krein Resolvent Formulas

Formalization of Section 3 (`paper_DN_en_05.tex` lines 396–659) of `arXiv:2312.15775v1`:
* Theorem `thm2.4` (`(2.18)`–`(2.20)` and proof `(2.21)`–`(2.30d)`): self-adjointness of
  `singleMomentum v α` (`A(v, α)`), rank-at-most-2 resolvent perturbation `singleResolventCLM`
  over `pointResolventCLM`, Green's kernel `singleGreen`, `2 × 2` Krein matrix `singleGammaMatrix`
  and determinant `singleGammaDet`, conjugate symmetries `Γ*(z̄) = Γ(z)` and
  `conj(γ(z̄)) = γ(z) ≠ 0`, and large-`|Im z|` asymptotics `γ(±i y) → -1`.
* Theorem `thm2.5` (`(2.16d)`–`(2.20d)` and proof `(2.21d)`–`(2.24d)`): rank-at-most-2
  representation `singleFreeGreen` / `singleFreeResolventCLM` perturbing `freeGreen z (x - y)`
  under the repaired hypothesis `1 + e^{iα} ≠ 0`, plus an explicit counterexample at
  `v = 0, α = π, z = i` refuting the unguarded statement (**Erratum E2**).

## Main declarations

* `Papers.«arxiv-2312.15775».singleE1Lp`, `Papers.«arxiv-2312.15775».singleE2`,
  `Papers.«arxiv-2312.15775».singleE2Lp`, `Papers.«arxiv-2312.15775».singleGammaMatrix`,
  `Papers.«arxiv-2312.15775».singleGammaDet`, `Papers.«arxiv-2312.15775».singleGreen`,
  `Papers.«arxiv-2312.15775».singleResolventCLM`.
* `Papers.«arxiv-2312.15775».isSelfAdjoint_singleMomentum`,
  `Papers.«arxiv-2312.15775».singleGammaDet_ne_zero`,
  `Papers.«arxiv-2312.15775».singleMomentum_subInv_eq`,
  `Papers.«arxiv-2312.15775».singleMomentum_subInv_apply_ae`,
  `Papers.«arxiv-2312.15775».star_singleGreen_conj`.
* `Papers.«arxiv-2312.15775».singleFreeGammaMatrix`,
  `Papers.«arxiv-2312.15775».singleFreeGammaDet`,
  `Papers.«arxiv-2312.15775».singleFreeGreen`,
  `Papers.«arxiv-2312.15775».singleFreeResolventCLM`,
  `Papers.«arxiv-2312.15775».singleFreeGreen_eq_singleGreen`,
  `Papers.«arxiv-2312.15775».singleMomentum_subInv_eq_singleFreeResolventCLM`,
  `Papers.«arxiv-2312.15775».thm2_5_missing_hypothesis_counterexample`.

## Source correspondence

* Formalizes `paper_DN_en_05.tex` (`arXiv:2312.15775v1`, Section 3,
  lines 396–659): Theorem `thm2.4` (`(2.18)`–`(2.30d)`) and Theorem `thm2.5` (`(2.16d)`–`(2.24d)`).

## Formalization notes

* **Erratum E2 (Theorem `thm2.5`, `paper_DN_en_05.tex`, lines 563–597, `(2.20d)`)**: Theorem
  `thm2.5` states `(2.19d)`–`(2.20d)` for any $v \in L_2$ and any $\alpha \in \mathbb{R}$, but
  `(2.20d)` divides by $1 + e^{\pm i\alpha}$, which vanish when $1 + e^{i\alpha} = 0$
  ($\alpha \equiv \pi \pmod{2\pi}$). Repaired under `1 + Complex.exp (I * α) ≠ 0` and refuted at
  `v = 0, α = π, z = I` by `thm2_5_missing_hypothesis_counterexample`.
-/

public section

namespace Papers.arxiv_2312_15775

noncomputable section

open Complex Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology LinearPMap Matrix

private lemma exp_mul_exp_neg (a b : ℂ) : Complex.exp (a * b) * Complex.exp (-a * b) = 1 := by
  rw [← Complex.exp_add]; ring_nf; simp

private lemma exp_neg_I_mul_eq_inv (α : ℝ) :
    Complex.exp (-I * α) = (Complex.exp (I * α))⁻¹ := by
  rw [show -I * (α : ℂ) = -(I * (α : ℂ)) by ring, Complex.exp_neg]

private lemma star_exp_I_mul (α : ℝ) : star (Complex.exp (I * α)) = Complex.exp (-I * α) := by
  rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]

private lemma star_exp_neg_I_mul (α : ℝ) : star (Complex.exp (-I * α)) = Complex.exp (I * α) := by
  rw [Complex.star_def, ← Complex.exp_conj]; simp [Complex.conj_I]

private lemma star_inner (x y : L2Real) : star ⟪x, y⟫_ℂ = ⟪y, x⟫_ℂ := inner_conj_symm y x
private lemma star_I : star (I : ℂ) = -I := Complex.conj_I
private lemma I_pow_two : (I : ℂ) ^ 2 = -1 := Complex.I_sq

private lemma finrank_range_rankTwo_le_two (T : L2Real →L[ℂ] L2Real) (u₀ u₁ : L2Real)
    (hT : ∀ h, ∃ c₀ c₁ : ℂ, T h = c₀ • u₀ + c₁ • u₁) :
    Module.finrank ℂ (LinearMap.range (T : L2Real →ₗ[ℂ] L2Real)) ≤ 2 := by
  classical
  let F : Finset L2Real := {u₀, u₁}
  let S : Submodule ℂ L2Real := Submodule.span ℂ (F : Set L2Real)
  have _ : Module.Finite ℂ S := FiniteDimensional.span_of_finite ℂ F.finite_toSet
  have hle : LinearMap.range (T : L2Real →ₗ[ℂ] L2Real) ≤ S := by
    rintro _ ⟨h, rfl⟩; obtain ⟨c₀, c₁, heq⟩ := hT h; change T h ∈ S; rw [heq]
    exact S.add_mem (S.smul_mem _ (Submodule.subset_span (by simp [F])))
      (S.smul_mem _ (Submodule.subset_span (by simp [F])))
  exact (Submodule.finrank_mono hle).trans
    ((finrank_span_le_card (F : Set L2Real)).trans (by simpa [F] using Finset.card_le_two))

private lemma rankTwoKernel_apply_ae {R₀ : L2Real →L[ℂ] L2Real} {K₀ : ℝ → ℝ → ℂ}
    (γinv : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) {uLp vLp : Fin 2 → L2Real}
    {uFn vFn : Fin 2 → ℝ → ℂ} {h : L2Real}
    (hint₀ : ∀ x, Integrable (fun y : ℝ ↦ K₀ x y * (h : ℝ → ℂ) y) volume)
    (hR₀ : ((R₀ h : L2Real) : ℝ → ℂ) =ᵐ[volume] fun x ↦ ∫ y : ℝ, K₀ x y * (h : ℝ → ℂ) y)
    (hu : ∀ j, (uLp j : ℝ → ℂ) =ᵐ[volume] uFn j)
    (hv : ∀ k, (vLp k : ℝ → ℂ) =ᵐ[volume] vFn k) :
    (((R₀ h + γinv • ∑ j : Fin 2, ∑ k : Fin 2, (M j k * ⟪vLp k, h⟫_ℂ) • uLp j : L2Real) :
        ℝ → ℂ)) =ᵐ[volume]
      fun x ↦ ∫ y : ℝ, (K₀ x y +
        γinv * ∑ j : Fin 2, ∑ k : Fin 2, uFn j x * M j k * star (vFn k y)) * (h : ℝ → ℂ) y := by
  have hinner (k : Fin 2) : ⟪vLp k, h⟫_ℂ = ∫ y : ℝ, star (vFn k y) * (h : ℝ → ℂ) y ∧
      Integrable (fun y : ℝ ↦ star (vFn k y) * (h : ℝ → ℂ) y) volume := by
    have hi0 : Integrable (fun y : ℝ ↦ star ((vLp k : ℝ → ℂ) y) * (h : ℝ → ℂ) y) volume :=
      ((Lp.memLp (vLp k)).star.integrable_mul (Lp.memLp h)).congr (.of_forall fun _ ↦ rfl)
    refine ⟨?_, hi0.congr ((hv k).mono fun y hy ↦ by dsimp only; rw [hy])⟩
    rw [← integral_mul_star_eq_inner]
    exact integral_congr_ae ((hv k).mono fun y hy ↦ by dsimp only; rw [hy, mul_comm])
  obtain ⟨hb0, hi0⟩ := hinner 0; obtain ⟨hb1, hi1⟩ := hinner 1
  let c0 : ℂ := γinv * (M 0 0 * ⟪vLp 0, h⟫_ℂ + M 0 1 * ⟪vLp 1, h⟫_ℂ)
  let c1 : ℂ := γinv * (M 1 0 * ⟪vLp 0, h⟫_ℂ + M 1 1 * ⟪vLp 1, h⟫_ℂ)
  have hdec : R₀ h + γinv • ∑ j : Fin 2, ∑ k : Fin 2, (M j k * ⟪vLp k, h⟫_ℂ) • uLp j =
      R₀ h + c0 • uLp 0 + c1 • uLp 1 := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; dsimp only [c0, c1]; module
  rw [hdec]
  filter_upwards [Lp.coeFn_add (R₀ h + c0 • uLp 0) (c1 • uLp 1),
    Lp.coeFn_add (R₀ h) (c0 • uLp 0), Lp.coeFn_smul c0 (uLp 0), Lp.coeFn_smul c1 (uLp 1),
    hR₀, hu 0, hu 1] with x hx1 hx2 hx3 hx4 hx5 hx6 hx7
  rw [hx1, Pi.add_apply, hx2, Pi.add_apply, hx3, Pi.smul_apply, smul_eq_mul,
    hx4, Pi.smul_apply, smul_eq_mul, hx5, hx6, hx7]
  dsimp only [c0, c1]; rw [hb0, hb1]
  set I0 := ∫ y : ℝ, star (vFn 0 y) * (h : ℝ → ℂ) y
  set I1 := ∫ y : ℝ, star (vFn 1 y) * (h : ℝ → ℂ) y
  set a0 : ℂ := γinv * (M 0 0 * uFn 0 x + M 1 0 * uFn 1 x)
  set a1 : ℂ := γinv * (M 0 1 * uFn 0 x + M 1 1 * uFn 1 x)
  have ha0 : Integrable (fun y : ℝ ↦ a0 * (star (vFn 0 y) * (h : ℝ → ℂ) y)) volume :=
    hi0.const_mul a0
  have ha1 : Integrable (fun y : ℝ ↦ a1 * (star (vFn 1 y) * (h : ℝ → ℂ) y)) volume :=
    hi1.const_mul a1
  have hpert : Integrable (fun y : ℝ ↦
      (γinv * ∑ j : Fin 2, ∑ k : Fin 2, uFn j x * M j k * star (vFn k y)) * (h : ℝ → ℂ) y)
      volume := (ha0.add ha1).congr (.of_forall fun y ↦ by
    dsimp only [Pi.add_apply, a0, a1]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; ring)
  have hsum : γinv * (M 0 0 * I0 + M 0 1 * I1) * uFn 0 x +
        γinv * (M 1 0 * I0 + M 1 1 * I1) * uFn 1 x =
      ∫ y : ℝ, (γinv * ∑ j : Fin 2, ∑ k : Fin 2, uFn j x * M j k * star (vFn k y)) *
        (h : ℝ → ℂ) y := by
    calc _ = a0 * I0 + a1 * I1 := by dsimp only [a0, a1]; ring
      _ = ∫ y : ℝ, (a0 * (star (vFn 0 y) * (h : ℝ → ℂ) y) +
            a1 * (star (vFn 1 y) * (h : ℝ → ℂ) y)) := by
          rw [← integral_const_mul, ← integral_const_mul, ← integral_add ha0 ha1]
      _ = _ := integral_congr_ae (.of_forall fun y ↦ by
          dsimp only [a0, a1]; rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; ring)
  rw [add_assoc, hsum, ← integral_add (hint₀ x) hpert]
  exact integral_congr_ae (.of_forall fun y ↦ by dsimp only [Pi.add_apply]; ring)

/-! ### Auxiliary kernels, `L²` classes `E₁, E₂`, and `pointResolventCLM` trace/adjoint bridges -/

section PointResolventBridges

/-- Conjugate symmetry `conj(G_{z̄}(y, x; α)) = G_z(x, y; α)` of `pointGreen`. -/
theorem star_pointGreen_conj (z : ℂ) (α : ℝ) (x y : ℝ) :
    star (pointGreen (star z) α y x) = pointGreen z α x y := by
  rw [pointGreen_def, pointGreen_def, star_add, star_mul, star_mul,
    star_freeGreen_conj z (y - x), star_star, star_star, star_pointBeta_conj z α,
    show -(y - x) = x - y by ring]; ring

/-- Integrability of `y ↦ pointGreen z α x y * h(y)` for every `z : ℂ`, `α : ℝ`, `h : L2Real`,
and `x : ℝ`. -/
theorem integrable_pointGreen_mul (z : ℂ) (α : ℝ) (h : L2Real) (x : ℝ) :
    Integrable (fun y : ℝ ↦ pointGreen z α x y * (h : ℝ → ℂ) y) volume := by
  have hint_star := ((memLp_freeGreen (star z)).star).integrable_mul (Lp.memLp h)
  refine ((integrable_freeGreen_sub_mul z h x).add
    ((hint_star.const_mul (freeGreen z x * pointBeta z α)).congr (.of_forall fun y ↦ by
      dsimp only [Pi.mul_apply, Pi.star_apply]))).congr (.of_forall fun y ↦ ?_)
  dsimp only [Pi.add_apply]; rw [pointGreen_def]; ring

/-- For nonreal `z`, `pointResolventCLM z α f` belongs to `H¹(ℝ \ {0})`. -/
theorem pointResolventCLM_mem_h1Split {z : ℂ} (hz : z.im ≠ 0) (α : ℝ) (f : L2Real) :
    pointResolventCLM z α f ∈ h1SplitSubmodule :=
  ((mem_pointMomentum_domain_iff α).1 (pointResolventCLM_mem_domain hz α f)).1

/-- The `L²(ℝ; ℂ)` class `E₁(·, z) = w(z, α) g_z` of `pointE1 z α` (`paper_DN_en_05.tex`
`(2.19)`), totalized to `0` on `z.im = 0`. -/
def singleE1Lp (z : ℂ) (α : ℝ) : L2Real := pointW z α • freeGreenLp z

/-- Definitional unfolding of `singleE1Lp`. -/
theorem singleE1Lp_def (z : ℂ) (α : ℝ) : singleE1Lp z α = pointW z α • freeGreenLp z := by rfl

/-- `singleE1Lp z α` coincides with `(pointE1_memLp z α).toLp (pointE1 z α)`. -/
theorem singleE1Lp_eq_toLp (z : ℂ) (α : ℝ) :
    (pointE1_memLp z α).toLp (pointE1 z α) = singleE1Lp z α := Lp.ext <| by
  rw [singleE1Lp_def]
  filter_upwards [(pointE1_memLp z α).coeFn_toLp, Lp.coeFn_smul (pointW z α) (freeGreenLp z),
    coeFn_freeGreenLp z] with x h1 h2 h3
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, pointE1_def]; ring

/-- `singleE1Lp z α` agrees almost everywhere with `pointE1 z α`. -/
theorem coeFn_singleE1Lp (z : ℂ) (α : ℝ) :
    (singleE1Lp z α : ℝ → ℂ) =ᵐ[volume] pointE1 z α := by
  rw [singleE1Lp_def]
  filter_upwards [Lp.coeFn_smul (pointW z α) (freeGreenLp z), coeFn_freeGreenLp z] with x h1 h2
  rw [h1, Pi.smul_apply, smul_eq_mul, h2, pointE1_def]; ring

/-- For nonreal `z`, `singleE1Lp z α` belongs to `H¹(ℝ \ {0})`. -/
theorem singleE1Lp_mem_h1Split {z : ℂ} (hz : z.im ≠ 0) (α : ℝ) :
    singleE1Lp z α ∈ h1SplitSubmodule := by
  rw [← singleE1Lp_eq_toLp z α]; exact pointE1_mem_h1Split hz α

/-- Jump relation `E₁(-0, z) - e^{-iα} E₁(+0, z) = i` on `singleE1Lp z α`. -/
theorem singleE1Lp_jump {z : ℂ} (hz : z.im ≠ 0) (α : ℝ) :
    splitTraceMinus ⟨singleE1Lp z α, singleE1Lp_mem_h1Split hz α⟩ -
      Complex.exp (-I * α) *
        splitTracePlus ⟨singleE1Lp z α, singleE1Lp_mem_h1Split hz α⟩ = I := by
  rw [show (⟨singleE1Lp z α, singleE1Lp_mem_h1Split hz α⟩ : h1SplitSubmodule) =
    ⟨(pointE1_memLp z α).toLp (pointE1 z α), pointE1_mem_h1Split hz α⟩ from
    Subtype.ext (singleE1Lp_eq_toLp z α).symm]
  exact pointE1_jump hz α

/-- Weighted average trace `(1/2)(E₁(-0, z) + e^{-iα} E₁(+0, z)) = (i/2) sign(Im z)` on
`singleE1Lp z α`. -/
theorem singleE1Lp_avg_trace {z : ℂ} (hz : z.im ≠ 0) (α : ℝ) :
    (1 / 2 : ℂ) * (splitTraceMinus ⟨singleE1Lp z α, singleE1Lp_mem_h1Split hz α⟩ +
      Complex.exp (-I * α) *
        splitTracePlus ⟨singleE1Lp z α, singleE1Lp_mem_h1Split hz α⟩) =
      (I / 2) * (if 0 < z.im then 1 else -1) := by
  rw [show (⟨singleE1Lp z α, singleE1Lp_mem_h1Split hz α⟩ : h1SplitSubmodule) =
    ⟨(pointE1_memLp z α).toLp (pointE1 z α), pointE1_mem_h1Split hz α⟩ from
    Subtype.ext (singleE1Lp_eq_toLp z α).symm]
  exact pointE1_avg_trace hz α

/-- Weak derivative `(i d/dx - z) E₁(·, z) = 0` on `ℝ \ {0}` for nonreal `z`. -/
theorem splitWeakDeriv_singleE1Lp {z : ℂ} (hz : z.im ≠ 0) (α : ℝ) :
    I • splitWeakDeriv ⟨singleE1Lp z α, singleE1Lp_mem_h1Split hz α⟩ = z • singleE1Lp z α := by
  rw [show (⟨singleE1Lp z α, singleE1Lp_mem_h1Split hz α⟩ : h1SplitSubmodule) =
      pointW z α • ⟨freeGreenLp z, freeGreenLp_mem_h1Split hz⟩ from
      Subtype.ext (singleE1Lp_def z α),
    map_smul, splitWeakDeriv_freeGreenLp hz, singleE1Lp_def, smul_smul, smul_smul, smul_smul]
  congr 1; linear_combination -pointW z α * z * Complex.I_mul_I

/-- Pointwise function `E₂(x, z) = ∫ G_z(x, y; α) v(y) dy` (`paper_DN_en_05.tex` `(2.19)`). -/
def singleE2 (z : ℂ) (v : L2Real) (α : ℝ) (x : ℝ) : ℂ :=
  ∫ y : ℝ, pointGreen z α x y * (v : ℝ → ℂ) y

/-- Definitional unfolding of `singleE2`. -/
theorem singleE2_def (z : ℂ) (v : L2Real) (α : ℝ) (x : ℝ) :
    singleE2 z v α x = ∫ y : ℝ, pointGreen z α x y * (v : ℝ → ℂ) y := by rfl

/-- The `L²(ℝ; ℂ)` class `E₂(·, z) = (D_α - z I)⁻¹ v` (`paper_DN_en_05.tex` `(2.19)`). -/
def singleE2Lp (z : ℂ) (v : L2Real) (α : ℝ) : L2Real := pointResolventCLM z α v

/-- Definitional unfolding of `singleE2Lp`. -/
theorem singleE2Lp_def (z : ℂ) (v : L2Real) (α : ℝ) :
    singleE2Lp z v α = pointResolventCLM z α v := by rfl

/-- `singleE2Lp z v α` agrees almost everywhere with `singleE2 z v α`. -/
theorem coeFn_singleE2Lp (z : ℂ) (v : L2Real) (α : ℝ) :
    (singleE2Lp z v α : ℝ → ℂ) =ᵐ[volume] singleE2 z v α := pointResolventCLM_apply_ae z α v

/-- Indexed pointwise basis `E_j(x, z)` (`j : Fin 2`, `0 ↔ E₁`, `1 ↔ E₂`) for `(2.19)`. -/
def singleE (j : Fin 2) (z : ℂ) (v : L2Real) (α : ℝ) : ℝ → ℂ := ![pointE1 z α, singleE2 z v α] j

/-- Indexed `L²` basis `E_j(·, z)` (`j : Fin 2`, `0 ↔ E₁`, `1 ↔ E₂`) for `(2.19)`. -/
def singleELp (j : Fin 2) (z : ℂ) (v : L2Real) (α : ℝ) : L2Real :=
  ![singleE1Lp z α, singleE2Lp z v α] j

@[simp, grind =] theorem singleE_zero (z : ℂ) (v : L2Real) (α : ℝ) :
    singleE 0 z v α = pointE1 z α := by rfl
@[simp, grind =] theorem singleE_one (z : ℂ) (v : L2Real) (α : ℝ) :
    singleE 1 z v α = singleE2 z v α := by rfl
@[simp, grind =] theorem singleELp_zero (z : ℂ) (v : L2Real) (α : ℝ) :
    singleELp 0 z v α = singleE1Lp z α := by rfl
@[simp, grind =] theorem singleELp_one (z : ℂ) (v : L2Real) (α : ℝ) :
    singleELp 1 z v α = singleE2Lp z v α := by rfl

/-- `singleELp j z v α` agrees almost everywhere with `singleE j z v α`. -/
theorem coeFn_singleELp (z : ℂ) (j : Fin 2) (v : L2Real) (α : ℝ) :
    (singleELp j z v α : ℝ → ℂ) =ᵐ[volume] singleE j z v α := by
  fin_cases j
  · exact coeFn_singleE1Lp z α
  · exact coeFn_singleE2Lp z v α

/-- Rank-one decomposition of `pointResolventCLM z α` over `freeResolventCLM z`. -/
theorem pointResolventCLM_eq_freeResolventCLM_add (z : ℂ) (α : ℝ) :
    pointResolventCLM z α = freeResolventCLM z +
      pointBeta z α • (innerSL ℂ (freeGreenLp (star z))).smulRight (freeGreenLp z) := by
  ext1 h; apply Lp.ext
  let S : L2Real := (innerSL ℂ (freeGreenLp (star z))).smulRight (freeGreenLp z) h
  filter_upwards [pointResolventCLM_apply_ae z α h,
    Lp.coeFn_add (freeResolventCLM z h) (pointBeta z α • S), Lp.coeFn_smul (pointBeta z α) S,
    Lp.coeFn_smul ⟪freeGreenLp (star z), h⟫_ℂ (freeGreenLp z),
    freeResolventCLM_apply_ae z h, coeFn_freeGreenLp z] with x hx0 hx1 hx2 hx3 hx4 hx5
  change _ = (freeResolventCLM z h + pointBeta z α • S : L2Real) x
  rw [hx0, hx1, Pi.add_apply, hx2, Pi.smul_apply, smul_eq_mul,
    show S = ⟪freeGreenLp (star z), h⟫_ℂ • freeGreenLp z from rfl,
    hx4, hx3, Pi.smul_apply, smul_eq_mul, hx5, inner_freeGreenLp_star_eq]
  have hint_star := ((memLp_freeGreen (star z)).star).integrable_mul (Lp.memLp h)
  rw [show pointBeta z α * ((∫ y : ℝ, star (freeGreen (star z) y) * (h : ℝ → ℂ) y) *
        freeGreen z x) =
      (freeGreen z x * pointBeta z α) * ∫ y : ℝ, star (freeGreen (star z) y) * (h : ℝ → ℂ) y by
        ring,
    ← MeasureTheory.integral_const_mul,
    ← integral_add (integrable_freeGreen_sub_mul z h x)
      ((hint_star.const_mul (freeGreen z x * pointBeta z α)).congr (.of_forall fun y ↦ by
        dsimp only [Pi.mul_apply, Pi.star_apply]))]
  exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; rw [pointGreen_def]; ring)

/-- Left trace `(R_α(z) f)(-0) = ⟨f, E₁(·, z̄)⟩_{L²} = ⟪singleE1Lp (star z) α, f⟫_ℂ`. -/
theorem splitTraceMinus_pointResolventCLM {z : ℂ} (hz : z.im ≠ 0) (α : ℝ) (f : L2Real) :
    splitTraceMinus ⟨pointResolventCLM z α f, pointResolventCLM_mem_h1Split hz α f⟩ =
      ⟪singleE1Lp (star z) α, f⟫_ℂ := by
  have hfree_dom := freeResolventCLM_mem_domain hz f
  have hfree_split := h1RealSubmodule_le_h1SplitSubmodule hfree_dom
  have htr_free : splitTraceMinus ⟨freeResolventCLM z f, hfree_split⟩ =
      ⟪freeGreenLp (star z), f⟫_ℂ := by
    rw [splitTraceMinus_eq_realRep_zero ⟨_, hfree_dom⟩, freeResolventCLM_realRep_zero hz f,
      inner_freeGreenLp_star_eq z f]
    exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; rw [star_freeGreen_conj z y])
  have hdec : pointResolventCLM z α f = freeResolventCLM z f +
      (pointBeta z α * ⟪freeGreenLp (star z), f⟫_ℂ) • freeGreenLp z := by
    rw [pointResolventCLM_eq_freeResolventCLM_add z α]; simp [smul_smul]
  have hsub : (⟨pointResolventCLM z α f, pointResolventCLM_mem_h1Split hz α f⟩ :
      h1SplitSubmodule) = ⟨freeResolventCLM z f, hfree_split⟩ +
        (pointBeta z α * ⟪freeGreenLp (star z), f⟫_ℂ) •
          ⟨freeGreenLp z, freeGreenLp_mem_h1Split hz⟩ := Subtype.ext hdec
  rw [hsub, map_add, map_smul, smul_eq_mul, htr_free, freeGreenLp_traceMinus hz,
    singleE1Lp_def, inner_smul_left, ← Complex.star_def]
  rcases hz.lt_or_gt with hneg | hpos
  · have hspos : 0 < (star z).im := by simp [hneg]
    rw [ite_eq_right (not_lt.2 hneg.le), pointW_apply_pos hspos, star_one, mul_zero, add_zero,
      one_mul]
  · have hsneg : (star z).im < 0 := by simp [hpos]
    rw [ite_eq_left hpos, pointBeta_apply_pos hpos, pointW_apply_neg hsneg, star_exp_I_mul,
      show I * (1 - Complex.exp (-I * α)) * ⟪freeGreenLp (star z), f⟫_ℂ * I =
        (I * I) * (1 - Complex.exp (-I * α)) * ⟪freeGreenLp (star z), f⟫_ℂ by ring,
      Complex.I_mul_I]; ring

/-- Weighted boundary average `(1/2)((R_α(z) f)(-0) + e^{-iα} (R_α(z) f)(+0)) =
⟪singleE1Lp (star z) α, f⟫_ℂ` (`paper_DN_en_05.tex` line 500). -/
theorem avgTrace_pointResolventCLM {z : ℂ} (hz : z.im ≠ 0) (α : ℝ) (f : L2Real) :
    (1 / 2 : ℂ) *
      (splitTraceMinus ⟨pointResolventCLM z α f, pointResolventCLM_mem_h1Split hz α f⟩ +
        Complex.exp (-I * α) *
          splitTracePlus ⟨pointResolventCLM z α f, pointResolventCLM_mem_h1Split hz α f⟩) =
      ⟪singleE1Lp (star z) α, f⟫_ℂ := by
  have hbc := ((mem_pointMomentum_domain_iff α).1 (pointResolventCLM_mem_domain hz α f)).2
  have h1 : Complex.exp (-I * α) *
      splitTracePlus ⟨pointResolventCLM z α f, pointResolventCLM_mem_h1Split hz α f⟩ =
      splitTraceMinus ⟨pointResolventCLM z α f, pointResolventCLM_mem_h1Split hz α f⟩ := by
    rw [hbc, ← mul_assoc, mul_comm (Complex.exp (-I * α)), exp_mul_exp_neg I α, one_mul]
  rw [h1, ← splitTraceMinus_pointResolventCLM hz α f]; ring

/-- Adjoint pairing `⟪pointResolventCLM (star z) α u, w⟫_ℂ = ⟪u, pointResolventCLM z α w⟫_ℂ`
for nonreal `z`. -/
theorem inner_pointResolventCLM_star {z : ℂ} (hz : z.im ≠ 0) (α : ℝ) (u w : L2Real) :
    ⟪pointResolventCLM (star z) α u, w⟫_ℂ = ⟪u, pointResolventCLM z α w⟫_ℂ := by
  have hsz : (star z).im ≠ 0 := by simp [hz]
  let φ : (pointMomentum α).domain :=
    ⟨pointResolventCLM (star z) α u, pointResolventCLM_mem_domain hsz α u⟩
  let ψ : (pointMomentum α).domain :=
    ⟨pointResolventCLM z α w, pointResolventCLM_mem_domain hz α w⟩
  have hu : pointMomentum α φ - star z • (φ : L2Real) = u :=
    pointMomentum_apply_pointResolventCLM_sub hsz α u
  have hw : pointMomentum α ψ - z • (ψ : L2Real) = w :=
    pointMomentum_apply_pointResolventCLM_sub hz α w
  have hsym : ⟪(φ : L2Real), pointMomentum α ψ⟫_ℂ = ⟪pointMomentum α φ, (ψ : L2Real)⟫_ℂ := by
    simpa only [inner_conj_symm] using
      congrArg (starRingEnd ℂ) (isFormalAdjoint_pointMomentum α ψ φ)
  calc ⟪(φ : L2Real), w⟫_ℂ
      = ⟪(φ : L2Real), pointMomentum α ψ - z • (ψ : L2Real)⟫_ℂ := by rw [hw]
    _ = ⟪(φ : L2Real), pointMomentum α ψ⟫_ℂ - z * ⟪(φ : L2Real), (ψ : L2Real)⟫_ℂ := by
        rw [inner_sub_right, inner_smul_right]
    _ = ⟪pointMomentum α φ - star z • (φ : L2Real), (ψ : L2Real)⟫_ℂ := by
        rw [inner_sub_left, inner_smul_left, ← Complex.star_def, star_star, hsym]
    _ = ⟪u, (ψ : L2Real)⟫_ℂ := by rw [hu]

/-- Adjoint pairing `⟪freeResolventCLM (star z) u, w⟫_ℂ = ⟪u, freeResolventCLM z w⟫_ℂ` for
nonreal `z`. -/
theorem inner_freeResolventCLM_star {z : ℂ} (hz : z.im ≠ 0) (u w : L2Real) :
    ⟪freeResolventCLM (star z) u, w⟫_ℂ = ⟪u, freeResolventCLM z w⟫_ℂ := by
  have h0 := inner_pointResolventCLM_star hz 0 u w
  have heq (ζ : ℂ) (hζ : ζ.im ≠ 0) : pointResolventCLM ζ 0 = freeResolventCLM ζ := by
    rw [← pointMomentum_subInv_eq hζ 0, pointMomentum_zero, freeMomentum_subInv_eq hζ]
  rwa [heq (star z) (by simp [hz]), heq z hz] at h0

end PointResolventBridges

/-! ### Theorem 2.4: self-adjointness and Krein resolvent of `singleMomentum v α` -/

section SinglePotentialResolvent

/-- The `2 × 2` Krein matrix `Γ(z) = ‖γ_{jk}(z)‖` for `singleMomentum v α`
(`paper_DN_en_05.tex` `(2.20)`):
`Γ 0 0 = -⟪v, singleE2Lp z v α⟫_ℂ`, `Γ 0 1 = 1 + ⟪singleE1Lp (star z) α, v⟫_ℂ`,
`Γ 1 0 = 1 + ⟪v, singleE1Lp z α⟫_ℂ`, `Γ 1 1 = -(i / 2) sign(Im z)`. -/
def singleGammaMatrix (z : ℂ) (v : L2Real) (α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-⟪v, singleE2Lp z v α⟫_ℂ, 1 + ⟪singleE1Lp (star z) α, v⟫_ℂ;
     1 + ⟪v, singleE1Lp z α⟫_ℂ,
       -(I / 2) * (if 0 < z.im then 1 else if z.im < 0 then -1 else 0)]

/-- Definitional unfolding of `singleGammaMatrix`. -/
theorem singleGammaMatrix_def (z : ℂ) (v : L2Real) (α : ℝ) :
    singleGammaMatrix z v α =
      !![-⟪v, singleE2Lp z v α⟫_ℂ, 1 + ⟪singleE1Lp (star z) α, v⟫_ℂ;
         1 + ⟪v, singleE1Lp z α⟫_ℂ,
           -(I / 2) * (if 0 < z.im then 1 else if z.im < 0 then -1 else 0)] := by rfl

/-- Krein determinant `γ(z) = det Γ(z)` (`paper_DN_en_05.tex` `(2.20)`). -/
def singleGammaDet (z : ℂ) (v : L2Real) (α : ℝ) : ℂ := (singleGammaMatrix z v α).det

/-- Definitional unfolding of `singleGammaDet`. -/
theorem singleGammaDet_def (z : ℂ) (v : L2Real) (α : ℝ) :
    singleGammaDet z v α = (singleGammaMatrix z v α).det := by rfl

/-- Explicit expanded formula `(2.20)` for `singleGammaDet z v α`. -/
theorem singleGammaDet_eq (z : ℂ) (v : L2Real) (α : ℝ) :
    singleGammaDet z v α =
      (I / 2) * (if 0 < z.im then 1 else if z.im < 0 then -1 else 0) *
          ⟪v, singleE2Lp z v α⟫_ℂ -
        (1 + ⟪v, singleE1Lp z α⟫_ℂ) * (1 + ⟪singleE1Lp (star z) α, v⟫_ℂ) := by
  rw [singleGammaDet_def, singleGammaMatrix_def, Matrix.det_fin_two_of]; ring

/-- **Conjugate-transpose symmetry `Γ*(z̄) = Γ(z)`** (`paper_DN_en_05.tex` line 431). -/
theorem conjTranspose_singleGammaMatrix {z : ℂ} (hz : z.im ≠ 0) (v : L2Real) (α : ℝ) :
    (singleGammaMatrix (star z) v α).conjTranspose = singleGammaMatrix z v α := by
  ext i j
  rw [Matrix.conjTranspose_apply, singleGammaMatrix_def, singleGammaMatrix_def]
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Matrix.of_apply, Matrix.cons_val_zero, star_neg, star_inner,
      singleE2Lp_def, inner_pointResolventCLM_star hz α v v]
  · simp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, star_add, star_one, star_inner]
  · simp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, star_star, star_add, star_one, star_inner]
  · simp only [Fin.mk_one, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    rcases hz.lt_or_gt with hneg | hpos
    · have hspos : 0 < (star z).im := by simp [hneg]
      rw [ite_eq_left hspos, ite_eq_right (not_lt.2 hneg.le), ite_eq_left hneg, star_mul,
        star_neg, star_div₀, star_I, star_ofNat, star_one]; ring
    · have hsneg : (star z).im < 0 := by simp [hpos]
      rw [ite_eq_right (not_lt.2 hsneg.le), ite_eq_left hsneg, ite_eq_left hpos, star_mul,
        star_neg, star_neg, star_div₀, star_I, star_ofNat, star_one]; ring

/-- **Determinant symmetry `conj(γ(z̄)) = γ(z)`** (`paper_DN_en_05.tex` line 432). -/
theorem star_singleGammaDet {z : ℂ} (hz : z.im ≠ 0) (v : L2Real) (α : ℝ) :
    star (singleGammaDet (star z) v α) = singleGammaDet z v α := by
  rw [singleGammaDet_def, ← Matrix.det_conjTranspose, conjTranspose_singleGammaMatrix hz v α,
    singleGammaDet_def]

/-- Green's kernel `G_z(x, y; v, α)` of `(singleMomentum v α - z I)⁻¹` (`paper_DN_en_05.tex`
`(2.19)`). -/
def singleGreen (z : ℂ) (v : L2Real) (α : ℝ) (x y : ℝ) : ℂ :=
  pointGreen z α x y +
    (singleGammaDet z v α)⁻¹ *
      ∑ j : Fin 2, ∑ k : Fin 2,
        singleE j z v α x * singleGammaMatrix z v α j k * star (singleE k (star z) v α y)

/-- Definitional unfolding of `singleGreen`. -/
theorem singleGreen_def (z : ℂ) (v : L2Real) (α : ℝ) (x y : ℝ) :
    singleGreen z v α x y =
      pointGreen z α x y +
        (singleGammaDet z v α)⁻¹ *
          ∑ j : Fin 2, ∑ k : Fin 2,
            singleE j z v α x * singleGammaMatrix z v α j k *
              star (singleE k (star z) v α y) := by rfl

/-- **Conjugate symmetry `conj(G_{z̄}(y, x; v, α)) = G_z(x, y; v, α)`** for nonreal `z`. -/
theorem star_singleGreen_conj {z : ℂ} (hz : z.im ≠ 0) (v : L2Real) (α : ℝ) (x y : ℝ) :
    star (singleGreen (star z) v α y x) = singleGreen z v α x y := by
  have hsum : star (∑ j : Fin 2, ∑ k : Fin 2, singleE j (star z) v α y *
        singleGammaMatrix (star z) v α j k * star (singleE k (star (star z)) v α x)) =
      ∑ j : Fin 2, ∑ k : Fin 2,
        singleE j z v α x * singleGammaMatrix z v α j k * star (singleE k (star z) v α y) := by
    simp_rw [star_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    have hmat : star (singleGammaMatrix (star z) v α k j) = singleGammaMatrix z v α j k := by
      rw [← conjTranspose_singleGammaMatrix hz v α]; rfl
    rw [star_mul, star_mul, star_star, star_star, hmat]; ring
  rw [singleGreen_def, singleGreen_def, star_add, star_pointGreen_conj z α x y, star_mul,
    star_inv₀, star_singleGammaDet hz v α, hsum, mul_comm]

/-- Bounded operator `(singleMomentum v α - z I)⁻¹` on `L²(ℝ; ℂ)` constructed as an explicit
rank-at-most-2 perturbation of `pointResolventCLM z α` (`paper_DN_en_05.tex` `(2.18)`–`(2.19)`). -/
def singleResolventCLM (z : ℂ) (v : L2Real) (α : ℝ) : L2Real →L[ℂ] L2Real :=
  pointResolventCLM z α +
    (singleGammaDet z v α)⁻¹ •
      ∑ j : Fin 2, ∑ k : Fin 2,
        singleGammaMatrix z v α j k •
          (innerSL ℂ (singleELp k (star z) v α)).smulRight (singleELp j z v α)

/-- Definitional unfolding of `singleResolventCLM`. -/
theorem singleResolventCLM_def (z : ℂ) (v : L2Real) (α : ℝ) :
    singleResolventCLM z v α =
      pointResolventCLM z α +
        (singleGammaDet z v α)⁻¹ •
          ∑ j : Fin 2, ∑ k : Fin 2,
            singleGammaMatrix z v α j k •
              (innerSL ℂ (singleELp k (star z) v α)).smulRight (singleELp j z v α) := by rfl

/-- Evaluation of `singleResolventCLM z v α` on `h : L2Real`. -/
theorem singleResolventCLM_apply (z : ℂ) (v : L2Real) (α : ℝ) (h : L2Real) :
    singleResolventCLM z v α h =
      pointResolventCLM z α h +
        (singleGammaDet z v α)⁻¹ •
          ∑ j : Fin 2, ∑ k : Fin 2,
            (singleGammaMatrix z v α j k * ⟪singleELp k (star z) v α, h⟫_ℂ) •
              singleELp j z v α := by
  rw [singleResolventCLM_def]
  simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, smul_smul]

/-- **Rank-at-most-2 perturbation bound**: `singleResolventCLM z v α - pointResolventCLM z α` has
range of dimension at most `2` (`paper_DN_en_05.tex` Theorem `thm2.4` line 408). -/
theorem finrank_range_singleResolventCLM_sub_le_two (z : ℂ) (v : L2Real) (α : ℝ) :
    Module.finrank ℂ (LinearMap.range
      ((singleResolventCLM z v α - pointResolventCLM z α : L2Real →L[ℂ] L2Real) :
        L2Real →ₗ[ℂ] L2Real)) ≤ 2 :=
  finrank_range_rankTwo_le_two _ (singleE1Lp z α) (singleE2Lp z v α) fun h ↦ by
    let Γ := singleGammaMatrix z v α
    refine ⟨(singleGammaDet z v α)⁻¹ * (Γ 0 0 * ⟪singleE1Lp (star z) α, h⟫_ℂ +
        Γ 0 1 * ⟪singleE2Lp (star z) v α, h⟫_ℂ),
      (singleGammaDet z v α)⁻¹ * (Γ 1 0 * ⟪singleE1Lp (star z) α, h⟫_ℂ +
        Γ 1 1 * ⟪singleE2Lp (star z) v α, h⟫_ℂ), ?_⟩
    rw [sub_apply, singleResolventCLM_apply, add_sub_cancel_left,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [singleELp_zero, singleELp_one]; dsimp only [Γ]; module

private def singleAnsatz (z : ℂ) (v : L2Real) (α : ℝ) (h : L2Real) (c₀ c₁ : ℂ) : L2Real :=
  pointResolventCLM z α h - c₀ • singleE1Lp z α - c₁ • singleE2Lp z v α

private lemma singleAnsatz_eq_pointResolvent_sub (z : ℂ) (v : L2Real) (α : ℝ) (h : L2Real)
    (c₀ c₁ : ℂ) : singleAnsatz z v α h c₀ c₁ =
      pointResolventCLM z α (h - c₁ • v) - c₀ • singleE1Lp z α := by
  rw [singleAnsatz, singleE2Lp_def, map_sub, map_smul]; abel

private lemma singleAnsatz_mem_h1Split {z : ℂ} (hz : z.im ≠ 0) (v : L2Real) (α : ℝ) (h : L2Real)
    (c₀ c₁ : ℂ) : singleAnsatz z v α h c₀ c₁ ∈ h1SplitSubmodule := by
  rw [singleAnsatz_eq_pointResolvent_sub]
  exact h1SplitSubmodule.sub_mem (pointResolventCLM_mem_h1Split hz α (h - c₁ • v))
    (h1SplitSubmodule.smul_mem c₀ (singleE1Lp_mem_h1Split hz α))

private lemma singleAnsatz_bc_lhs {z : ℂ} (hz : z.im ≠ 0) (v : L2Real) (α : ℝ) (h : L2Real)
    (c₀ c₁ : ℂ) :
    let ψ := singleAnsatz z v α h c₀ c₁
    let hψ := singleAnsatz_mem_h1Split hz v α h c₀ c₁
    I * splitTraceMinus ⟨ψ, hψ⟩ - I * Complex.exp (-I * α) * splitTracePlus ⟨ψ, hψ⟩ = c₀ := by
  intro ψ hψ
  let φ := pointResolventCLM z α (h - c₁ • v)
  let hφ := pointResolventCLM_mem_h1Split hz α (h - c₁ • v)
  have hbc_φ : splitTraceMinus ⟨φ, hφ⟩ - Complex.exp (-I * α) * splitTracePlus ⟨φ, hφ⟩ = 0 := by
    have hbc := ((mem_pointMomentum_domain_iff α).1
      (pointResolventCLM_mem_domain hz α (h - c₁ • v))).2
    rw [hbc, ← mul_assoc, mul_comm (Complex.exp (-I * α)), exp_mul_exp_neg I α, one_mul, sub_self]
  have hsub : (⟨ψ, hψ⟩ : h1SplitSubmodule) =
      ⟨φ, hφ⟩ - c₀ • ⟨singleE1Lp z α, singleE1Lp_mem_h1Split hz α⟩ :=
    Subtype.ext (singleAnsatz_eq_pointResolvent_sub z v α h c₀ c₁)
  rw [hsub, map_sub, map_smul, map_sub, map_smul, smul_eq_mul, smul_eq_mul]
  calc I * (splitTraceMinus ⟨φ, hφ⟩ -
          c₀ * splitTraceMinus ⟨singleE1Lp z α, singleE1Lp_mem_h1Split hz α⟩) -
        I * Complex.exp (-I * α) * (splitTracePlus ⟨φ, hφ⟩ -
          c₀ * splitTracePlus ⟨singleE1Lp z α, singleE1Lp_mem_h1Split hz α⟩)
      = I * (splitTraceMinus ⟨φ, hφ⟩ - Complex.exp (-I * α) * splitTracePlus ⟨φ, hφ⟩) -
        I * c₀ * (splitTraceMinus ⟨singleE1Lp z α, singleE1Lp_mem_h1Split hz α⟩ -
          Complex.exp (-I * α) *
            splitTracePlus ⟨singleE1Lp z α, singleE1Lp_mem_h1Split hz α⟩) := by ring
    _ = -c₀ * (I * I) := by rw [hbc_φ, singleE1Lp_jump hz α]; ring
    _ = c₀ := by rw [Complex.I_mul_I]; ring

private lemma singleAnsatz_avg_trace {z : ℂ} (hz : z.im ≠ 0) (v : L2Real) (α : ℝ) (h : L2Real)
    (c₀ c₁ : ℂ) :
    let ψ := singleAnsatz z v α h c₀ c₁
    let hψ := singleAnsatz_mem_h1Split hz v α h c₀ c₁
    let Γ := singleGammaMatrix z v α
    (1 / 2 : ℂ) * splitTraceMinus ⟨ψ, hψ⟩ +
        (1 / 2 : ℂ) * Complex.exp (-I * α) * splitTracePlus ⟨ψ, hψ⟩ =
      c₁ + ⟪singleE1Lp (star z) α, h⟫_ℂ - (-Γ 1 1 * c₀ + Γ 0 1 * c₁) := by
  intro ψ hψ Γ
  let φ := pointResolventCLM z α (h - c₁ • v)
  let hφ := pointResolventCLM_mem_h1Split hz α (h - c₁ • v)
  have hsub : (⟨ψ, hψ⟩ : h1SplitSubmodule) =
      ⟨φ, hφ⟩ - c₀ • ⟨singleE1Lp z α, singleE1Lp_mem_h1Split hz α⟩ :=
    Subtype.ext (singleAnsatz_eq_pointResolvent_sub z v α h c₀ c₁)
  have havg_φ := avgTrace_pointResolventCLM hz α (h - c₁ • v)
  rw [inner_sub_right, inner_smul_right] at havg_φ
  have hΓ11 : Γ 1 1 = -(I / 2) * (if 0 < z.im then 1 else -1) := by
    dsimp only [Γ]; rw [singleGammaMatrix_def]
    rcases hz.lt_or_gt with hneg | hpos
    · simp [hneg, not_lt.2 hneg.le]
    · simp [hpos]
  have hΓ01 : Γ 0 1 = 1 + ⟪singleE1Lp (star z) α, v⟫_ℂ := by
    dsimp only [Γ]; rw [singleGammaMatrix_def]; simp
  rw [hsub, map_sub, map_smul, map_sub, map_smul, smul_eq_mul, smul_eq_mul, hΓ11, hΓ01]
  linear_combination havg_φ - c₀ * singleE1Lp_avg_trace hz α

private lemma singleAnsatz_inner_v {z : ℂ} (hz : z.im ≠ 0) (v : L2Real) (α : ℝ) (h : L2Real)
    (c₀ c₁ : ℂ) :
    let Γ := singleGammaMatrix z v α
    ⟪v, singleAnsatz z v α h c₀ c₁⟫_ℂ =
      c₀ + ⟪singleE2Lp (star z) v α, h⟫_ℂ - (Γ 1 0 * c₀ - Γ 0 0 * c₁) := by
  intro Γ
  have hadj : ⟪v, pointResolventCLM z α h⟫_ℂ = ⟪singleE2Lp (star z) v α, h⟫_ℂ := by
    rw [singleE2Lp_def, inner_pointResolventCLM_star hz α v h]
  have hΓ10 : Γ 1 0 = 1 + ⟪v, singleE1Lp z α⟫_ℂ := by
    dsimp only [Γ]; rw [singleGammaMatrix_def]; simp
  have hΓ00 : Γ 0 0 = -⟪v, singleE2Lp z v α⟫_ℂ := by
    dsimp only [Γ]; rw [singleGammaMatrix_def]; simp
  rw [singleAnsatz, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right,
    hadj, hΓ10, hΓ00]; ring

private lemma singleAnsatz_ode {z : ℂ} (hz : z.im ≠ 0) (v : L2Real) (α : ℝ) (h : L2Real)
    (c₀ c₁ : ℂ) :
    let ψ := singleAnsatz z v α h c₀ c₁
    let hψ := singleAnsatz_mem_h1Split hz v α h c₀ c₁
    I • splitWeakDeriv ⟨ψ, hψ⟩ - z • ψ = h - c₁ • v := by
  intro ψ hψ
  let φ := pointResolventCLM z α (h - c₁ • v)
  have hφ_dom := pointResolventCLM_mem_domain hz α (h - c₁ • v)
  let hφ := pointResolventCLM_mem_h1Split hz α (h - c₁ • v)
  have hsub : (⟨ψ, hψ⟩ : h1SplitSubmodule) =
      ⟨φ, hφ⟩ - c₀ • ⟨singleE1Lp z α, singleE1Lp_mem_h1Split hz α⟩ :=
    Subtype.ext (singleAnsatz_eq_pointResolvent_sub z v α h c₀ c₁)
  have hφ_ode := pointMomentum_apply_pointResolventCLM_sub hz α (h - c₁ • v)
  rw [pointMomentum_apply_h1 α ⟨φ, hφ_dom⟩ hφ] at hφ_ode
  rw [hsub, map_sub, map_smul, smul_sub, smul_comm I c₀, splitWeakDeriv_singleE1Lp hz α]
  dsimp only [ψ]; rw [singleAnsatz_eq_pointResolvent_sub, smul_sub, smul_comm z c₀]
  linear_combination (norm := module) hφ_ode

private lemma singleAnsatz_mem_domain_and_sub_eq {z : ℂ} (hz : z.im ≠ 0) (v : L2Real) (α : ℝ)
    (h : L2Real) {c₀ c₁ : ℂ}
    (hrow0 : -singleGammaMatrix z v α 1 1 * c₀ + singleGammaMatrix z v α 0 1 * c₁ =
      ⟪singleE1Lp (star z) α, h⟫_ℂ)
    (hrow1 : singleGammaMatrix z v α 1 0 * c₀ - singleGammaMatrix z v α 0 0 * c₁ =
      ⟪singleE2Lp (star z) v α, h⟫_ℂ) :
    ∃ hdom : singleAnsatz z v α h c₀ c₁ ∈ (singleMomentum v α).domain,
      singleMomentum v α ⟨singleAnsatz z v α h c₀ c₁, hdom⟩ -
        z • singleAnsatz z v α h c₀ c₁ = h := by
  let ψ := singleAnsatz z v α h c₀ c₁
  let hψ := singleAnsatz_mem_h1Split hz v α h c₀ c₁
  have hc0 : ⟪v, ψ⟫_ℂ = c₀ := by
    have hv := singleAnsatz_inner_v hz v α h c₀ c₁
    change ⟪v, ψ⟫_ℂ = c₀ + ⟪singleE2Lp (star z) v α, h⟫_ℂ -
      (singleGammaMatrix z v α 1 0 * c₀ - singleGammaMatrix z v α 0 0 * c₁) at hv
    rw [hrow1, add_sub_cancel_right] at hv; exact hv
  have hc1 : (1 / 2 : ℂ) * splitTraceMinus ⟨ψ, hψ⟩ +
      (1 / 2 : ℂ) * Complex.exp (-I * α) * splitTracePlus ⟨ψ, hψ⟩ = c₁ := by
    have ha := singleAnsatz_avg_trace hz v α h c₀ c₁
    change (1 / 2 : ℂ) * splitTraceMinus ⟨ψ, hψ⟩ +
        (1 / 2 : ℂ) * Complex.exp (-I * α) * splitTracePlus ⟨ψ, hψ⟩ =
      c₁ + ⟪singleE1Lp (star z) α, h⟫_ℂ -
        (-singleGammaMatrix z v α 1 1 * c₀ + singleGammaMatrix z v α 0 1 * c₁) at ha
    rw [hrow0, add_sub_cancel_right] at ha; exact ha
  have hdom : ψ ∈ (singleMomentum v α).domain :=
    (mem_singleMomentum_domain_iff v α ψ).2
      ⟨hψ, (singleAnsatz_bc_lhs hz v α h c₀ c₁).trans hc0.symm⟩
  refine ⟨hdom, ?_⟩
  rw [singleMomentum_apply v α ⟨ψ, hdom⟩ hψ, hc1]
  have hode : I • splitWeakDeriv ⟨ψ, hψ⟩ - z • ψ = h - c₁ • v :=
    singleAnsatz_ode hz v α h c₀ c₁
  linear_combination (norm := module) hode

/-- Right-inverse property of `singleResolventCLM z v α` at any nonreal `z` where
`singleGammaDet z v α ≠ 0`. -/
theorem singleResolventCLM_rightInverse_of_det_ne_zero {z : ℂ} (hz : z.im ≠ 0) (v : L2Real)
    (α : ℝ) (hdet : singleGammaDet z v α ≠ 0) (h : L2Real) :
    ∃ hdom : singleResolventCLM z v α h ∈ (singleMomentum v α).domain,
      singleMomentum v α ⟨singleResolventCLM z v α h, hdom⟩ -
        z • singleResolventCLM z v α h = h := by
  let Γ := singleGammaMatrix z v α
  let b₀ := ⟪singleE1Lp (star z) α, h⟫_ℂ; let b₁ := ⟪singleE2Lp (star z) v α, h⟫_ℂ
  let c₀ := -(singleGammaDet z v α)⁻¹ * (Γ 0 0 * b₀ + Γ 0 1 * b₁)
  let c₁ := -(singleGammaDet z v α)⁻¹ * (Γ 1 0 * b₀ + Γ 1 1 * b₁)
  have hdet_eq : singleGammaDet z v α = Γ 0 0 * Γ 1 1 - Γ 0 1 * Γ 1 0 := by
    rw [singleGammaDet_def]; exact Matrix.det_fin_two Γ
  have hrow0 : -Γ 1 1 * c₀ + Γ 0 1 * c₁ = b₀ := by
    calc -Γ 1 1 * c₀ + Γ 0 1 * c₁
        = (singleGammaDet z v α)⁻¹ * ((Γ 0 0 * Γ 1 1 - Γ 0 1 * Γ 1 0) * b₀) := by
            dsimp only [c₀, c₁]; ring
      _ = (singleGammaDet z v α)⁻¹ * (singleGammaDet z v α * b₀) := by rw [← hdet_eq]
      _ = b₀ := inv_mul_cancel_left₀ hdet b₀
  have hrow1 : Γ 1 0 * c₀ - Γ 0 0 * c₁ = b₁ := by
    calc Γ 1 0 * c₀ - Γ 0 0 * c₁
        = (singleGammaDet z v α)⁻¹ * ((Γ 0 0 * Γ 1 1 - Γ 0 1 * Γ 1 0) * b₁) := by
            dsimp only [c₀, c₁]; ring
      _ = (singleGammaDet z v α)⁻¹ * (singleGammaDet z v α * b₁) := by rw [← hdet_eq]
      _ = b₁ := inv_mul_cancel_left₀ hdet b₁
  have heq : singleResolventCLM z v α h = singleAnsatz z v α h c₀ c₁ := by
    rw [singleResolventCLM_apply, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [singleELp_zero, singleELp_one, singleAnsatz]
    dsimp only [c₀, c₁, Γ, b₀, b₁]; module
  rw [heq]; exact singleAnsatz_mem_domain_and_sub_eq hz v α h hrow0 hrow1

private lemma norm_freeGreenLp_eq {z : ℂ} (hz : z.im ≠ 0) :
    ‖freeGreenLp z‖ = 1 / Real.sqrt (2 * |z.im|) :=
  norm_freeGreen_eq hz

private lemma norm_pointW_eq_one {z : ℂ} (hz : z.im ≠ 0) (α : ℝ) : ‖pointW z α‖ = 1 := by
  rcases hz.lt_or_gt with hneg | hpos
  · rw [pointW_apply_neg hneg, Complex.norm_exp]; simp
  · rw [pointW_apply_pos hpos, norm_one]

private lemma norm_pointBeta_le_two (z : ℂ) (α : ℝ) : ‖pointBeta z α‖ ≤ 2 := by
  have hexp1 : ‖Complex.exp (I * α)‖ = 1 := by rw [Complex.norm_exp]; simp
  have hexp2 : ‖Complex.exp (-I * α)‖ = 1 := by rw [Complex.norm_exp]; simp
  rcases lt_trichotomy z.im 0 with hneg | hzero | hpos
  · rw [pointBeta_apply_neg hneg, norm_mul, norm_I, one_mul]
    exact (norm_sub_le _ _).trans_eq (by rw [hexp1, norm_one]; norm_num)
  · rw [pointBeta_apply_im_eq_zero hzero, norm_zero]; norm_num
  · rw [pointBeta_apply_pos hpos, norm_mul, norm_I, one_mul]
    exact (norm_sub_le _ _).trans_eq (by rw [norm_one, hexp2]; norm_num)

private lemma norm_singleE2Lp_le {z : ℂ} (hz : z.im ≠ 0) (v : L2Real) (α : ℝ) :
    ‖singleE2Lp z v α‖ ≤ 2 * |z.im|⁻¹ * ‖v‖ := by
  have hsz : (star z).im ≠ 0 := by simp [hz]
  have habs : 0 < |z.im| := abs_pos.2 hz
  rw [singleE2Lp_def, pointResolventCLM_eq_freeResolventCLM_add z α]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  have h1 : ‖freeResolventCLM z v‖ ≤ |z.im|⁻¹ * ‖v‖ :=
    (ContinuousLinearMap.le_opNorm _ v).trans
      (mul_le_mul_of_nonneg_right (norm_freeResolventCLM_le hz) (norm_nonneg v))
  have h2 : ‖pointBeta z α • ⟪freeGreenLp (star z), v⟫_ℂ • freeGreenLp z‖ ≤ |z.im|⁻¹ * ‖v‖ := by
    rw [norm_smul, norm_smul]
    calc ‖pointBeta z α‖ * (‖⟪freeGreenLp (star z), v⟫_ℂ‖ * ‖freeGreenLp z‖)
        ≤ 2 * ((‖freeGreenLp (star z)‖ * ‖v‖) * ‖freeGreenLp z‖) := by
          gcongr
          · exact norm_pointBeta_le_two z α
          · exact norm_inner_le_norm _ _
      _ = 2 * ((1 / Real.sqrt (2 * |z.im|)) * ‖v‖ * (1 / Real.sqrt (2 * |z.im|))) := by
          rw [norm_freeGreenLp_eq hsz, norm_freeGreenLp_eq hz,
            show |(star z).im| = |z.im| by simp]
      _ = 2 * ((Real.sqrt (2 * |z.im|) * Real.sqrt (2 * |z.im|))⁻¹ * ‖v‖) := by ring
      _ = |z.im|⁻¹ * ‖v‖ := by
          rw [Real.mul_self_sqrt (by positivity : 0 ≤ 2 * |z.im|)]; field_simp [habs.ne']
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

private lemma tendsto_inv_sqrt_two_mul_atTop :
    Tendsto (fun y : ℝ ↦ 1 / Real.sqrt (2 * y)) atTop (𝓝 0) := by
  have hsqrt : Tendsto (fun y : ℝ ↦ Real.sqrt (2 * y)) atTop atTop :=
    Filter.tendsto_atTop_atTop.2 fun b ↦
      ⟨b ^ 2 / 2, fun y hy ↦ Real.le_sqrt_of_sq_le (by linarith)⟩
  exact (tendsto_inv_atTop_zero.comp hsqrt).congr fun _ ↦ (one_div _).symm

/-- **Large-`|Im z|` asymptotic `γ(i y) → -1` as `y → +∞`** (`paper_DN_en_05.tex` line 521). -/
theorem tendsto_singleGammaDet_I_mul_atTop (v : L2Real) (α : ℝ) :
    Tendsto (fun y : ℝ ↦ singleGammaDet (I * (y : ℂ)) v α) atTop (𝓝 (-1)) := by
  have hE1_norm (ζ : ℝ → ℂ) (hζ : ∀ y > 0, |(ζ y).im| = y) :
      Tendsto (fun y : ℝ ↦ singleE1Lp (ζ y) α) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_inv_sqrt_two_mul_atTop.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have hne : (ζ y).im ≠ 0 := fun h0 ↦ hy.ne' (by rw [← hζ y hy, h0, abs_zero])
    rw [singleE1Lp_def, norm_smul, norm_pointW_eq_one hne α, one_mul,
      norm_freeGreenLp_eq hne, hζ y hy]
  have hE1_pos := hE1_norm (fun y ↦ I * (y : ℂ)) fun y hy ↦ by simp [abs_of_pos hy]
  have hE1_star := hE1_norm (fun y ↦ star (I * (y : ℂ))) fun y hy ↦ by simp [abs_of_pos hy]
  have hE2 : Tendsto (fun y : ℝ ↦ singleE2Lp (I * (y : ℂ)) v α) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (g := fun y : ℝ ↦ 2 * y⁻¹ * ‖v‖) ?_
      (by simpa using (tendsto_inv_atTop_zero.const_mul 2).mul_const ‖v‖)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have him : (I * (y : ℂ)).im = y := by simp
    have hb := norm_singleE2Lp_le (by rw [him]; exact hy.ne') v α
    rwa [him, abs_of_pos hy] at hb
  have hlim : Tendsto (fun y : ℝ ↦
      (I / 2) * ⟪v, singleE2Lp (I * (y : ℂ)) v α⟫_ℂ -
        (1 + ⟪v, singleE1Lp (I * (y : ℂ)) α⟫_ℂ) *
          (1 + ⟪singleE1Lp (star (I * (y : ℂ))) α, v⟫_ℂ)) atTop (𝓝 (-1)) := by
    have h0 := (((tendsto_const_nhds (x := v)).inner hE2).const_mul (I / 2)).sub
      (((tendsto_const_nhds (x := (1 : ℂ))).add ((tendsto_const_nhds (x := v)).inner hE1_pos)).mul
        ((tendsto_const_nhds (x := (1 : ℂ))).add (hE1_star.inner (tendsto_const_nhds (x := v)))))
    simpa using h0
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  have him : (I * (y : ℂ)).im = y := by simp
  rw [singleGammaDet_eq]; simp [him, hy]

/-- **Large-`|Im z|` asymptotic `γ(-i y) → -1` as `y → +∞`** (`paper_DN_en_05.tex` line 521). -/
theorem tendsto_singleGammaDet_neg_I_mul_atTop (v : L2Real) (α : ℝ) :
    Tendsto (fun y : ℝ ↦ singleGammaDet (-I * (y : ℂ)) v α) atTop (𝓝 (-1)) := by
  have h0 := (continuous_star.tendsto (-1 : ℂ)).comp (tendsto_singleGammaDet_I_mul_atTop v α)
  have hstar : Tendsto (fun y : ℝ ↦ star (singleGammaDet (I * (y : ℂ)) v α)) atTop (𝓝 (-1)) := by
    simpa only [Function.comp_def, star_neg, star_one] using h0
  refine hstar.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  have hsz : star (-I * (y : ℂ)) = I * (y : ℂ) := by simp [Complex.conj_I]
  rw [← hsz, star_singleGammaDet (by simp [hy.ne'] : (-I * (y : ℂ)).im ≠ 0) v α]

/-- **Theorem `thm2.4` (self-adjointness)**: for any `v ∈ L²(ℝ; ℂ)` and `α : ℝ`,
`singleMomentum v α` (`A(v, α)`) is self-adjoint on `L²(ℝ; ℂ)`. -/
theorem isSelfAdjoint_singleMomentum (v : L2Real) (α : ℝ) :
    IsSelfAdjoint (singleMomentum v α) := by
  obtain ⟨y, hy_pos, hdet_pos⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((tendsto_singleGammaDet_I_mul_atTop v α).eventually_ne (by norm_num : (-1 : ℂ) ≠ 0))).exists
  let z₀ : ℂ := I * (y : ℂ)
  have hz₀ : z₀.im ≠ 0 := by simp [z₀, hy_pos.ne']
  have hsz₀ : (star z₀).im ≠ 0 := by simp [hz₀]
  have hdet_neg : singleGammaDet (star z₀) v α ≠ 0 := fun h0 ↦ by
    have h1 := star_singleGammaDet hsz₀ v α
    rw [star_star, h0] at h1; exact hdet_pos (star_eq_zero.1 h1)
  exact isSelfAdjoint_of_surjective_sub_smul (singleMomentum v α)
    (isFormalAdjoint_singleMomentum v α) hz₀
    (fun h ↦ let ⟨hdom, heq⟩ :=
      singleResolventCLM_rightInverse_of_det_ne_zero hz₀ v α hdet_pos h; ⟨⟨_, hdom⟩, heq⟩)
    (fun h ↦ let ⟨hdom, heq⟩ :=
      singleResolventCLM_rightInverse_of_det_ne_zero hsz₀ v α hdet_neg h; ⟨⟨_, hdom⟩, heq⟩)

/-- **Theorem `thm2.4` (`γ(z) ≠ 0`)**: `singleGammaDet z v α ≠ 0` for every nonreal `z : ℂ`,
`v : L2Real`, and `α : ℝ` (`paper_DN_en_05.tex` line 432). -/
theorem singleGammaDet_ne_zero {z : ℂ} (hz : z.im ≠ 0) (v : L2Real) (α : ℝ) :
    singleGammaDet z v α ≠ 0 := by
  intro hdet0
  let Γ := singleGammaMatrix z v α
  let M : Matrix (Fin 2) (Fin 2) ℂ := !![-Γ 1 1, Γ 0 1; Γ 1 0, -Γ 0 0]
  have hMdet : M.det = 0 := by
    rw [Matrix.det_fin_two_of]
    have h0 : Γ 0 0 * Γ 1 1 - Γ 0 1 * Γ 1 0 = 0 := by
      rwa [singleGammaDet_def, Matrix.det_fin_two] at hdet0
    linear_combination h0
  obtain ⟨c, hc_ne, hmul0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hMdet
  have hrow0 : -Γ 1 1 * c 0 + Γ 0 1 * c 1 = ⟪singleE1Lp (star z) α, (0 : L2Real)⟫_ℂ := by
    simpa [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hmul0 0
  have hrow1 : Γ 1 0 * c 0 - Γ 0 0 * c 1 = ⟪singleE2Lp (star z) v α, (0 : L2Real)⟫_ℂ := by
    simpa [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg] using
      congrFun hmul0 1
  obtain ⟨hdom, hker⟩ := singleAnsatz_mem_domain_and_sub_eq hz v α 0 hrow0 hrow1
  let ψ := singleAnsatz z v α 0 (c 0) (c 1)
  have hz_res := (isSelfAdjoint_singleMomentum v α).mem_resolventSet_of_im_ne_zero hz
  have hψ0 : ψ = 0 := by
    have hsub := (singleMomentum v α).subInv_apply_sub hz_res ⟨ψ, hdom⟩
    change (singleMomentum v α).subInv z (singleMomentum v α ⟨ψ, hdom⟩ - z • ψ) = ψ at hsub
    rw [hker, map_zero] at hsub; exact hsub.symm
  have hc0 : c 0 = 0 := by
    have hv := singleAnsatz_inner_v hz v α 0 (c 0) (c 1)
    change ⟪v, ψ⟫_ℂ = c 0 + ⟪singleE2Lp (star z) v α, (0 : L2Real)⟫_ℂ -
      (Γ 1 0 * c 0 - Γ 0 0 * c 1) at hv
    rw [hrow1, add_sub_cancel_right, hψ0, inner_zero_right] at hv; exact hv.symm
  have hc1 : c 1 = 0 := by
    let hψ := singleAnsatz_mem_h1Split hz v α 0 (c 0) (c 1)
    have ha := singleAnsatz_avg_trace hz v α 0 (c 0) (c 1)
    change (1 / 2 : ℂ) * splitTraceMinus ⟨ψ, hψ⟩ +
        (1 / 2 : ℂ) * Complex.exp (-I * α) * splitTracePlus ⟨ψ, hψ⟩ =
      c 1 + ⟪singleE1Lp (star z) α, (0 : L2Real)⟫_ℂ - (-Γ 1 1 * c 0 + Γ 0 1 * c 1) at ha
    rw [show (⟨ψ, hψ⟩ : h1SplitSubmodule) = 0 from Subtype.ext hψ0, map_zero, map_zero, mul_zero,
      mul_zero, add_zero, hrow0, add_sub_cancel_right] at ha
    exact ha.symm
  exact hc_ne (funext fun i ↦ by fin_cases i <;> simp [hc0, hc1])

/-- For nonreal `z`, `singleResolventCLM z v α` maps `L²(ℝ; ℂ)` into `(singleMomentum v α).domain`.
-/
theorem singleResolventCLM_mem_domain {z : ℂ} (hz : z.im ≠ 0) (v : L2Real) (α : ℝ) (h : L2Real) :
    singleResolventCLM z v α h ∈ (singleMomentum v α).domain :=
  (singleResolventCLM_rightInverse_of_det_ne_zero hz v α (singleGammaDet_ne_zero hz v α) h).1

/-- Right-inverse identity `(singleMomentum v α - z I) (singleResolventCLM z v α h) = h` for
nonreal `z`. -/
theorem singleMomentum_apply_singleResolventCLM_sub {z : ℂ} (hz : z.im ≠ 0) (v : L2Real) (α : ℝ)
    (h : L2Real) :
    singleMomentum v α ⟨singleResolventCLM z v α h, singleResolventCLM_mem_domain hz v α h⟩ -
      z • singleResolventCLM z v α h = h :=
  (singleResolventCLM_rightInverse_of_det_ne_zero hz v α (singleGammaDet_ne_zero hz v α) h).2

/-- **Theorem `thm2.4` (resolvent operator equality)**: for nonreal `z`,
`(singleMomentum v α - z I)⁻¹ = singleResolventCLM z v α`. -/
theorem singleMomentum_subInv_eq {z : ℂ} (hz : z.im ≠ 0) (v : L2Real) (α : ℝ) :
    (singleMomentum v α).subInv z = singleResolventCLM z v α :=
  subInv_eq_of_rightInverse
    ((isSelfAdjoint_singleMomentum v α).mem_resolventSet_of_im_ne_zero hz)
    (singleResolventCLM z v α) (singleResolventCLM_mem_domain hz v α)
    (singleMomentum_apply_singleResolventCLM_sub hz v α)

/-- Almost-everywhere integral representation `(2.18)` of `singleResolventCLM z v α` with kernel
`singleGreen z v α`. -/
theorem singleResolventCLM_apply_ae (z : ℂ) (v : L2Real) (α : ℝ) (h : L2Real) :
    ((singleResolventCLM z v α h : L2Real) : ℝ → ℂ) =ᵐ[volume]
      fun x ↦ ∫ y : ℝ, singleGreen z v α x y * (h : ℝ → ℂ) y := by
  rw [singleResolventCLM_apply]
  exact rankTwoKernel_apply_ae (singleGammaDet z v α)⁻¹ (singleGammaMatrix z v α)
    (integrable_pointGreen_mul z α h) (pointResolventCLM_apply_ae z α h)
    (fun j ↦ coeFn_singleELp z j v α) (fun k ↦ coeFn_singleELp (star z) k v α)

/-- **Theorem `thm2.4` (`(2.18)`)**: almost-everywhere integral representation of the resolvent
`(singleMomentum v α - z I)⁻¹` with Green's kernel `singleGreen z v α`. -/
theorem singleMomentum_subInv_apply_ae {z : ℂ} (hz : z.im ≠ 0) (v : L2Real) (α : ℝ) (h : L2Real) :
    (((singleMomentum v α).subInv z h : L2Real) : ℝ → ℂ) =ᵐ[volume]
      fun x ↦ ∫ y : ℝ, singleGreen z v α x y * (h : ℝ → ℂ) y := by
  rw [singleMomentum_subInv_eq hz v α]; exact singleResolventCLM_apply_ae z v α h

end SinglePotentialResolvent

/-! ### Theorem 2.5 and Erratum E2: free-kernel rank-2 representation for `1 + e^{iα} ≠ 0` -/

section FreePerturbationResolvent

/-- Pointwise function `e₁(x, z) = g_z(x)` (`paper_DN_en_05.tex` `(2.20d)`). -/
def singleFreeE1 (z : ℂ) (x : ℝ) : ℂ := freeGreen z x

/-- Definitional unfolding of `singleFreeE1`. -/
theorem singleFreeE1_def (z : ℂ) (x : ℝ) : singleFreeE1 z x = freeGreen z x := by rfl

/-- `L²` class `e₁(·, z) = freeGreenLp z` (`paper_DN_en_05.tex` `(2.20d)`). -/
def singleFreeE1Lp (z : ℂ) : L2Real := freeGreenLp z

/-- Definitional unfolding of `singleFreeE1Lp`. -/
theorem singleFreeE1Lp_def (z : ℂ) : singleFreeE1Lp z = freeGreenLp z := by rfl

/-- Pointwise function `e₂(x, z) = ∫ g_z(x - y) v(y) dy` (`paper_DN_en_05.tex` `(2.20d)`). -/
def singleFreeE2 (z : ℂ) (v : L2Real) (x : ℝ) : ℂ :=
  ∫ y : ℝ, freeGreen z (x - y) * (v : ℝ → ℂ) y

/-- Definitional unfolding of `singleFreeE2`. -/
theorem singleFreeE2_def (z : ℂ) (v : L2Real) (x : ℝ) :
    singleFreeE2 z v x = ∫ y : ℝ, freeGreen z (x - y) * (v : ℝ → ℂ) y := by rfl

/-- `L²` class `e₂(·, z) = freeResolventCLM z v` (`paper_DN_en_05.tex` `(2.20d)`). -/
def singleFreeE2Lp (z : ℂ) (v : L2Real) : L2Real := freeResolventCLM z v

/-- Definitional unfolding of `singleFreeE2Lp`. -/
theorem singleFreeE2Lp_def (z : ℂ) (v : L2Real) :
    singleFreeE2Lp z v = freeResolventCLM z v := by rfl

/-- Indexed pointwise basis `e_j(x, z)` (`j : Fin 2`, `0 ↔ e₁`, `1 ↔ e₂`) for `(2.19d)`. -/
def singleFreeE (j : Fin 2) (z : ℂ) (v : L2Real) : ℝ → ℂ := ![singleFreeE1 z, singleFreeE2 z v] j

/-- Indexed `L²` basis `e_j(·, z)` (`j : Fin 2`, `0 ↔ e₁`, `1 ↔ e₂`) for `(2.19d)`. -/
def singleFreeELp (j : Fin 2) (z : ℂ) (v : L2Real) : L2Real :=
  ![singleFreeE1Lp z, singleFreeE2Lp z v] j

@[simp, grind =] theorem singleFreeE_zero (z : ℂ) (v : L2Real) :
    singleFreeE 0 z v = singleFreeE1 z := by rfl
@[simp, grind =] theorem singleFreeE_one (z : ℂ) (v : L2Real) :
    singleFreeE 1 z v = singleFreeE2 z v := by rfl
@[simp, grind =] theorem singleFreeELp_zero (z : ℂ) (v : L2Real) :
    singleFreeELp 0 z v = singleFreeE1Lp z := by rfl
@[simp, grind =] theorem singleFreeELp_one (z : ℂ) (v : L2Real) :
    singleFreeELp 1 z v = singleFreeE2Lp z v := by rfl

/-- `singleFreeELp j z v` agrees almost everywhere with `singleFreeE j z v`. -/
theorem coeFn_singleFreeELp (z : ℂ) (j : Fin 2) (v : L2Real) :
    (singleFreeELp j z v : ℝ → ℂ) =ᵐ[volume] singleFreeE j z v := by
  fin_cases j
  · exact coeFn_freeGreenLp z
  · exact freeResolventCLM_apply_ae z v

/-- Exact pointwise decomposition `E₂(x, z) = e₂(x, z) + e₁(x, z) β(z, α) ⟨v, g_{z̄}⟩_{L²}`. -/
theorem singleE2_eq_singleFreeE2_add (z : ℂ) (v : L2Real) (α : ℝ) (x : ℝ) :
    singleE2 z v α x =
      singleFreeE2 z v x + singleFreeE1 z x * pointBeta z α * ⟪freeGreenLp (star z), v⟫_ℂ := by
  rw [singleE2_def, singleFreeE2_def, singleFreeE1_def, inner_freeGreenLp_star_eq z v]
  have hint_star := ((memLp_freeGreen (star z)).star).integrable_mul (Lp.memLp v)
  rw [← MeasureTheory.integral_const_mul,
    ← integral_add (integrable_freeGreen_sub_mul z v x)
      ((hint_star.const_mul (freeGreen z x * pointBeta z α)).congr (.of_forall fun y ↦ by
        dsimp only [Pi.mul_apply, Pi.star_apply]))]
  exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; rw [pointGreen_def]; ring)

/-- The `2 × 2` free-perturbation matrix `Γ^free(z)` from Theorem `thm2.5`
(`paper_DN_en_05.tex` `(2.20d)`). -/
def singleFreeGammaMatrix (z : ℂ) (v : L2Real) (α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![⟪v, singleFreeE2Lp z v⟫_ℂ -
       2 * I * (1 - Complex.exp (I * α)) / (1 + Complex.exp (I * α)),
     -2 / (1 + Complex.exp (-I * α)) - ⟪freeGreenLp (star z), v⟫_ℂ;
     -2 / (1 + Complex.exp (I * α)) - ⟪v, freeGreenLp z⟫_ℂ,
     (I / (1 + Complex.exp (-I * α))) *
       ((if 0 < z.im then 1 else 0) -
         Complex.exp (-I * α) * (if z.im < 0 then 1 else 0))]

/-- Definitional unfolding of `singleFreeGammaMatrix`. -/
theorem singleFreeGammaMatrix_def (z : ℂ) (v : L2Real) (α : ℝ) :
    singleFreeGammaMatrix z v α =
      !![⟪v, singleFreeE2Lp z v⟫_ℂ -
           2 * I * (1 - Complex.exp (I * α)) / (1 + Complex.exp (I * α)),
         -2 / (1 + Complex.exp (-I * α)) - ⟪freeGreenLp (star z), v⟫_ℂ;
         -2 / (1 + Complex.exp (I * α)) - ⟪v, freeGreenLp z⟫_ℂ,
         (I / (1 + Complex.exp (-I * α))) *
           ((if 0 < z.im then 1 else 0) -
             Complex.exp (-I * α) * (if z.im < 0 then 1 else 0))] := by rfl

/-- Determinant `γ^free(z) = det Γ^free(z)` (`paper_DN_en_05.tex` `(2.20d)`). -/
def singleFreeGammaDet (z : ℂ) (v : L2Real) (α : ℝ) : ℂ := (singleFreeGammaMatrix z v α).det

/-- Definitional unfolding of `singleFreeGammaDet`. -/
theorem singleFreeGammaDet_def (z : ℂ) (v : L2Real) (α : ℝ) :
    singleFreeGammaDet z v α = (singleFreeGammaMatrix z v α).det := by rfl

/-- The `2 × 2` linear-system matrix `‖a_{jk}(z)‖` for `(ψ_g, ψ_s)` in `(2.23d)` (lines 632–637).
-/
def singleFreeSystemMatrix (z : ℂ) (v : L2Real) (α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(I / (1 + Complex.exp (-I * α))) *
       ((if 0 < z.im then 1 else 0) -
         Complex.exp (-I * α) * (if z.im < 0 then 1 else 0)),
     2 / (1 + Complex.exp (-I * α)) + ⟪freeGreenLp (star z), v⟫_ℂ;
     2 / (1 + Complex.exp (I * α)) + ⟪v, freeGreenLp z⟫_ℂ,
     ⟪v, singleFreeE2Lp z v⟫_ℂ -
       2 * I * (1 - Complex.exp (I * α)) / (1 + Complex.exp (I * α))]

/-- Equal determinants `(singleFreeSystemMatrix z v α).det = singleFreeGammaDet z v α`
(`paper_DN_en_05.tex` line 657). -/
theorem det_singleFreeSystemMatrix_eq (z : ℂ) (v : L2Real) (α : ℝ) :
    (singleFreeSystemMatrix z v α).det = singleFreeGammaDet z v α := by
  rw [singleFreeSystemMatrix, singleFreeGammaDet_def, singleFreeGammaMatrix_def,
    Matrix.det_fin_two_of, Matrix.det_fin_two_of]; ring

/-- **Conjugate-transpose symmetry `(Γ^free(z̄))^* = Γ^free(z)`** (`paper_DN_en_05.tex` line 656).
-/
theorem conjTranspose_singleFreeGammaMatrix {z : ℂ} (hz : z.im ≠ 0) (v : L2Real) (α : ℝ) :
    (singleFreeGammaMatrix (star z) v α).conjTranspose = singleFreeGammaMatrix z v α := by
  have hq : Complex.exp (I * α) ≠ 0 := Complex.exp_ne_zero _
  have hqn : Complex.exp (-I * α) ≠ 0 := Complex.exp_ne_zero _
  have hexp := exp_mul_exp_neg I α
  ext i j
  rw [Matrix.conjTranspose_apply, singleFreeGammaMatrix_def, singleFreeGammaMatrix_def]
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Matrix.of_apply, Matrix.cons_val_zero, star_sub, star_inner,
      singleFreeE2Lp_def, inner_freeResolventCLM_star hz v v]
    congr 1
    rw [star_div₀, star_mul, star_mul, star_sub, star_add, star_one, star_exp_I_mul, star_ofNat,
      star_I,
      show (1 - Complex.exp (-I * α)) * (-I * 2) = 2 * -I * (1 - Complex.exp (-I * α)) by ring,
      ← mul_div_mul_right (2 * -I * (1 - Complex.exp (-I * α)))
        (1 + Complex.exp (-I * α)) hq,
      show 2 * -I * (1 - Complex.exp (-I * α)) * Complex.exp (I * α) =
        2 * I * (1 - Complex.exp (I * α)) by linear_combination 2 * I * hexp,
      show (1 + Complex.exp (-I * α)) * Complex.exp (I * α) = 1 + Complex.exp (I * α) by
        linear_combination hexp]
  · simp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, star_sub, star_div₀, star_neg, star_ofNat,
      star_add, star_one, star_exp_I_mul, star_inner]
  · simp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, star_star, star_sub, star_div₀, star_neg,
      star_ofNat, star_add, star_one, star_exp_neg_I_mul, star_inner]
  · simp only [Fin.mk_one, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    have hden : (1 + Complex.exp (I * α)) * Complex.exp (-I * α) = 1 + Complex.exp (-I * α) := by
      linear_combination hexp
    rcases hz.lt_or_gt with hneg | hpos
    · have hspos : 0 < (star z).im := by simp [hneg]
      rw [ite_eq_left hspos, ite_eq_right (not_lt.2 hspos.le), ite_eq_right (not_lt.2 hneg.le),
        ite_eq_left hneg, mul_zero, sub_zero, mul_one, mul_one, zero_sub, star_div₀, star_I,
        star_add, star_one, star_exp_neg_I_mul,
        ← mul_div_mul_right (-I) (1 + Complex.exp (I * α)) hqn, hden]; ring
    · have hsneg : (star z).im < 0 := by simp [hpos]
      rw [ite_eq_right (not_lt.2 hsneg.le), ite_eq_left hsneg, ite_eq_left hpos,
        ite_eq_right (not_lt.2 hpos.le), mul_one, zero_sub, mul_zero, sub_zero, mul_one, mul_neg,
        star_neg, star_mul, star_div₀, star_I, star_add, star_one, star_exp_neg_I_mul]
      calc -(Complex.exp (I * α) * (-I / (1 + Complex.exp (I * α))))
          = (I * Complex.exp (I * α)) / (1 + Complex.exp (I * α)) := by ring
        _ = (I * Complex.exp (I * α) * Complex.exp (-I * α)) /
              ((1 + Complex.exp (I * α)) * Complex.exp (-I * α)) :=
            (mul_div_mul_right _ _ hqn).symm
        _ = I / (1 + Complex.exp (-I * α)) := by
            rw [hden, show I * Complex.exp (I * α) * Complex.exp (-I * α) = I by
              linear_combination I * hexp]

/-- **Determinant symmetry `conj(γ^free(z̄)) = γ^free(z)`** for nonreal `z`. -/
theorem star_singleFreeGammaDet {z : ℂ} (hz : z.im ≠ 0) (v : L2Real) (α : ℝ) :
    star (singleFreeGammaDet (star z) v α) = singleFreeGammaDet z v α := by
  rw [singleFreeGammaDet_def, ← Matrix.det_conjTranspose,
    conjTranspose_singleFreeGammaMatrix hz v α, singleFreeGammaDet_def]

/-- Free-perturbation Green's kernel `(2.19d)` from Theorem `thm2.5` (with `-` sign). -/
def singleFreeGreen (z : ℂ) (v : L2Real) (α : ℝ) (x y : ℝ) : ℂ :=
  freeGreen z (x - y) -
    (singleFreeGammaDet z v α)⁻¹ *
      ∑ j : Fin 2, ∑ k : Fin 2,
        singleFreeE j z v x * singleFreeGammaMatrix z v α j k *
          star (singleFreeE k (star z) v y)

/-- Definitional unfolding of `singleFreeGreen`. -/
theorem singleFreeGreen_def (z : ℂ) (v : L2Real) (α : ℝ) (x y : ℝ) :
    singleFreeGreen z v α x y =
      freeGreen z (x - y) -
        (singleFreeGammaDet z v α)⁻¹ *
          ∑ j : Fin 2, ∑ k : Fin 2,
            singleFreeE j z v x * singleFreeGammaMatrix z v α j k *
              star (singleFreeE k (star z) v y) := by rfl

/-- Conjugate symmetry `conj(singleFreeGreen z̄ v α y x) = singleFreeGreen z v α x y` for nonreal
`z`. -/
theorem star_singleFreeGreen_conj {z : ℂ} (hz : z.im ≠ 0) (v : L2Real) (α : ℝ) (x y : ℝ) :
    star (singleFreeGreen (star z) v α y x) = singleFreeGreen z v α x y := by
  have hsum : star (∑ j : Fin 2, ∑ k : Fin 2, singleFreeE j (star z) v y *
        singleFreeGammaMatrix (star z) v α j k * star (singleFreeE k (star (star z)) v x)) =
      ∑ j : Fin 2, ∑ k : Fin 2,
        singleFreeE j z v x * singleFreeGammaMatrix z v α j k *
          star (singleFreeE k (star z) v y) := by
    simp_rw [star_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    have hmat : star (singleFreeGammaMatrix (star z) v α k j) =
        singleFreeGammaMatrix z v α j k := by
      rw [← conjTranspose_singleFreeGammaMatrix hz v α]; rfl
    rw [star_mul, star_mul, star_star, star_star, hmat]; ring
  rw [singleFreeGreen_def, singleFreeGreen_def, star_sub, star_freeGreen_conj z (y - x),
    show -(y - x) = x - y by ring, star_mul, star_inv₀, star_singleFreeGammaDet hz v α,
    hsum, mul_comm]

/-- Bounded operator corresponding to the free-perturbation kernel `(2.19d)`. -/
def singleFreeResolventCLM (z : ℂ) (v : L2Real) (α : ℝ) : L2Real →L[ℂ] L2Real :=
  freeResolventCLM z -
    (singleFreeGammaDet z v α)⁻¹ •
      ∑ j : Fin 2, ∑ k : Fin 2,
        singleFreeGammaMatrix z v α j k •
          (innerSL ℂ (singleFreeELp k (star z) v)).smulRight (singleFreeELp j z v)

/-- Definitional unfolding of `singleFreeResolventCLM`. -/
theorem singleFreeResolventCLM_def (z : ℂ) (v : L2Real) (α : ℝ) :
    singleFreeResolventCLM z v α =
      freeResolventCLM z -
        (singleFreeGammaDet z v α)⁻¹ •
          ∑ j : Fin 2, ∑ k : Fin 2,
            singleFreeGammaMatrix z v α j k •
              (innerSL ℂ (singleFreeELp k (star z) v)).smulRight (singleFreeELp j z v) := by rfl

/-- Evaluation of `singleFreeResolventCLM z v α` on `h : L2Real`. -/
theorem singleFreeResolventCLM_apply (z : ℂ) (v : L2Real) (α : ℝ) (h : L2Real) :
    singleFreeResolventCLM z v α h =
      freeResolventCLM z h -
        (singleFreeGammaDet z v α)⁻¹ •
          ∑ j : Fin 2, ∑ k : Fin 2,
            (singleFreeGammaMatrix z v α j k * ⟪singleFreeELp k (star z) v, h⟫_ℂ) •
              singleFreeELp j z v := by
  rw [singleFreeResolventCLM_def]
  simp only [sub_apply, smul_apply, sum_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, smul_smul]

/-- **Rank-at-most-2 perturbation bound** over `freeResolventCLM z` (`paper_DN_en_05.tex` line
583). -/
theorem finrank_range_singleFreeResolventCLM_sub_le_two (z : ℂ) (v : L2Real) (α : ℝ) :
    Module.finrank ℂ (LinearMap.range
      ((singleFreeResolventCLM z v α - freeResolventCLM z : L2Real →L[ℂ] L2Real) :
        L2Real →ₗ[ℂ] L2Real)) ≤ 2 :=
  finrank_range_rankTwo_le_two _ (singleFreeE1Lp z) (singleFreeE2Lp z v) fun h ↦ by
    let Γ := singleFreeGammaMatrix z v α
    refine ⟨-(singleFreeGammaDet z v α)⁻¹ * (Γ 0 0 * ⟪singleFreeE1Lp (star z), h⟫_ℂ +
        Γ 0 1 * ⟪singleFreeE2Lp (star z) v, h⟫_ℂ),
      -(singleFreeGammaDet z v α)⁻¹ * (Γ 1 0 * ⟪singleFreeE1Lp (star z), h⟫_ℂ +
        Γ 1 1 * ⟪singleFreeE2Lp (star z) v, h⟫_ℂ), ?_⟩
    rw [sub_apply, singleFreeResolventCLM_apply, sub_sub_cancel_left,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [singleFreeELp_zero, singleFreeELp_one]; dsimp only [Γ]; module

private lemma one_add_inv_ne_zero {q : ℂ} (hq : q ≠ 0) (hq1 : 1 + q ≠ 0) : 1 + q⁻¹ ≠ 0 := by
  intro h0
  exact hq1 (by calc 1 + q = q * (1 + q⁻¹) := by field_simp [hq]; ring
    _ = 0 := by rw [h0, mul_zero])

private lemma freeGammaDet_pos_alg {q : ℂ} (hq : q ≠ 0) (hq1 : 1 + q ≠ 0) (a b c : ℂ) :
    (c - 2 * I * (1 - q) / (1 + q)) * (I / (1 + q⁻¹)) -
        (-2 / (1 + q⁻¹) - a) * (-2 / (1 + q) - b) =
      (2 / (1 + q⁻¹)) *
        ((I / 2) * (c + I * (1 - q⁻¹) * a * b) - (1 + b) * (1 + q⁻¹ * a)) := by
  rw [show 1 + q⁻¹ = (1 + q) / q by field_simp [hq]; ring, show q⁻¹ = 1 / q from inv_eq_one_div q]
  field_simp [hq, hq1]
  ring_nf
  simp only [I_pow_two]
  ring

private lemma freeGreen_pos_alg {q : ℂ} (hq : q ≠ 0) (hq1 : 1 + q ≠ 0)
    {a b c γ : ℂ}
    (hγ_eq : γ = (I / 2) * (c + I * (1 - q⁻¹) * a * b) - (1 + b) * (1 + q⁻¹ * a))
    (hγ : γ ≠ 0) (u0 u1 w0 w1 : ℂ) :
    -(((2 / (1 + q⁻¹)) * γ)⁻¹ *
        ((u0 * (c - 2 * I * (1 - q) / (1 + q)) * w0 + u0 * (-2 / (1 + q⁻¹) - a) * w1) +
          (u1 * (-2 / (1 + q) - b) * w0 + u1 * (I / (1 + q⁻¹)) * w1))) =
      u0 * (I * (1 - q⁻¹)) * w0 +
        γ⁻¹ * ((u0 * (-(c + I * (1 - q⁻¹) * a * b)) * (q⁻¹ * w0) +
            u0 * (1 + q⁻¹ * a) * (w1 + w0 * (I * (1 - q⁻¹)) * b)) +
          ((u1 + u0 * (I * (1 - q⁻¹)) * a) * (1 + b) * (q⁻¹ * w0) +
            (u1 + u0 * (I * (1 - q⁻¹)) * a) * (-(I / 2)) *
              (w1 + w0 * (I * (1 - q⁻¹)) * b))) := by
  rw [show 1 + q⁻¹ = (1 + q) / q by field_simp [hq]; ring]
  rw [show q⁻¹ = 1 / q from inv_eq_one_div q] at hγ_eq ⊢
  field_simp [hq, hq1, hγ]
  rw [hγ_eq]
  field_simp [hq]
  ring_nf
  simp only [I_pow_two]
  ring

/-- Exact determinant scaling between `singleFreeGammaDet` (`(2.20d)`) and `singleGammaDet`
(`(2.20)`) whenever `z.im ≠ 0` and `1 + e^{iα} ≠ 0`. -/
theorem singleFreeGammaDet_eq_mul_singleGammaDet {z : ℂ} (hz : z.im ≠ 0) (v : L2Real) {α : ℝ}
    (hα : 1 + Complex.exp (I * α) ≠ 0) :
    singleFreeGammaDet z v α =
      (2 / (if 0 < z.im then 1 + Complex.exp (-I * α) else 1 + Complex.exp (I * α))) *
        singleGammaDet z v α := by
  have hq : Complex.exp (I * α) ≠ 0 := Complex.exp_ne_zero _
  have hpos_case : ∀ {ζ : ℂ}, 0 < ζ.im → singleFreeGammaDet ζ v α =
      (2 / (1 + Complex.exp (-I * α))) * singleGammaDet ζ v α := fun {ζ} hζ ↦ by
    have hsneg : (star ζ).im < 0 := by simp [hζ]
    have hE1 : singleE1Lp ζ α = freeGreenLp ζ := by
      rw [singleE1Lp_def, pointW_apply_pos hζ, one_smul]
    have hE1s : ⟪singleE1Lp (star ζ) α, v⟫_ℂ =
        Complex.exp (-I * α) * ⟪freeGreenLp (star ζ), v⟫_ℂ := by
      rw [singleE1Lp_def, pointW_apply_neg hsneg, inner_smul_left, ← Complex.star_def,
        star_exp_I_mul]
    have hE2 : ⟪v, singleE2Lp ζ v α⟫_ℂ = ⟪v, singleFreeE2Lp ζ v⟫_ℂ +
        I * (1 - Complex.exp (-I * α)) * ⟪freeGreenLp (star ζ), v⟫_ℂ * ⟪v, freeGreenLp ζ⟫_ℂ := by
      rw [singleE2Lp_def, singleFreeE2Lp_def, pointResolventCLM_eq_freeResolventCLM_add ζ α,
        pointBeta_apply_pos hζ]
      simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        inner_add_right, inner_smul_right]; ring
    rw [singleFreeGammaDet_def, singleFreeGammaMatrix_def, Matrix.det_fin_two_of,
      singleGammaDet_eq, hE1, hE1s, hE2]
    simp only [ite_eq_left hζ, ite_eq_right (not_lt.2 hζ.le), mul_zero, sub_zero, mul_one,
      exp_neg_I_mul_eq_inv α]
    exact freeGammaDet_pos_alg hq hα _ _ _
  rcases hz.lt_or_gt with hneg | hpos
  · have hspos : 0 < (star z).im := by simp [hneg]
    have h0 := congrArg star (hpos_case hspos)
    rw [star_singleFreeGammaDet hz v α, star_mul, star_div₀, star_ofNat, star_add, star_one,
      star_exp_neg_I_mul, star_singleGammaDet hz v α, mul_comm] at h0
    rwa [ite_eq_right (not_lt.2 hneg.le)]
  · rw [ite_eq_left hpos]; exact hpos_case hpos

/-- For nonreal `z` and `1 + e^{iα} ≠ 0`, `singleFreeGammaDet z v α ≠ 0`. -/
theorem singleFreeGammaDet_ne_zero {z : ℂ} (hz : z.im ≠ 0) (v : L2Real) {α : ℝ}
    (hα : 1 + Complex.exp (I * α) ≠ 0) : singleFreeGammaDet z v α ≠ 0 := by
  rw [singleFreeGammaDet_eq_mul_singleGammaDet hz v hα]
  refine mul_ne_zero (div_ne_zero two_ne_zero ?_) (singleGammaDet_ne_zero hz v α)
  split_ifs
  · rw [exp_neg_I_mul_eq_inv]; exact one_add_inv_ne_zero (Complex.exp_ne_zero _) hα
  · exact hα

/-- **Repaired Theorem `thm2.5` (pointwise kernel equality)**: for nonreal `z` and
`1 + e^{iα} ≠ 0`, `singleFreeGreen z v α x y = singleGreen z v α x y` for all `x, y : ℝ`. -/
theorem singleFreeGreen_eq_singleGreen {z : ℂ} (hz : z.im ≠ 0) (v : L2Real) {α : ℝ}
    (hα : 1 + Complex.exp (I * α) ≠ 0) (x y : ℝ) :
    singleFreeGreen z v α x y = singleGreen z v α x y := by
  have hq : Complex.exp (I * α) ≠ 0 := Complex.exp_ne_zero _
  have hpos_case : ∀ {ζ : ℂ}, 0 < ζ.im → ∀ s t : ℝ,
      singleFreeGreen ζ v α s t = singleGreen ζ v α s t := fun {ζ} hζ s t ↦ by
    have hsneg : (star ζ).im < 0 := by simp [hζ]
    have hdet_rel := singleFreeGammaDet_eq_mul_singleGammaDet hζ.ne' v hα
    rw [ite_eq_left hζ] at hdet_rel
    have hE1_x : pointE1 ζ α s = singleFreeE1 ζ s := by
      rw [pointE1_def, pointW_apply_pos hζ, mul_one, singleFreeE1_def]
    have hE1_y : star (pointE1 (star ζ) α t) =
        Complex.exp (-I * α) * star (singleFreeE1 (star ζ) t) := by
      rw [pointE1_def, pointW_apply_neg hsneg, star_mul, star_exp_I_mul, singleFreeE1_def]
    have hE2_x : singleE2 ζ v α s = singleFreeE2 ζ v s +
        singleFreeE1 ζ s * (I * (1 - Complex.exp (-I * α))) * ⟪freeGreenLp (star ζ), v⟫_ℂ := by
      rw [singleE2_eq_singleFreeE2_add, pointBeta_apply_pos hζ]
    have hE2_y : star (singleE2 (star ζ) v α t) = star (singleFreeE2 (star ζ) v t) +
        star (singleFreeE1 (star ζ) t) * (I * (1 - Complex.exp (-I * α))) *
          ⟪v, freeGreenLp ζ⟫_ℂ := by
      rw [singleE2_eq_singleFreeE2_add, star_add, star_mul, star_mul,
        star_pointBeta_conj ζ α, pointBeta_apply_pos hζ, star_inner, star_star]; ring
    have hE1Lp : singleE1Lp ζ α = freeGreenLp ζ := by
      rw [singleE1Lp_def, pointW_apply_pos hζ, one_smul]
    have hE1sLp : ⟪singleE1Lp (star ζ) α, v⟫_ℂ =
        Complex.exp (-I * α) * ⟪freeGreenLp (star ζ), v⟫_ℂ := by
      rw [singleE1Lp_def, pointW_apply_neg hsneg, inner_smul_left, ← Complex.star_def,
        star_exp_I_mul]
    have hE2Lp : ⟪v, singleE2Lp ζ v α⟫_ℂ = ⟪v, singleFreeE2Lp ζ v⟫_ℂ +
        I * (1 - Complex.exp (-I * α)) * ⟪freeGreenLp (star ζ), v⟫_ℂ * ⟪v, freeGreenLp ζ⟫_ℂ := by
      rw [singleE2Lp_def, singleFreeE2Lp_def, pointResolventCLM_eq_freeResolventCLM_add ζ α,
        pointBeta_apply_pos hζ]
      simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        inner_add_right, inner_smul_right]; ring
    have hdet_exp : singleGammaDet ζ v α =
        (I / 2) * (⟪v, singleFreeE2Lp ζ v⟫_ℂ +
          I * (1 - (Complex.exp (I * α))⁻¹) * ⟪freeGreenLp (star ζ), v⟫_ℂ *
            ⟪v, freeGreenLp ζ⟫_ℂ) -
          (1 + ⟪v, freeGreenLp ζ⟫_ℂ) *
            (1 + (Complex.exp (I * α))⁻¹ * ⟪freeGreenLp (star ζ), v⟫_ℂ) := by
      rw [singleGammaDet_eq, hE1Lp, hE1sLp, hE2Lp, ite_eq_left hζ, mul_one, exp_neg_I_mul_eq_inv α]
    rw [singleFreeGreen_def, singleGreen_def, pointGreen_def, pointBeta_apply_pos hζ, hdet_rel,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [singleFreeE_zero, singleFreeE_one, singleE_zero, singleE_one]
    rw [hE1_x, hE1_y, hE2_x, hE2_y, singleFreeGammaMatrix_def, singleGammaMatrix_def]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      ite_eq_left hζ, ite_eq_right (not_lt.2 hζ.le), mul_zero, sub_zero, mul_one]
    rw [hE1Lp, hE1sLp, hE2Lp, ← singleFreeE1_def ζ s, ← singleFreeE1_def (star ζ) t,
      exp_neg_I_mul_eq_inv α]
    have halg := freeGreen_pos_alg hq hα hdet_exp (singleGammaDet_ne_zero hζ.ne' v α)
      (singleFreeE1 ζ s) (singleFreeE2 ζ v s)
      (star (singleFreeE1 (star ζ) t)) (star (singleFreeE2 (star ζ) v t))
    linear_combination halg
  rcases hz.lt_or_gt with hneg | hpos
  · have hspos : 0 < (star z).im := by simp [hneg]
    have h0 := congrArg star (hpos_case hspos y x)
    rwa [star_singleFreeGreen_conj hz v α x y, star_singleGreen_conj hz v α x y] at h0
  · exact hpos_case hpos x y

/-- Almost-everywhere integral representation of `singleFreeResolventCLM z v α` with kernel
`singleFreeGreen z v α` for every `z : ℂ` and any `α : ℝ`. -/
theorem singleFreeResolventCLM_apply_ae (z : ℂ) (v : L2Real) (α : ℝ) (h : L2Real) :
    ((singleFreeResolventCLM z v α h : L2Real) : ℝ → ℂ) =ᵐ[volume]
      fun x ↦ ∫ y : ℝ, singleFreeGreen z v α x y * (h : ℝ → ℂ) y := by
  rw [singleFreeResolventCLM_apply, sub_eq_add_neg, ← neg_smul]
  refine (rankTwoKernel_apply_ae (-(singleFreeGammaDet z v α)⁻¹) (singleFreeGammaMatrix z v α)
    (integrable_freeGreen_sub_mul z h) (freeResolventCLM_apply_ae z h)
    (fun j ↦ coeFn_singleFreeELp z j v) (fun k ↦ coeFn_singleFreeELp (star z) k v)).mono
    fun x hx ↦ ?_
  dsimp only at hx ⊢; rw [hx]
  exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; rw [singleFreeGreen_def]; ring)

/-- **Repaired Theorem `thm2.5` (operator equality)**: for nonreal `z` and `1 + e^{iα} ≠ 0`,
`singleFreeResolventCLM z v α = singleResolventCLM z v α`. -/
theorem singleFreeResolventCLM_eq_singleResolventCLM {z : ℂ} (hz : z.im ≠ 0) (v : L2Real) {α : ℝ}
    (hα : 1 + Complex.exp (I * α) ≠ 0) :
    singleFreeResolventCLM z v α = singleResolventCLM z v α := by
  ext1 h; apply Lp.ext
  filter_upwards [singleFreeResolventCLM_apply_ae z v α h,
    singleResolventCLM_apply_ae z v α h] with x hx1 hx2
  rw [hx1, hx2]
  exact integral_congr_ae (.of_forall fun y ↦ by
    dsimp only; rw [singleFreeGreen_eq_singleGreen hz v hα x y])

/-- **Repaired Theorem `thm2.5` (resolvent identification)**: for nonreal `z` and
`1 + e^{iα} ≠ 0`, `(singleMomentum v α - z I)⁻¹ = singleFreeResolventCLM z v α`. -/
theorem singleMomentum_subInv_eq_singleFreeResolventCLM {z : ℂ} (hz : z.im ≠ 0) (v : L2Real)
    {α : ℝ} (hα : 1 + Complex.exp (I * α) ≠ 0) :
    (singleMomentum v α).subInv z = singleFreeResolventCLM z v α := by
  rw [singleMomentum_subInv_eq hz v α, singleFreeResolventCLM_eq_singleResolventCLM hz v hα]

/-- **Repaired Theorem `thm2.5` (`(2.18d)`–`(2.20d)`)**: for nonreal `z` and `1 + e^{iα} ≠ 0`,
`(singleMomentum v α).subInv z` is an integral operator with kernel `singleFreeGreen z v α`. -/
theorem singleMomentum_subInv_apply_ae_singleFreeGreen {z : ℂ} (hz : z.im ≠ 0) (v : L2Real)
    {α : ℝ} (hα : 1 + Complex.exp (I * α) ≠ 0) (h : L2Real) :
    (((singleMomentum v α).subInv z h : L2Real) : ℝ → ℂ) =ᵐ[volume]
      fun x ↦ ∫ y : ℝ, singleFreeGreen z v α x y * (h : ℝ → ℂ) y := by
  rw [singleMomentum_subInv_eq_singleFreeResolventCLM hz v hα]
  exact singleFreeResolventCLM_apply_ae z v α h

/-- **Erratum E2 counterexample** (`paper_DN_en_05.tex` Theorem `thm2.5`, lines 563–597):
at `v = 0`, `α = π`, and `z = i`, the denominator `1 + e^{iπ} = 0` in `(2.20d)` vanishes; under
Lean's division-by-zero totalization `singleFreeGammaMatrix I 0 π = 0`,
`singleFreeGammaDet I 0 π = 0`, and `singleFreeGreen I 0 π x y = freeGreen I (x - y)`, whereas
`(singleMomentum 0 π).subInv I ≠ singleFreeResolventCLM I 0 π` and `(2.18d)` fails to hold for all
`h ∈ L²(ℝ; ℂ)`. -/
theorem thm2_5_missing_hypothesis_counterexample :
    1 + Complex.exp (I * (Real.pi : ℂ)) = 0 ∧
      singleFreeGammaMatrix I 0 Real.pi = 0 ∧
      singleFreeGammaDet I 0 Real.pi = 0 ∧
      (∀ x y : ℝ, singleFreeGreen I 0 Real.pi x y = freeGreen I (x - y)) ∧
      (singleMomentum 0 Real.pi).subInv I ≠ singleFreeResolventCLM I 0 Real.pi ∧
      ¬ ∀ h : L2Real, (((singleMomentum 0 Real.pi).subInv I h : L2Real) : ℝ → ℂ) =ᵐ[volume]
        fun x ↦ ∫ y : ℝ, singleFreeGreen I 0 Real.pi x y * (h : ℝ → ℂ) y := by
  have hexp_pi : Complex.exp (I * (Real.pi : ℂ)) = -1 := by
    simpa [mul_comm] using Complex.exp_pi_mul_I
  have hden_pos : 1 + Complex.exp (I * (Real.pi : ℂ)) = 0 := by rw [hexp_pi]; ring
  have hden_neg : 1 + Complex.exp (-I * (Real.pi : ℂ)) = 0 := by
    rw [exp_neg_I_mul_eq_inv, hexp_pi]; norm_num
  have hmat : singleFreeGammaMatrix I 0 Real.pi = 0 := by
    ext i j
    rw [singleFreeGammaMatrix_def, singleFreeE2Lp_def, map_zero, hden_pos, hden_neg]
    fin_cases i <;> fin_cases j <;> simp
  have hdet : singleFreeGammaDet I 0 Real.pi = 0 := by
    rw [singleFreeGammaDet_def, hmat, Matrix.det_zero]
  have hker : ∀ x y : ℝ, singleFreeGreen I 0 Real.pi x y = freeGreen I (x - y) := fun x y ↦ by
    rw [singleFreeGreen_def, hdet, inv_zero, zero_mul, sub_zero]
  have hop_eq : singleFreeResolventCLM I 0 Real.pi = freeResolventCLM I := by
    rw [singleFreeResolventCLM_def, hdet, inv_zero, zero_smul, sub_zero]
  have hI : (I : ℂ).im ≠ 0 := by simp
  have hne : (singleMomentum 0 Real.pi).subInv I ≠ singleFreeResolventCLM I 0 Real.pi := by
    rw [hop_eq, singleMomentum_zero_eq_pointMomentum, ← freeMomentum_subInv_eq hI,
      ← pointMomentum_zero]
    intro heq
    have hpt := eq_of_isSelfAdjoint_of_subInv_eq (isSelfAdjoint_pointMomentum Real.pi)
      (isSelfAdjoint_pointMomentum 0) hI heq
    have hexp_eq := (pointMomentum_eq_iff Real.pi 0).1 hpt
    rw [hexp_pi, Complex.ofReal_zero, mul_zero, Complex.exp_zero] at hexp_eq
    norm_num at hexp_eq
  refine ⟨hden_pos, hmat, hdet, hker, hne, fun hall ↦ hne ?_⟩
  ext1 h; apply Lp.ext
  filter_upwards [hall h, singleFreeResolventCLM_apply_ae I 0 Real.pi h] with x hx1 hx2
  exact hx1.trans hx2.symm

end FreePerturbationResolvent

end

end Papers.arxiv_2312_15775
