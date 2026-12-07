module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arindam Chakraborty, "Bi-orthogonal spinors
   associated to T -pseudo-Hermitian Rashba Hamiltonian : Time reversal in Clifford Algebra
   Cl3(R) and Pseudo-Supersymmetry", arXiv:2304.08097 (v1), https://arxiv.org/abs/2304.08097.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08097.LevyLeblond
public import Papers.arxiv_2304_08097.RashbaHamiltonian
public import Papers.arxiv_2304_08097.TimeReversalClifford
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# $\mathcal{T}$-Pseudo-Hermiticity, Supersymmetry, and Pseudo-Supersymmetry

This module formalizes Section 6.1 operator-level $\mathcal{T}$-pseudo-Hermiticity (lines 561–570,
plus magnetic-field $\mathcal{T}$-pseudo-Hermiticity from Section 4 Remark 5, line 357), Section
6.2.1 Remark 11 on time reversal of generalized Clifford momenta (lines 720–722), and Section 7 on
SUSY and pseudo-SUSY structure (`main.tex`, lines 778–818) of Arindam Chakraborty,
*Bi-orthogonal spinors associated to $\mathcal{T}$-pseudo-Hermitian Rashba Hamiltonian :
Time reversal in Clifford Algebra $Cl_3(\mathbb{R})$ and Pseudo-Supersymmetry*
(`arXiv:2304.08097v1`), under standard Lean axioms.

## Main declarations

- `timeRevField`, `timeRevFieldInv`, `timeRev_momOp`, `timeRev_momOp2D`: coordinate-space fermionic
  time reversal $\mathcal{T}$ ($\mathcal{T}^2 = -1$, $\mathcal{T}^{-1} = -\mathcal{T}$) and
  momentum reflection $\mathcal{T}^{-1} P_j \mathcal{T} = -P_j$.
- `rashbaSymbolPlus_timeRev_pseudoHermitian`, `rashba2DPlus_timeRev_pseudoHermitian`,
  `rashbaPlus_timeRev_pseudoHermitian`, `rashbaMagPlus_timeRev_pseudoHermitian`:
  $\mathcal{T}^{-1} R^\pm_{\pm\gamma} \mathcal{T} = (R^\pm_{\pm\gamma})^\dagger = R^\pm_{\mp\gamma}$
  and magnetic-field $\mathcal{T}$-pseudo-Hermiticity under $\mathbf{A}^v \mapsto -\mathbf{A}^v$.
- `wpSymbolA`, `wpSymbolB`, `timeRev_cliffordMomentum_rashbaPot`,
  `wpSymbol_not_hermitian_not_pseudoHermitian`: Section 6.2.1 Remark 11
  ($\mathcal{T}^{-1}\wp_\gamma^{A,B}\mathcal{T} = \wp_{-\gamma}^{A,B}$, and non-Hermiticity /
  non-$\mathcal{T}$-pseudo-Hermiticity of $\wp_\gamma^{A,B}$ for $\alpha \neq 0$).
- `susyThetaPlusSym`, `susyThetaMinusSym`, `susyHamSym`, `susyThetaPlusOp`, `susyThetaMinusOp`,
  `susyHamOp`, `wittenParity`, `susyEvenSubspace`, `susyOddSubspace`: Section 7 supercharges
  $\Theta^\pm_{\pm\gamma}$, nilpotency $(\Theta^\pm_{\pm\gamma})^2 = 0$, anticommutator
  $H^{\mathrm{SUSY}}_{\pm\gamma} = \{\Theta^+_{\pm\gamma}, \Theta^-_{\pm\gamma}\}$, conservation
  $[H^{\mathrm{SUSY}}_{\pm\gamma}, \Theta^\pm_{\pm\gamma}] = 0$, $\mathbb{Z}_2$-grading, and Witten
  parity algebra.
- `deltaPseudoAdjSym`, `deltaPseudoAdjOp`, `psusyLambdaPlusSym`, `psusyLambdaMinusSym`,
  `psusyHamSym`, `superTimeRevSym`, `superTimeRevField`: Mostafazadeh $\mathcal{T}$-pseudo-adjoint
  $(\Delta^B_{\pm\gamma})^{\#} = \mathcal{T}^{-1}(\wp^B_{\pm\gamma})^\dagger\mathcal{T} =
  \wp^A_{\pm\gamma}$, equality $H^{\mathrm{pSUSY}}_{\pm\gamma} = H^{\mathrm{SUSY}}_{\pm\gamma}$,
  intertwining relations, and super-time-reversal $\mathfrak{T}$ conjugation
  $\mathfrak{T}^{-1}(\Lambda^+_{\pm\gamma})^\dagger\mathfrak{T} = \Lambda^-_{\pm\gamma}$.
-/

public section

open Matrix Complex
open scoped ComplexConjugate

namespace Papers.arxiv_2304_08097

/-! ### Coordinate-space fermionic time reversal and `T`-pseudo-Hermiticity of `R^±_{±γ}` -/

/-- Fermionic time reversal `(T ψ)(x) = (-ψ₂(x)*, ψ₁(x)*)ᵀ` on two-component spinor fields. -/
noncomputable def timeRevField {α : Type*} (ψ : α → (Fin 2 → ℂ)) (x : α) : Fin 2 → ℂ :=
  ![-conj (ψ x 1), conj (ψ x 0)]

/-- Inverse fermionic time reversal `(T⁻¹ ψ)(x) = -(T ψ)(x) = (ψ₂(x)*, -ψ₁(x)*)ᵀ`. -/
noncomputable def timeRevFieldInv {α : Type*} (ψ : α → (Fin 2 → ℂ)) (x : α) : Fin 2 → ℂ :=
  ![conj (ψ x 1), -conj (ψ x 0)]

@[simp]
lemma timeRevField_sq {α : Type*} (ψ : α → (Fin 2 → ℂ)) :
    timeRevField (timeRevField ψ) = -ψ := by
  ext x i; fin_cases i <;> simp [timeRevField]

@[simp]
lemma timeRevFieldInv_timeRevField {α : Type*} (ψ : α → (Fin 2 → ℂ)) :
    timeRevFieldInv (timeRevField ψ) = ψ := by
  ext x i; fin_cases i <;> simp [timeRevField, timeRevFieldInv]

@[simp]
lemma timeRevField_timeRevFieldInv {α : Type*} (ψ : α → (Fin 2 → ℂ)) :
    timeRevField (timeRevFieldInv ψ) = ψ := by
  ext x i; fin_cases i <;> simp [timeRevField, timeRevFieldInv]

private noncomputable def timeRevVecCLM : (Fin 2 → ℂ) →L[ℝ] (Fin 2 → ℂ) :=
  let cCLM : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  ContinuousLinearMap.pi fun i : Fin 2 ↦
    match i with
    | 0 => -(cCLM.comp (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)))
    | 1 => cCLM.comp (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2))

private lemma timeRevVecCLM_apply (v : Fin 2 → ℂ) :
    timeRevVecCLM v = ![-conj (v 1), conj (v 0)] := by
  ext i; fin_cases i <;> rfl

private lemma differentiableAt_timeRevField {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ψ : V → (Fin 2 → ℂ)} {x : V} (hψ : DifferentiableAt ℝ ψ x) :
    DifferentiableAt ℝ (timeRevField ψ) x := by
  have hfun : timeRevField ψ = timeRevVecCLM ∘ ψ :=
    funext fun y ↦ (timeRevVecCLM_apply (ψ y)).symm
  rw [hfun]
  exact timeRevVecCLM.differentiableAt.comp x hψ

private lemma contDiffAt_timeRevField {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ψ : V → (Fin 2 → ℂ)} {x : V} {n : ℕ} (hψ : ContDiffAt ℝ (n : ℕ) ψ x) :
    ContDiffAt ℝ (n : ℕ) (timeRevField ψ) x := by
  have hfun : timeRevField ψ = timeRevVecCLM ∘ ψ :=
    funext fun y ↦ (timeRevVecCLM_apply (ψ y)).symm
  rw [hfun]
  exact timeRevVecCLM.contDiff.contDiffAt.comp x hψ

private lemma fderiv_timeRevField {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ψ : V → (Fin 2 → ℂ)} {x : V} (hψ : DifferentiableAt ℝ ψ x) (v : V) :
    fderiv ℝ (timeRevField ψ) x v = ![-conj (fderiv ℝ ψ x v 1), conj (fderiv ℝ ψ x v 0)] := by
  have h := (timeRevVecCLM.hasFDerivAt.comp x hψ.hasFDerivAt).fderiv
  have hfun : timeRevField ψ = timeRevVecCLM ∘ ψ :=
    funext fun y ↦ (timeRevVecCLM_apply (ψ y)).symm
  rw [hfun, h, ContinuousLinearMap.comp_apply, timeRevVecCLM_apply]

/-- Momentum time-reversal reflection `T⁻¹ P_j T = -P_j` on 3D spinor fields (Section 6.1,
line 567). -/
theorem timeRev_momOp (j : Fin 3) {ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ)} {x : Fin 3 → ℝ}
    (hψ : DifferentiableAt ℝ ψ x) :
    timeRevFieldInv (momOp j (timeRevField ψ)) x = -momOp j ψ x := by
  rw [timeRevFieldInv, momOp_def, partialDir_def, fderiv_timeRevField hψ]
  ext i; fin_cases i <;> simp [momOp_def, partialDir_def]

/-- Momentum time-reversal reflection `T⁻¹ P_j T = -P_j` on 2D spinor fields (Section 6.1,
line 567). -/
theorem timeRev_momOp2D (j : Fin 2) {ψ : (Fin 2 → ℝ) → (Fin 2 → ℂ)} {x : Fin 2 → ℝ}
    (hψ : DifferentiableAt ℝ ψ x) :
    timeRevFieldInv (momOp2D j (timeRevField ψ)) x = -momOp2D j ψ x := by
  rw [timeRevFieldInv, momOp2D_def, partialDir2D_def, fderiv_timeRevField hψ]
  ext i; fin_cases i <;> simp [momOp2D_def, partialDir2D_def]

/-- Double momentum conjugation `T⁻¹ P_j² T = P_j²` on `C²` 2D spinor fields. -/
theorem timeRev_momOp2D_sq (j : Fin 2) {ψ : (Fin 2 → ℝ) → (Fin 2 → ℂ)} {x : Fin 2 → ℝ}
    (hψ : ContDiffAt ℝ 2 ψ x) :
    timeRevFieldInv (momOp2D j (momOp2D j (timeRevField ψ))) x = momOp2D j (momOp2D j ψ) x := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ ψ) x :=
    (hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hd_mom : DifferentiableAt ℝ (momOp2D j ψ) x := by
    have hfun : momOp2D j ψ =
        ((-I : ℂ) • ContinuousLinearMap.id ℝ (Fin 2 → ℂ)) ∘
          (ContinuousLinearMap.apply ℝ (Fin 2 → ℂ) (stdBasis2 j)) ∘ fderiv ℝ ψ :=
      funext fun y ↦ by simp [momOp2D_def, partialDir2D_def]
    rw [hfun]
    exact ((-I : ℂ) • ContinuousLinearMap.id ℝ (Fin 2 → ℂ)).differentiableAt.comp x
      ((ContinuousLinearMap.apply ℝ (Fin 2 → ℂ) (stdBasis2 j)).differentiableAt.comp x hfd)
  have hloc : momOp2D j (timeRevField ψ) =ᶠ[nhds x] fun y ↦ -timeRevField (momOp2D j ψ) y := by
    have hev : ∀ᶠ y in nhds x, DifferentiableAt ℝ ψ y :=
      (hψ.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
    filter_upwards [hev] with y hy
    ext a; fin_cases a <;>
      simp [momOp2D_def, partialDir2D_def, fderiv_timeRevField hy, timeRevField]
  have hneg_clm : HasFDerivAt (fun y ↦ -timeRevField (momOp2D j ψ) y)
      (-fderiv ℝ (timeRevField (momOp2D j ψ)) x) x :=
    (differentiableAt_timeRevField hd_mom).hasFDerivAt.neg
  have hf2 : partialDir2D j (momOp2D j (timeRevField ψ)) x =
      -partialDir2D j (timeRevField (momOp2D j ψ)) x := by
    rw [partialDir2D_def, partialDir2D_def, hloc.fderiv_eq, hneg_clm.fderiv]; rfl
  rw [timeRevFieldInv, momOp2D_def, hf2, partialDir2D_def, fderiv_timeRevField hd_mom]
  ext a; fin_cases a <;> simp [momOp2D_def, partialDir2D_def]

/-- Double momentum conjugation `T⁻¹ P_j² T = P_j²` on `C²` 3D spinor fields. -/
theorem timeRev_momOp_sq (j : Fin 3) {ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ)} {x : Fin 3 → ℝ}
    (hψ : ContDiffAt ℝ 2 ψ x) :
    timeRevFieldInv (momOp j (momOp j (timeRevField ψ))) x = momOp j (momOp j ψ) x := by
  have hd_mom := differentiableAt_momOp j hψ
  have hloc : momOp j (timeRevField ψ) =ᶠ[nhds x] fun y ↦ -timeRevField (momOp j ψ) y := by
    have hev : ∀ᶠ y in nhds x, DifferentiableAt ℝ ψ y :=
      (hψ.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
    filter_upwards [hev] with y hy
    ext a; fin_cases a <;>
      simp [momOp_def, partialDir_def, fderiv_timeRevField hy, timeRevField]
  have hneg_clm : HasFDerivAt (fun y ↦ -timeRevField (momOp j ψ) y)
      (-fderiv ℝ (timeRevField (momOp j ψ)) x) x :=
    (differentiableAt_timeRevField hd_mom).hasFDerivAt.neg
  have hf2 : partialDir j (momOp j (timeRevField ψ)) x =
      -partialDir j (timeRevField (momOp j ψ)) x := by
    rw [partialDir_def, partialDir_def, hloc.fderiv_eq, hneg_clm.fderiv]; rfl
  rw [timeRevFieldInv, momOp_def, hf2, partialDir_def, fderiv_timeRevField hd_mom]
  ext a; fin_cases a <;> simp [momOp_def, partialDir_def]

private lemma timeRevFieldInv_mulVec {α : Type*} (M : Matrix (Fin 2) (Fin 2) ℂ)
    (f : α → (Fin 2 → ℂ)) (x : α) :
    timeRevFieldInv (fun y ↦ M *ᵥ f y) x = timeRevOpConj M *ᵥ timeRevFieldInv f x := by
  ext i; fin_cases i <;>
    simp [timeRevFieldInv, timeRevOpConj_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

private lemma timeRevFieldInv_add {α : Type*} (f g : α → (Fin 2 → ℂ)) (x : α) :
    timeRevFieldInv (fun y ↦ f y + g y) x = timeRevFieldInv f x + timeRevFieldInv g x := by
  ext i; fin_cases i <;> simp [timeRevFieldInv]; ring

private lemma timeRevFieldInv_sub {α : Type*} (f g : α → (Fin 2 → ℂ)) (x : α) :
    timeRevFieldInv (fun y ↦ f y - g y) x = timeRevFieldInv f x - timeRevFieldInv g x := by
  ext i; fin_cases i <;> simp [timeRevFieldInv]; ring

private lemma timeRevFieldInv_smul {α : Type*} (c : ℂ) (f : α → (Fin 2 → ℂ)) (x : α) :
    timeRevFieldInv (fun y ↦ c • f y) x = conj c • timeRevFieldInv f x := by
  ext i; fin_cases i <;> simp [timeRevFieldInv]

private lemma timeRevFieldInv_smul_fn {α : Type*} (c : α → ℂ) (f : α → (Fin 2 → ℂ)) (x : α) :
    timeRevFieldInv (fun y ↦ c y • f y) x = conj (c x) • timeRevFieldInv f x := by
  ext i; fin_cases i <;> simp [timeRevFieldInv]

/-- Momentum-symbol `T`-pseudo-Hermiticity (Section 6.1, `main.tex`, line 569):
`T⁻¹ R^±_γ(-p) T = (R^±_γ(p))† = R^±_{-γ}(p)` for `|γ| < 1`. -/
theorem rashbaSymbolPlus_timeRev_pseudoHermitian {γ : ℝ} (hγ : |γ| < 1) (β : ℝ)
    (p : Fin 2 → ℝ) :
    timeRevOpConj (rashbaSymbolPlus γ β (-p)) = (rashbaSymbolPlus γ β p)ᴴ ∧
    (rashbaSymbolPlus γ β p)ᴴ = rashbaSymbolPlus (-γ) β p ∧
    timeRevOpConj (rashbaSymbolMinus γ β (-p)) = (rashbaSymbolMinus γ β p)ᴴ ∧
    (rashbaSymbolMinus γ β p)ᴴ = rashbaSymbolMinus (-γ) β p := by
  have hsub : ∀ A B : Matrix (Fin 2) (Fin 2) ℂ,
      timeRevOpConj (A - B) = timeRevOpConj A - timeRevOpConj B := fun A B ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> simp [timeRevOpConj_eq] <;> ring
  have hp : timeRevOpConj (rashbaSymbolPlus γ β (-p)) = rashbaSymbolPlus (-γ) β p := by
    rw [rashbaSymbolPlus_def, rashbaSymbolPlus_def, timeRevOpConj_add, timeRevOpConj_smul,
      timeRevOpConj_one, timeRevOpConj_smul, hsub, timeRevOpConj_smul, timeRevOpConj_smul,
      timeRevOpConj_e31Gamma hγ, timeRevOpConj_e23Gamma,
      ← e31Gamma_eq_I_smul (by simpa using hγ), ← e23Gamma_eq_I_smul]
    ext a b; simp [Pi.neg_apply, map_ofNat]; ring
  have hm : timeRevOpConj (rashbaSymbolMinus γ β (-p)) = rashbaSymbolMinus (-γ) β p := by
    simpa [rashbaSymbolMinus_def] using
      (show timeRevOpConj (rashbaSymbolPlus γ (-β) (-p)) = rashbaSymbolPlus (-γ) (-β) p by
        rw [rashbaSymbolPlus_def, rashbaSymbolPlus_def, timeRevOpConj_add, timeRevOpConj_smul,
          timeRevOpConj_one, timeRevOpConj_smul, hsub, timeRevOpConj_smul, timeRevOpConj_smul,
          timeRevOpConj_e31Gamma hγ, timeRevOpConj_e23Gamma,
          ← e31Gamma_eq_I_smul (by simpa using hγ), ← e23Gamma_eq_I_smul]
        ext a b; simp [Pi.neg_apply, map_ofNat]; ring)
  exact ⟨hp.trans (rashbaSymbolPlus_conjTranspose hγ β p).symm,
    rashbaSymbolPlus_conjTranspose hγ β p,
    hm.trans (rashbaSymbolMinus_conjTranspose hγ β p).symm,
    rashbaSymbolMinus_conjTranspose hγ β p⟩

/-- PDE operator-level `T`-pseudo-Hermiticity of `rashba2DPlus` and `rashba2DMinus` (Section 6.1,
line 569): `T⁻¹ R^±_γ T = R^±_{-γ}` on `C²` 2D spinor fields (`|γ| < 1`). -/
theorem rashba2DPlus_timeRev_pseudoHermitian {γ : ℝ} (hγ : |γ| < 1) (β : ℝ)
    {ψ : (Fin 2 → ℝ) → (Fin 2 → ℂ)} {x : Fin 2 → ℝ} (hψ : ContDiffAt ℝ 2 ψ x) :
    timeRevFieldInv (rashba2DPlus γ β (timeRevField ψ)) x = rashba2DPlus (-γ) β ψ x ∧
    timeRevFieldInv (rashba2DMinus γ β (timeRevField ψ)) x = rashba2DMinus (-γ) β ψ x := by
  have hng : |-γ| < 1 := by simpa using hγ
  have hψd := hψ.differentiableAt (by norm_num)
  have haux : ∀ b : ℝ,
      timeRevFieldInv (rashba2DPlus γ b (timeRevField ψ)) x = rashba2DPlus (-γ) b ψ x := fun b ↦ by
    rw [show rashba2DPlus γ b (timeRevField ψ) = fun y ↦
        (1 / 2 : ℂ) • (momOp2D 0 (momOp2D 0 (timeRevField ψ)) y +
            momOp2D 1 (momOp2D 1 (timeRevField ψ)) y + ((b : ℂ) ^ 2) • timeRevField ψ y) +
          (I * (b : ℂ)) • ((e31Gamma γ) *ᵥ momOp2D 0 (timeRevField ψ) y -
            (e23Gamma γ) *ᵥ momOp2D 1 (timeRevField ψ) y) from
      funext (rashba2DPlus_def γ b (timeRevField ψ))]
    rw [timeRevFieldInv_add, timeRevFieldInv_smul, timeRevFieldInv_add, timeRevFieldInv_add,
      timeRevFieldInv_smul, timeRevFieldInv_smul, timeRevFieldInv_sub, timeRevFieldInv_mulVec,
      timeRevFieldInv_mulVec, timeRev_momOp2D_sq 0 hψ, timeRev_momOp2D_sq 1 hψ,
      timeRev_momOp2D 0 hψd, timeRev_momOp2D 1 hψd, timeRevFieldInv_timeRevField,
      timeRevOpConj_e31Gamma hγ, timeRevOpConj_e23Gamma,
      ← e31Gamma_eq_I_smul hng, ← e23Gamma_eq_I_smul, rashba2DPlus_def]
    ext a; simp [Matrix.mulVec_neg, map_ofNat]; ring
  refine ⟨haux β, ?_⟩
  rw [show rashba2DMinus γ β (timeRevField ψ) = rashba2DPlus γ (-β) (timeRevField ψ) from
    funext (rashba2DMinus_def γ β (timeRevField ψ)), rashba2DMinus_def]
  exact haux (-β)

/-- PDE operator-level `T`-pseudo-Hermiticity of 3D `rashbaPlus` and `rashbaMinus` (`|γ| < 1`). -/
theorem rashbaPlus_timeRev_pseudoHermitian {γ : ℝ} (hγ : |γ| < 1) (β : ℝ)
    {ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ)} {x : Fin 3 → ℝ} (hψ : ContDiffAt ℝ 2 ψ x) :
    timeRevFieldInv (rashbaPlus γ β (timeRevField ψ)) x = rashbaPlus (-γ) β ψ x ∧
    timeRevFieldInv (rashbaMinus γ β (timeRevField ψ)) x = rashbaMinus (-γ) β ψ x := by
  have hng : |-γ| < 1 := by simpa using hγ
  have hψd := hψ.differentiableAt (by norm_num)
  have haux : ∀ b : ℝ,
      timeRevFieldInv (rashbaPlus γ b (timeRevField ψ)) x = rashbaPlus (-γ) b ψ x := fun b ↦ by
    rw [show rashbaPlus γ b (timeRevField ψ) = fun y ↦
        (1 / 2 : ℂ) • (momOp 0 (momOp 0 (timeRevField ψ)) y +
            momOp 1 (momOp 1 (timeRevField ψ)) y + ((b : ℂ) ^ 2) • timeRevField ψ y) +
          (I * (b : ℂ)) • ((e31Gamma γ) *ᵥ momOp 0 (timeRevField ψ) y -
            (e23Gamma γ) *ᵥ momOp 1 (timeRevField ψ) y) from
      funext (rashbaPlus_def γ b (timeRevField ψ))]
    rw [timeRevFieldInv_add, timeRevFieldInv_smul, timeRevFieldInv_add, timeRevFieldInv_add,
      timeRevFieldInv_smul, timeRevFieldInv_smul, timeRevFieldInv_sub, timeRevFieldInv_mulVec,
      timeRevFieldInv_mulVec, timeRev_momOp_sq 0 hψ, timeRev_momOp_sq 1 hψ,
      timeRev_momOp 0 hψd, timeRev_momOp 1 hψd, timeRevFieldInv_timeRevField,
      timeRevOpConj_e31Gamma hγ, timeRevOpConj_e23Gamma,
      ← e31Gamma_eq_I_smul hng, ← e23Gamma_eq_I_smul, rashbaPlus_def]
    ext a; simp [Matrix.mulVec_neg, map_ofNat]; ring
  refine ⟨haux β, ?_⟩
  rw [show rashbaMinus γ β (timeRevField ψ) = rashbaPlus γ (-β) (timeRevField ψ) from
    funext (rashbaMinus_def γ β (timeRevField ψ)), rashbaMinus_def]
  exact haux (-β)

/-! ### Section 6.2.1 Remark 11 (lines 720–722): Time reversal of `℘_γ^{A, B}` -/

/-- Section 4 Remark 5 (line 357): under magnetic time reversal `A^v ↦ -A^v*` (so `B ↦ -B*`),
the magnetic Rashba Hamiltonian satisfies `T⁻¹ H^+_γ(-A^v*) T = H^+_{-γ}(A^v)`. -/
theorem rashbaMagPlus_timeRev_pseudoHermitian (γ β : ℝ) (Av : Fin 2 → (Fin 3 → ℝ) → ℂ)
    {ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ)} {x : Fin 3 → ℝ}
    (hψ : ContDiffAt ℝ 2 ψ x) (hAv : ∀ i, DifferentiableAt ℝ (Av i) x) :
    let AvT : Fin 2 → (Fin 3 → ℝ) → ℂ := fun i y ↦ -conj (Av i y)
    timeRevFieldInv (rashbaMagPlus γ β AvT (timeRevField ψ)) x = rashbaMagPlus (-γ) β Av ψ x := by
  intro AvT
  have hcov : ∀ (s : ℝ) (f : (Fin 3 → ℝ) → (Fin 2 → ℂ)) {y : Fin 3 → ℝ}
      (hf : DifferentiableAt ℝ f y),
      timeRevFieldInv (wpMag γ AvT (rashbaAlpha β) s (timeRevField f)) y =
        wpMag (-γ) Av (rashbaAlpha β) s f y := by
    intro s f y hf
    have hwp_eq : wpMag γ AvT (rashbaAlpha β) s (timeRevField f) =
        fun z ↦ ∑ j : Fin 3, (eGamma γ j) *ᵥ
          (momOp j (timeRevField f) z +
            (magPot AvT (rashbaAlpha β) s j z) • timeRevField f z) :=
      funext fun z ↦ by rw [wpMag_def, cliffordMomentum_def]
    rw [hwp_eq]
    simp only [Fin.sum_univ_three, timeRevFieldInv_add, timeRevFieldInv_mulVec,
      timeRevOpConj_eGamma, timeRev_momOp _ hf, timeRevFieldInv_smul_fn,
      timeRevFieldInv_timeRevField, wpMag_def, cliffordMomentum_def]
    have hpot : ∀ j : Fin 3, conj (magPot AvT (rashbaAlpha β) s j y) =
        -magPot Av (rashbaAlpha β) s j y := fun j ↦ by
      fin_cases j <;> simp [magPot_def, AvT]
    rw [hpot 0, hpot 1, hpot 2]
    ext a; simp [Matrix.neg_mulVec, Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_smul]
  have hcCLM : Differentiable ℝ (Complex.conjCLE.toContinuousLinearMap : ℂ →L[ℝ] ℂ) :=
    Complex.conjCLE.toContinuousLinearMap.differentiable
  have hAvT : ∀ k : Fin 3, DifferentiableAt ℝ (magPot AvT (rashbaAlpha β) (-1) k) x := fun k ↦ by
    have hk : k = 0 ∨ k = 1 ∨ k = 2 := by decide +revert
    rcases hk with rfl | rfl | rfl
    · rw [show magPot AvT (rashbaAlpha β) (-1) 0 = fun y ↦ -conj (Av 0 y) from
        funext fun y ↦ by simp [magPot_def, AvT]]
      exact (hcCLM.differentiableAt.comp x (hAv 0)).neg
    · rw [show magPot AvT (rashbaAlpha β) (-1) 1 = fun y ↦ -conj (Av 1 y) from
        funext fun y ↦ by simp [magPot_def, AvT]]
      exact (hcCLM.differentiableAt.comp x (hAv 1)).neg
    · rw [show magPot AvT (rashbaAlpha β) (-1) 2 =
          fun _ ↦ ((-1 : ℝ) : ℂ) * I * (rashbaAlpha β 2 : ℂ) from
        funext fun y ↦ by simp [magPot_def]]
      exact differentiableAt_const _
  have htr_c2 : ContDiffAt ℝ 2 (timeRevField ψ) x := contDiffAt_timeRevField hψ
  have hwp_diff : DifferentiableAt ℝ (wpMag γ AvT (rashbaAlpha β) (-1) (timeRevField ψ)) x := by
    rw [show wpMag γ AvT (rashbaAlpha β) (-1) (timeRevField ψ) =
          fun z ↦ ∑ j : Fin 3, (eGamma γ j) *ᵥ
            (momOp j (timeRevField ψ) z +
              (magPot AvT (rashbaAlpha β) (-1) j z) • timeRevField ψ z) from
        funext fun z ↦ by rw [wpMag_def, cliffordMomentum_def]]
    exact DifferentiableAt.fun_sum fun j _ ↦
      differentiableAt_mulVec (eGamma γ j)
        ((differentiableAt_momOp j htr_c2).add
          (differentiableAt_smul_spinor (hAvT j) (htr_c2.differentiableAt (by norm_num))))
  have hloc : wpMag γ AvT (rashbaAlpha β) (-1) (timeRevField ψ) =ᶠ[nhds x]
      timeRevField (wpMag (-γ) Av (rashbaAlpha β) (-1) ψ) := by
    have hev : ∀ᶠ y in nhds x, DifferentiableAt ℝ ψ y :=
      (hψ.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
    filter_upwards [hev] with y hy
    have h10 := congrFun (hcov (-1) ψ hy) 0
    have h11 := congrFun (hcov (-1) ψ hy) 1
    simp only [timeRevFieldInv, Matrix.cons_val_zero, Matrix.cons_val_one] at h10 h11
    ext a; rcases Fin.exists_fin_two.mp ⟨a, rfl⟩ with rfl | rfl
    · simp only [timeRevField, Matrix.cons_val_zero, ← h11, map_neg, conj_conj, neg_neg]
    · simp only [timeRevField, Matrix.cons_val_one, Matrix.cons_val_zero, ← h10, conj_conj]
  have hinner_diff : DifferentiableAt ℝ (wpMag (-γ) Av (rashbaAlpha β) (-1) ψ) x := by
    have h1 : timeRevFieldInv (wpMag γ AvT (rashbaAlpha β) (-1) (timeRevField ψ)) =ᶠ[nhds x]
        wpMag (-γ) Av (rashbaAlpha β) (-1) ψ := by
      filter_upwards [hloc] with y hy
      change timeRevFieldInv (fun z ↦ wpMag γ AvT (rashbaAlpha β) (-1) (timeRevField ψ) z) y = _
      ext a; fin_cases a <;> simp [timeRevFieldInv, hy, timeRevField]
    have h2 : DifferentiableAt ℝ
        (fun y ↦ -timeRevField (wpMag γ AvT (rashbaAlpha β) (-1) (timeRevField ψ)) y) x :=
      (differentiableAt_timeRevField hwp_diff).neg
    have heq_inv : (fun y ↦ -timeRevField (wpMag γ AvT (rashbaAlpha β) (-1) (timeRevField ψ)) y) =
        timeRevFieldInv (wpMag γ AvT (rashbaAlpha β) (-1) (timeRevField ψ)) := by
      ext y a; fin_cases a <;> simp [timeRevField, timeRevFieldInv]
    rw [heq_inv] at h2
    exact h1.differentiableAt_iff.mp h2
  have houter : wpMag γ AvT (rashbaAlpha β) 1
      (wpMag γ AvT (rashbaAlpha β) (-1) (timeRevField ψ)) x =
      wpMag γ AvT (rashbaAlpha β) 1
        (timeRevField (wpMag (-γ) Av (rashbaAlpha β) (-1) ψ)) x := by
    rw [wpMag_def γ AvT (rashbaAlpha β) 1, cliffordMomentum_def,
      wpMag_def γ AvT (rashbaAlpha β) 1, cliffordMomentum_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hloc.self_of_nhds]
    have hmj : momOp j (wpMag γ AvT (rashbaAlpha β) (-1) (timeRevField ψ)) x =
        momOp j (timeRevField (wpMag (-γ) Av (rashbaAlpha β) (-1) ψ)) x := by
      rw [momOp_def, partialDir_def, momOp_def, partialDir_def, hloc.fderiv_eq]
    rw [hmj]
  rw [show rashbaMagPlus γ β AvT (timeRevField ψ) = fun z ↦ (1 / 2 : ℂ) •
      wpMag γ AvT (rashbaAlpha β) 1 (wpMag γ AvT (rashbaAlpha β) (-1) (timeRevField ψ)) z from
    funext (rashbaMagPlus_def γ β AvT (timeRevField ψ))]
  rw [timeRevFieldInv_smul]
  have hstep : timeRevFieldInv (wpMag γ AvT (rashbaAlpha β) 1
      (wpMag γ AvT (rashbaAlpha β) (-1) (timeRevField ψ))) x =
      timeRevFieldInv (wpMag γ AvT (rashbaAlpha β) 1
        (timeRevField (wpMag (-γ) Av (rashbaAlpha β) (-1) ψ))) x := by
    simp only [timeRevFieldInv, houter]
  rw [hstep, hcov 1 _ hinner_diff, rashbaMagPlus_def]
  simp [map_ofNat]

/-- Section 6.2.1 Remark 11 (line 721): under fermionic time reversal, the generalized Clifford
momenta with `A = -i α` and `B = i α` transform as `T⁻¹ ℘_γ^{A,B} T = ℘_{-γ}^{A,B}` (rather than
reflecting with a minus sign like ordinary Cartesian momenta). -/
theorem timeRev_cliffordMomentum_rashbaPot (γ : ℝ) (α : Fin 3 → ℝ)
    {ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ)} {x : Fin 3 → ℝ} (hψ : DifferentiableAt ℝ ψ x) :
    timeRevFieldInv (cliffordMomentum γ (rashbaPotA α) (timeRevField ψ)) x =
      cliffordMomentum (-γ) (rashbaPotA α) ψ x ∧
    timeRevFieldInv (cliffordMomentum γ (rashbaPotB α) (timeRevField ψ)) x =
      cliffordMomentum (-γ) (rashbaPotB α) ψ x := by
  constructor
  · rw [show cliffordMomentum γ (rashbaPotA α) (timeRevField ψ) =
        fun z ↦ ∑ j : Fin 3, (eGamma γ j) *ᵥ
          (momOp j (timeRevField ψ) z + (rashbaPotA α j z) • timeRevField ψ z) from
      funext (cliffordMomentum_def γ (rashbaPotA α) (timeRevField ψ))]
    simp only [Fin.sum_univ_three, timeRevFieldInv_add, timeRevFieldInv_mulVec,
      timeRevOpConj_eGamma, timeRev_momOp _ hψ, timeRevFieldInv_smul,
      timeRevFieldInv_timeRevField, cliffordMomentum_def, rashbaPotA_def, map_mul, map_neg, conj_I,
      Complex.conj_ofReal, neg_neg]
    ext a; simp [Matrix.neg_mulVec, Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_smul]
  · rw [show cliffordMomentum γ (rashbaPotB α) (timeRevField ψ) =
        fun z ↦ ∑ j : Fin 3, (eGamma γ j) *ᵥ
          (momOp j (timeRevField ψ) z + (rashbaPotB α j z) • timeRevField ψ z) from
      funext (cliffordMomentum_def γ (rashbaPotB α) (timeRevField ψ))]
    simp only [Fin.sum_univ_three, timeRevFieldInv_add, timeRevFieldInv_mulVec,
      timeRevOpConj_eGamma, timeRev_momOp _ hψ, timeRevFieldInv_smul,
      timeRevFieldInv_timeRevField, cliffordMomentum_def, rashbaPotB_def, map_mul, conj_I,
      Complex.conj_ofReal]
    ext a; simp [Matrix.neg_mulVec, Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_smul]

/-- Momentum-space `2 × 2` symbol of `℘_γ^A` (`A = -i α`): `∑_j (p_j - i α_j) e_j^γ`. -/
noncomputable def wpSymbolA (γ : ℝ) (α p : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ j : Fin 3, ((p j : ℂ) - I * (α j : ℂ)) • eGamma γ j

/-- Momentum-space `2 × 2` symbol of `℘_γ^B` (`B = +i α`): `∑_j (p_j + i α_j) e_j^γ`. -/
noncomputable def wpSymbolB (γ : ℝ) (α p : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ j : Fin 3, ((p j : ℂ) + I * (α j : ℂ)) • eGamma γ j

/-- Mutual adjointness `(℘_γ^A)† = ℘_{-γ}^B` and `(℘_γ^B)† = ℘_{-γ}^A`. -/
theorem wpSymbol_conjTranspose (γ : ℝ) (α p : Fin 3 → ℝ) :
    (wpSymbolA γ α p)ᴴ = wpSymbolB (-γ) α p ∧
    (wpSymbolB γ α p)ᴴ = wpSymbolA (-γ) α p := by
  constructor
  · simp [wpSymbolA, wpSymbolB, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
      eGamma_conjTranspose, sub_eq_add_neg]
  · simp [wpSymbolA, wpSymbolB, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
      eGamma_conjTranspose, sub_eq_add_neg]

/-- Symbol-level time-reversal action `T⁻¹ ℘_γ^{A,B}(-p) T = ℘_{-γ}^{A,B}(p)`. -/
theorem wpSymbol_timeRev (γ : ℝ) (α p : Fin 3 → ℝ) :
    timeRevOpConj (wpSymbolA γ α (-p)) = wpSymbolA (-γ) α p ∧
    timeRevOpConj (wpSymbolB γ α (-p)) = wpSymbolB (-γ) α p := by
  have hsum : ∀ f : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ,
      timeRevOpConj (∑ j : Fin 3, f j) = ∑ j : Fin 3, timeRevOpConj (f j) := fun f ↦ by
    simp [Fin.sum_univ_three]
  constructor
  · rw [wpSymbolA, hsum, wpSymbolA]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [timeRevOpConj_smul, timeRevOpConj_eGamma]
    ext a b; simp [Pi.neg_apply]; ring
  · rw [wpSymbolB, hsum, wpSymbolB]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [timeRevOpConj_smul, timeRevOpConj_eGamma]
    ext a b; simp [Pi.neg_apply]; ring

/-- Section 6.2.1 Remark 11 (line 722): for any nonzero Rashba vector `α ≠ 0` (`|γ| < 1`),
`℘_γ^A` and `℘_γ^B` are neither Hermitian (even at `γ = 0`) nor `T`-pseudo-Hermitian. -/
theorem wpSymbol_not_hermitian_not_pseudoHermitian {γ : ℝ} (hγ : |γ| < 1) {α : Fin 3 → ℝ}
    (hα : α ≠ 0) (p : Fin 3 → ℝ) :
    (γ = 0 → ¬ (wpSymbolA γ α p).IsHermitian ∧ ¬ (wpSymbolB γ α p).IsHermitian) ∧
    timeRevOpConj (wpSymbolA γ α (-p)) ≠ (wpSymbolA γ α p)ᴴ ∧
    timeRevOpConj (wpSymbolB γ α (-p)) ≠ (wpSymbolB γ α p)ᴴ := by
  have hneAB : ∀ γ' : ℝ, |γ'| < 1 → wpSymbolA γ' α p ≠ wpSymbolB γ' α p := by
    intro γ' hγ' heq
    have hdiff : ∑ j : Fin 3, ((-2 * I * (α j : ℂ)) • eGamma γ' j) = 0 := by
      have hsub : wpSymbolA γ' α p - wpSymbolB γ' α p = 0 := sub_eq_zero.mpr heq
      rw [wpSymbolA, wpSymbolB, ← Finset.sum_sub_distrib] at hsub
      convert hsub using 2 with j _
      rw [← sub_smul]; congr 1; ring
    have hS : IsUnit (gammaSimilarity γ').det := by
      rw [gammaSimilarity_det, isUnit_iff_ne_zero]
      exact Complex.ofReal_ne_zero.mpr (omega_ne_zero hγ')
    have hpauli : ∑ j : Fin 3, ((-2 * I * (α j : ℂ)) • pauliMat j) = 0 := by
      have hconj := congrArg (fun M ↦ (gammaSimilarity γ')⁻¹ * M * gammaSimilarity γ') hdiff
      simp only [Matrix.mul_zero, Matrix.zero_mul, Finset.mul_sum, Finset.sum_mul,
        Matrix.mul_smul, Matrix.smul_mul] at hconj
      convert hconj using 2 with j _
      rw [← gammaSimilarity_conj_pauli hγ' j]
      congr 1
      calc pauliMat j
          = 1 * pauliMat j * 1 := by simp
        _ = ((gammaSimilarity γ')⁻¹ * gammaSimilarity γ') * pauliMat j *
              ((gammaSimilarity γ')⁻¹ * gammaSimilarity γ') := by
              rw [Matrix.nonsing_inv_mul _ hS]
        _ = (gammaSimilarity γ')⁻¹ *
              (gammaSimilarity γ' * pauliMat j * (gammaSimilarity γ')⁻¹) *
              gammaSimilarity γ' := by simp [Matrix.mul_assoc]
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 0).im) hpauli
    have h01r := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 1).im) hpauli
    have h01i := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 1).re) hpauli
    have ha0 : α 0 = 0 := by
      simpa [Fin.sum_univ_three, pauliMat_zero, pauliMat_one, pauliMat_two] using h01r
    have ha1 : α 1 = 0 := by
      simpa [Fin.sum_univ_three, pauliMat_zero, pauliMat_one, pauliMat_two] using h01i
    have ha2 : α 2 = 0 := by
      simpa [Fin.sum_univ_three, pauliMat_zero, pauliMat_one, pauliMat_two] using h00
    exact hα (by
      ext j
      have hj : j = 0 ∨ j = 1 ∨ j = 2 := by decide +revert
      rcases hj with rfl | rfl | rfl <;> [exact ha0; exact ha1; exact ha2])
  have hng : |-γ| < 1 := by simpa using hγ
  refine ⟨fun h0 ↦ ?_, ?_, ?_⟩
  · subst h0
    refine ⟨fun hH ↦ hneAB 0 (by norm_num) ?_, fun hH ↦ hneAB 0 (by norm_num) ?_⟩
    · have := (wpSymbol_conjTranspose 0 α p).1; simp at this; exact (this.symm.trans hH).symm
    · have := (wpSymbol_conjTranspose 0 α p).2; simp at this; exact this.symm.trans hH
  · rw [(wpSymbol_timeRev γ α p).1, (wpSymbol_conjTranspose γ α p).1]
    exact hneAB (-γ) hng
  · rw [(wpSymbol_timeRev γ α p).2, (wpSymbol_conjTranspose γ α p).2]
    exact (hneAB (-γ) hng).symm

/-- Operator-level non-Hermiticity of `℘_γ^A` and `℘_γ^B` for ALL `|γ| < 1` and `α ≠ 0`
(removing the `γ = 0` restriction): at `p = 0`, neither `wpSymbolA γ α 0` nor `wpSymbolB γ α 0`
is Hermitian, hence neither operator is Hermitian as a function of momentum `p`. -/
theorem wpSymbol_op_not_hermitian {γ : ℝ} (hγ : |γ| < 1) {α : Fin 3 → ℝ} (hα : α ≠ 0) :
    ¬ (wpSymbolA γ α 0).IsHermitian ∧ ¬ (wpSymbolB γ α 0).IsHermitian ∧
    (¬ ∀ p : Fin 3 → ℝ, (wpSymbolA γ α p).IsHermitian) ∧
    (¬ ∀ p : Fin 3 → ℝ, (wpSymbolB γ α p).IsHermitian) := by
  have hω : omega γ ≠ 0 := omega_ne_zero hγ
  have haux : ∀ (s : ℝ) (hs : s ^ 2 = 1),
      ¬ (∑ j : Fin 3, ((s : ℂ) * I * (α j : ℂ)) • eGamma γ j).IsHermitian := by
    intro s hs hH
    let M : Matrix (Fin 2) (Fin 2) ℂ := ∑ j : Fin 3, ((s : ℂ) * I * (α j : ℂ)) • eGamma γ j
    have hs_ne : s ≠ 0 := fun h ↦ by simp [h] at hs
    have h00_im := congrArg Complex.im (congrFun₂ hH.eq 0 0)
    have h01_re := congrArg Complex.re (congrFun₂ hH.eq 0 1)
    have h01_im := congrArg Complex.im (congrFun₂ hH.eq 0 1)
    have ha2 : α 2 = 0 := by
      have hm00 : (M 0 0).im = s * (α 2) * (omega γ)⁻¹ := by
        simp [M, Fin.sum_univ_three, eGamma_zero_eq, eGamma_one_eq, eGamma_two_eq,
          ← Complex.ofReal_inv]
      have hc00 : ((Mᴴ) 0 0).im = -((M 0 0).im) := by simp
      rw [hm00] at h00_im hc00
      have hzero : s * (α 2) * (omega γ)⁻¹ = 0 := by linarith
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right (inv_ne_zero hω))).resolve_left
        hs_ne
    have ha1 : α 1 = 0 := by
      have hm01 : (M 0 1).re = s * (α 1) := by
        simp [M, Fin.sum_univ_three, eGamma_zero_eq, eGamma_one_eq, eGamma_two_eq,
          ← Complex.ofReal_inv, ha2]
      have hm10 : (M 1 0).re = -(s * (α 1)) := by
        simp [M, Fin.sum_univ_three, eGamma_zero_eq, eGamma_one_eq, eGamma_two_eq,
          ← Complex.ofReal_inv, ha2]
      have hc01 : ((Mᴴ) 0 1).re = (M 1 0).re := by simp
      rw [hm10] at hc01
      rw [hm01, hc01] at h01_re
      have hzero : s * (α 1) = 0 := by linarith
      exact (mul_eq_zero.mp hzero).resolve_left hs_ne
    have ha0 : α 0 = 0 := by
      have hm01 : (M 0 1).im = s * (α 0) * (omega γ)⁻¹ := by
        simp [M, Fin.sum_univ_three, eGamma_zero_eq, eGamma_one_eq, eGamma_two_eq,
          ← Complex.ofReal_inv]
      have hm10 : (M 1 0).im = s * (α 0) * (omega γ)⁻¹ := by
        simp [M, Fin.sum_univ_three, eGamma_zero_eq, eGamma_one_eq, eGamma_two_eq,
          ← Complex.ofReal_inv]
      have hc01 : ((Mᴴ) 0 1).im = -(M 1 0).im := by simp
      rw [hm10] at hc01
      rw [hm01, hc01] at h01_im
      have hzero : s * (α 0) * (omega γ)⁻¹ = 0 := by linarith
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right (inv_ne_zero hω))).resolve_left
        hs_ne
    exact hα (by
      ext j
      have hj : j = 0 ∨ j = 1 ∨ j = 2 := by decide +revert
      rcases hj with rfl | rfl | rfl <;> [exact ha0; exact ha1; exact ha2])
  have hA0 : ¬ (wpSymbolA γ α 0).IsHermitian := by
    have heq : wpSymbolA γ α 0 = ∑ j : Fin 3, (((-1 : ℝ) : ℂ) * I * (α j : ℂ)) • eGamma γ j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Complex.ofReal_zero]
    rw [heq]; exact haux (-1) (by norm_num)
  have hB0 : ¬ (wpSymbolB γ α 0).IsHermitian := by
    have heq : wpSymbolB γ α 0 = ∑ j : Fin 3, (((1 : ℝ) : ℂ) * I * (α j : ℂ)) • eGamma γ j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Complex.ofReal_zero]
    rw [heq]; exact haux 1 (by norm_num)
  exact ⟨hA0, hB0, fun h ↦ hA0 (h 0), fun h ↦ hB0 (h 0)⟩

/-! ### Section 7: SUSY supercharges, Witten parity, and pseudo-SUSY -/

/-- Symbol-level upper supercharge `Θ^+_γ = (1/√2) [[0, ℘_γ^B], [0, 0]]` (`main.tex`, line 781). -/
noncomputable def susyThetaPlusSym (γ : ℝ) (α p : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • blockMat4 0 (wpSymbolB γ α p) 0 0

/-- Symbol-level lower supercharge `Θ^-_γ = (1/√2) [[0, 0], [℘_γ^A, 0]]` (`main.tex`, line 784). -/
noncomputable def susyThetaMinusSym (γ : ℝ) (α p : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • blockMat4 0 0 (wpSymbolA γ α p) 0

/-- Symbol-level SUSY Hamiltonian `H^SUSY_γ = {Θ^+_γ, Θ^-_γ}` (`main.tex`, line 792). -/
noncomputable def susyHamSym (γ : ℝ) (α p : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  susyThetaPlusSym γ α p * susyThetaMinusSym γ α p +
    susyThetaMinusSym γ α p * susyThetaPlusSym γ α p

/-- Differential-operator upper supercharge `Θ^+_γ` acting on 4-component spinors (line 781). -/
noncomputable def susyThetaPlusOp (γ : ℝ) (B : Fin 3 → (Fin 3 → ℝ) → ℂ)
    (Ψ : (Fin 3 → ℝ) → (Fin 4 → ℂ)) (x : Fin 3 → ℝ) : Fin 4 → ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) •
    joinSpinor (cliffordMomentum γ B (fun y ↦ lowerSpinor (Ψ y)) x) 0

/-- Differential-operator lower supercharge `Θ^-_γ` acting on 4-component spinors (line 784). -/
noncomputable def susyThetaMinusOp (γ : ℝ) (A : Fin 3 → (Fin 3 → ℝ) → ℂ)
    (Ψ : (Fin 3 → ℝ) → (Fin 4 → ℂ)) (x : Fin 3 → ℝ) : Fin 4 → ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) •
    joinSpinor 0 (cliffordMomentum γ A (fun y ↦ upperSpinor (Ψ y)) x)

/-- Differential-operator SUSY Hamiltonian `H^SUSY_γ = {Θ^+_γ, Θ^-_γ}` (line 792). -/
noncomputable def susyHamOp (γ : ℝ) (A B : Fin 3 → (Fin 3 → ℝ) → ℂ)
    (Ψ : (Fin 3 → ℝ) → (Fin 4 → ℂ)) (x : Fin 3 → ℝ) : Fin 4 → ℂ :=
  susyThetaPlusOp γ B (susyThetaMinusOp γ A Ψ) x +
    susyThetaMinusOp γ A (susyThetaPlusOp γ B Ψ) x

/-- Nilpotency `(Θ^±_γ)² = 0` at both symbol and differential-operator levels (line 789). -/
theorem susyTheta_sq_zero (γ : ℝ) (α p : Fin 3 → ℝ)
    (A B : Fin 3 → (Fin 3 → ℝ) → ℂ) (Ψ : (Fin 3 → ℝ) → (Fin 4 → ℂ)) (x : Fin 3 → ℝ) :
    susyThetaPlusSym γ α p * susyThetaPlusSym γ α p = 0 ∧
    susyThetaMinusSym γ α p * susyThetaMinusSym γ α p = 0 ∧
    susyThetaPlusOp γ B (susyThetaPlusOp γ B Ψ) x = 0 ∧
    susyThetaMinusOp γ A (susyThetaMinusOp γ A Ψ) x = 0 := by
  have hc0 : ∀ Q : Fin 3 → (Fin 3 → ℝ) → ℂ, cliffordMomentum γ Q (fun _ ↦ 0) x = 0 :=
    fun Q ↦ by simp [cliffordMomentum_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [susyThetaPlusSym, blockMat4_mul, blockMat4_zero]
  · simp [susyThetaMinusSym, blockMat4_mul, blockMat4_zero]
  · have hlow : (fun y ↦ lowerSpinor (susyThetaPlusOp γ B Ψ y)) = fun _ ↦ 0 :=
      funext fun y ↦ by simp [susyThetaPlusOp, joinSpinor_smul]
    rw [susyThetaPlusOp, hlow, hc0, (joinSpinor_eq_zero_iff 0 0).mpr ⟨rfl, rfl⟩, smul_zero]
  · have hup : (fun y ↦ upperSpinor (susyThetaMinusOp γ A Ψ y)) = fun _ ↦ 0 :=
      funext fun y ↦ by simp [susyThetaMinusOp, joinSpinor_smul]
    rw [susyThetaMinusOp, hup, hc0, (joinSpinor_eq_zero_iff 0 0).mpr ⟨rfl, rfl⟩, smul_zero]

private lemma inv_sqrt2_sq : (((1 / Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = (1 / 2 : ℂ) := by
  have h : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  calc (((1 / Real.sqrt 2 : ℝ) : ℂ)) ^ 2
      = (((1 / Real.sqrt 2 : ℝ) ^ 2 : ℝ) : ℂ) := (Complex.ofReal_pow _ 2).symm
    _ = ((1 / 2 : ℝ) : ℂ) := by rw [h]
    _ = (1 / 2 : ℂ) := by norm_num

private lemma wpSymbol_mul_rashba {γ : ℝ} (hγ : |γ| < 1) (β : ℝ) (p : Fin 2 → ℝ) :
    let p3 : Fin 3 → ℝ := ![p 0, p 1, 0]
    (1 / 2 : ℂ) • (wpSymbolB γ (rashbaAlpha β) p3 * wpSymbolA γ (rashbaAlpha β) p3) =
      rashbaSymbolPlus γ β p ∧
    (1 / 2 : ℂ) • (wpSymbolA γ (rashbaAlpha β) p3 * wpSymbolB γ (rashbaAlpha β) p3) =
      rashbaSymbolMinus γ β p := by
  intro p3
  have hsq := eGamma_mul_self hγ
  have ha01 : eGamma γ 0 * eGamma γ 1 + eGamma γ 1 * eGamma γ 0 = 0 := by
    rw [eGamma_anticomm γ (by decide)]; abel
  have hm12 : eGamma γ 1 * eGamma γ 2 = e23Gamma γ := (e23Gamma_def γ).symm
  have hm21 : eGamma γ 2 * eGamma γ 1 = -e23Gamma γ := by
    rw [eGamma_anticomm γ (by decide : (2 : Fin 3) ≠ 1), ← e23Gamma_def]
  have hm20 : eGamma γ 2 * eGamma γ 0 = e31Gamma γ := (e31Gamma_def γ).symm
  have hm02 : eGamma γ 0 * eGamma γ 2 = -e31Gamma γ := by
    rw [eGamma_anticomm γ (by decide : (0 : Fin 3) ≠ 2), ← e31Gamma_def]
  have ha0 : rashbaAlpha β 0 = 0 := rashbaAlpha_zero β
  have ha1 : rashbaAlpha β 1 = 0 := rashbaAlpha_one β
  have ha2 : rashbaAlpha β 2 = β := rashbaAlpha_two β
  have hp0 : p3 0 = p 0 := rfl
  have hp1 : p3 1 = p 1 := rfl
  have hp2 : p3 2 = 0 := rfl
  constructor
  · simp only [wpSymbolA, wpSymbolB, Fin.sum_univ_three, ha0, ha1, ha2, hp0, hp1, hp2,
      Complex.ofReal_zero, mul_zero, sub_zero, add_zero, zero_sub, zero_add]
    rw [rashbaSymbolPlus_def]
    ext a b
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, hsq,
      hm12, hm21, hm20, hm02, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.neg_apply]
    have hanti : (eGamma γ 0 * eGamma γ 1) a b + (eGamma γ 1 * eGamma γ 0) a b = 0 :=
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M a b) ha01
    simp only [smul_eq_mul]
    linear_combination
      (1 / 2 : ℂ) * (p 0 : ℂ) * (p 1 : ℂ) * hanti -
      (1 / 2 : ℂ) * (β : ℂ) ^ 2 * ((1 : Matrix (Fin 2) (Fin 2) ℂ) a b) * I_sq
  · simp only [wpSymbolA, wpSymbolB, Fin.sum_univ_three, ha0, ha1, ha2, hp0, hp1, hp2,
      Complex.ofReal_zero, mul_zero, sub_zero, add_zero, zero_sub, zero_add]
    rw [rashbaSymbolMinus_eq]
    ext a b
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, hsq,
      hm12, hm21, hm20, hm02, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.neg_apply]
    have hanti : (eGamma γ 0 * eGamma γ 1) a b + (eGamma γ 1 * eGamma γ 0) a b = 0 :=
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M a b) ha01
    simp only [smul_eq_mul]
    linear_combination
      (1 / 2 : ℂ) * (p 0 : ℂ) * (p 1 : ℂ) * hanti -
      (1 / 2 : ℂ) * (β : ℂ) ^ 2 * ((1 : Matrix (Fin 2) (Fin 2) ℂ) a b) * I_sq

/-- Explicit block-diagonal form `H^SUSY_γ = diag((1/2) ℘_γ^B ℘_γ^A, (1/2) ℘_γ^A ℘_γ^B)`,
specializing to `diag(R^+_γ, R^-_γ)` for the 2D Rashba choice `α = (0, 0, β)`, `p₃ = 0`
(`main.tex`, lines 791–796). -/
theorem susyHamSym_eq_block {γ : ℝ} (hγ : |γ| < 1) (β : ℝ) (p : Fin 2 → ℝ) :
    let p3 : Fin 3 → ℝ := ![p 0, p 1, 0]
    susyHamSym γ (rashbaAlpha β) p3 =
      blockMat4 (rashbaSymbolPlus γ β p) 0 0 (rashbaSymbolMinus γ β p) := by
  intro p3
  obtain ⟨h1, h2⟩ := wpSymbol_mul_rashba hγ β p
  rw [susyHamSym, susyThetaPlusSym, susyThetaMinusSym, smul_mul_assoc, mul_smul_comm, smul_smul,
    smul_mul_assoc, mul_smul_comm, smul_smul, ← sq, inv_sqrt2_sq, blockMat4_mul, blockMat4_mul,
    blockMat4_smul, blockMat4_smul, blockMat4_add]
  simp only [p3, mul_zero, zero_mul, add_zero, zero_add, smul_zero, h1, h2]

/-- Differential-operator block-diagonal factorization `H^SUSY_γ = diag(H_γ^{AB}, H_γ^{BA})`
(lines 791–796). -/
theorem susyHamOp_eq_block (γ : ℝ) (A B : Fin 3 → (Fin 3 → ℝ) → ℂ)
    {Ψ : (Fin 3 → ℝ) → (Fin 4 → ℂ)} {x : Fin 3 → ℝ}
    (hup : DifferentiableAt ℝ (fun z ↦ cliffordMomentum γ A (fun y ↦ upperSpinor (Ψ y)) z) x)
    (hlo : DifferentiableAt ℝ (fun z ↦ cliffordMomentum γ B (fun y ↦ lowerSpinor (Ψ y)) z) x) :
    susyHamOp γ A B Ψ x =
      joinSpinor (hamiltonianAB γ A B (fun y ↦ upperSpinor (Ψ y)) x)
        (hamiltonianBA γ A B (fun y ↦ lowerSpinor (Ψ y)) x) := by
  have h1 : (fun y ↦ lowerSpinor (susyThetaMinusOp γ A Ψ y)) =
      fun y ↦ ((1 / Real.sqrt 2 : ℝ) : ℂ) •
        cliffordMomentum γ A (fun z ↦ upperSpinor (Ψ z)) y :=
    funext fun y ↦ by simp [susyThetaMinusOp, joinSpinor_smul]
  have h2 : (fun y ↦ upperSpinor (susyThetaPlusOp γ B Ψ y)) =
      fun y ↦ ((1 / Real.sqrt 2 : ℝ) : ℂ) •
        cliffordMomentum γ B (fun z ↦ lowerSpinor (Ψ z)) y :=
    funext fun y ↦ by simp [susyThetaPlusOp, joinSpinor_smul]
  rw [susyHamOp, susyThetaPlusOp, h1, cliffordMomentum_const_smul γ B _ hup,
    susyThetaMinusOp, h2, cliffordMomentum_const_smul γ A _ hlo,
    joinSpinor_smul, joinSpinor_smul, joinSpinor_add]
  simp only [smul_zero, add_zero, zero_add, smul_smul, ← sq, inv_sqrt2_sq,
    hamiltonianAB_def, hamiltonianBA_def]

/-- Conservation of supercharges `[H^SUSY_γ, Θ^+_γ] = 0 = [H^SUSY_γ, Θ^-_γ]` (line 797). -/
theorem susyHamSym_comm_theta (γ : ℝ) (α p : Fin 3 → ℝ) :
    susyHamSym γ α p * susyThetaPlusSym γ α p -
      susyThetaPlusSym γ α p * susyHamSym γ α p = 0 ∧
    susyHamSym γ α p * susyThetaMinusSym γ α p -
      susyThetaMinusSym γ α p * susyHamSym γ α p = 0 := by
  obtain ⟨hp2, hm2, _, _⟩ := susyTheta_sq_zero γ α p 0 0 (fun _ ↦ 0) 0
  have hpR : susyThetaMinusSym γ α p * susyThetaPlusSym γ α p * susyThetaPlusSym γ α p = 0 := by
    rw [Matrix.mul_assoc, hp2, Matrix.mul_zero]
  have hpL : susyThetaPlusSym γ α p * (susyThetaPlusSym γ α p * susyThetaMinusSym γ α p) = 0 := by
    rw [← Matrix.mul_assoc, hp2, Matrix.zero_mul]
  have hmR : susyThetaPlusSym γ α p * susyThetaMinusSym γ α p * susyThetaMinusSym γ α p = 0 := by
    rw [Matrix.mul_assoc, hm2, Matrix.mul_zero]
  have hmL : susyThetaMinusSym γ α p * (susyThetaMinusSym γ α p * susyThetaPlusSym γ α p) = 0 := by
    rw [← Matrix.mul_assoc, hm2, Matrix.zero_mul]
  constructor
  · rw [susyHamSym, Matrix.add_mul, Matrix.mul_add, hpR, hpL, add_zero, zero_add,
      Matrix.mul_assoc, sub_self]
  · rw [susyHamSym, Matrix.add_mul, Matrix.mul_add, hmR, hmL, zero_add, add_zero,
      Matrix.mul_assoc, sub_self]

/-- Witten parity operator `W = diag(I₂, -I₂)` on `ℂ⁴` (Section 7, lines 797–800). -/
def wittenParity : Matrix (Fin 4) (Fin 4) ℂ := blockMat4 1 0 0 (-1)

/-- Positive-chirality (`W = +1`) subspace `H_+^SUSY` of `ℂ⁴`. -/
def susyEvenSubspace : Submodule ℂ (Fin 4 → ℂ) where
  carrier := {Ψ | lowerSpinor Ψ = 0}
  add_mem' := fun {u v} hu hv ↦ by
    change lowerSpinor (u + v) = 0
    have hu' : lowerSpinor u = 0 := hu
    have hv' : lowerSpinor v = 0 := hv
    simp [hu', hv']
  zero_mem' := lowerSpinor_zero
  smul_mem' := fun c {u} hu ↦ by
    change lowerSpinor (c • u) = 0
    have hu' : lowerSpinor u = 0 := hu
    simp [hu']

/-- Negative-chirality (`W = -1`) subspace `H_-^SUSY` of `ℂ⁴`. -/
def susyOddSubspace : Submodule ℂ (Fin 4 → ℂ) where
  carrier := {Ψ | upperSpinor Ψ = 0}
  add_mem' := fun {u v} hu hv ↦ by
    change upperSpinor (u + v) = 0
    have hu' : upperSpinor u = 0 := hu
    have hv' : upperSpinor v = 0 := hv
    simp [hu', hv']
  zero_mem' := upperSpinor_zero
  smul_mem' := fun c {u} hu ↦ by
    change upperSpinor (c • u) = 0
    have hu' : upperSpinor u = 0 := hu
    simp [hu']

/-- `ℤ₂`-grading decomposition `H^SUSY = H_+^SUSY ⊕ H_-^SUSY` (line 798). -/
theorem susyGrading_isCompl : IsCompl susyEvenSubspace susyOddSubspace := by
  refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
  · ext Ψ; simp only [Submodule.mem_inf, Submodule.mem_bot]
    refine ⟨fun ⟨hlo, hup⟩ ↦ ?_, fun h0 ↦ by subst h0; exact ⟨lowerSpinor_zero, upperSpinor_zero⟩⟩
    rw [← joinSpinor_upper_lower Ψ, hup, hlo]
    exact (joinSpinor_eq_zero_iff 0 0).mpr ⟨rfl, rfl⟩
  · ext Ψ; simp only [Submodule.mem_sup, Submodule.mem_top, iff_true]
    refine ⟨joinSpinor (upperSpinor Ψ) 0, ?_, joinSpinor 0 (lowerSpinor Ψ), ?_, ?_⟩
    · change lowerSpinor (joinSpinor (upperSpinor Ψ) 0) = 0; simp
    · change upperSpinor (joinSpinor 0 (lowerSpinor Ψ)) = 0; simp
    · rw [joinSpinor_add, add_zero, zero_add, joinSpinor_upper_lower]

/-- Complete Witten parity algebra (Section 7, line 800):
`[W, H^SUSY] = 0`, `{W, Θ^±} = 0`, `{W, (Θ^±)†} = 0`, and `W² = I₄`. -/
theorem wittenParity_relations (γ : ℝ) (α p : Fin 3 → ℝ) :
    wittenParity * susyHamSym γ α p - susyHamSym γ α p * wittenParity = 0 ∧
    wittenParity * susyThetaPlusSym γ α p + susyThetaPlusSym γ α p * wittenParity = 0 ∧
    wittenParity * susyThetaMinusSym γ α p + susyThetaMinusSym γ α p * wittenParity = 0 ∧
    wittenParity * (susyThetaPlusSym γ α p)ᴴ + (susyThetaPlusSym γ α p)ᴴ * wittenParity = 0 ∧
    wittenParity * (susyThetaMinusSym γ α p)ᴴ + (susyThetaMinusSym γ α p)ᴴ * wittenParity = 0 ∧
    wittenParity * wittenParity = 1 := by
  have htp : wittenParity * susyThetaPlusSym γ α p + susyThetaPlusSym γ α p * wittenParity = 0 := by
    simp [wittenParity, susyThetaPlusSym, blockMat4_mul, ← smul_add, blockMat4_add, blockMat4_zero]
  have htm :
      wittenParity * susyThetaMinusSym γ α p + susyThetaMinusSym γ α p * wittenParity = 0 := by
    simp [wittenParity, susyThetaMinusSym, blockMat4_mul, ← smul_add, blockMat4_add, blockMat4_zero]
  have hW_herm : wittenParityᴴ = wittenParity := by
    simp [wittenParity, blockMat4_conjTranspose]
  refine ⟨?_, htp, htm, ?_, ?_, ?_⟩
  · have hH : susyHamSym γ α p =
        blockMat4 (((1 / 2 : ℂ)) • (wpSymbolB γ α p * wpSymbolA γ α p)) 0 0
          (((1 / 2 : ℂ)) • (wpSymbolA γ α p * wpSymbolB γ α p)) := by
      rw [susyHamSym, susyThetaPlusSym, susyThetaMinusSym, smul_mul_assoc, mul_smul_comm,
        smul_smul, smul_mul_assoc, mul_smul_comm, smul_smul, ← sq, inv_sqrt2_sq,
        blockMat4_mul, blockMat4_mul, blockMat4_smul, blockMat4_smul, blockMat4_add]
      simp
    rw [hH, wittenParity, blockMat4_mul, blockMat4_mul, blockMat4_sub]
    simp [blockMat4_zero]
  · have h := congrArg Matrix.conjTranspose htp
    rwa [conjTranspose_add, conjTranspose_mul, conjTranspose_mul, hW_herm, conjTranspose_zero,
      add_comm] at h
  · have h := congrArg Matrix.conjTranspose htm
    rwa [conjTranspose_add, conjTranspose_mul, conjTranspose_mul, hW_herm, conjTranspose_zero,
      add_comm] at h
  · simp [wittenParity, blockMat4_mul, blockMat4_one]

/-- Mostafazadeh `T`-pseudo-adjoint `(Δ^B_γ)^# = T⁻¹ (℘^B_γ)† T` in momentum space (remembering
`T` flips momentum `p ↦ -p`): equals `℘^A_γ` identically (Section 7, line 803). -/
noncomputable def deltaPseudoAdjSym (γ : ℝ) (α p : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  timeRevOpConj ((wpSymbolB γ α (-p))ᴴ)

theorem deltaPseudoAdjSym_eq_wpSymbolA (γ : ℝ) (α p : Fin 3 → ℝ) :
    deltaPseudoAdjSym γ α p = wpSymbolA γ α p := by
  rw [deltaPseudoAdjSym, (wpSymbol_conjTranspose γ α (-p)).2, (wpSymbol_timeRev (-γ) α p).1,
    neg_neg]

/-- Coordinate-space `T`-pseudo-adjoint `(Δ^B_γ)^# = T⁻¹ ℘^A_{-γ} T = ℘^A_γ` (using formal
`L²`-adjoint `(℘^B_γ)† = ℘^A_{-γ}`). -/
noncomputable def deltaPseudoAdjOp (γ : ℝ) (α : Fin 3 → ℝ)
    (ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ)) (x : Fin 3 → ℝ) : Fin 2 → ℂ :=
  timeRevFieldInv (cliffordMomentum (-γ) (rashbaPotA α) (timeRevField ψ)) x

theorem deltaPseudoAdjOp_eq_cliffordMomentumA (γ : ℝ) (α : Fin 3 → ℝ)
    {ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ)} {x : Fin 3 → ℝ} (hψ : DifferentiableAt ℝ ψ x) :
    deltaPseudoAdjOp γ α ψ x = cliffordMomentum γ (rashbaPotA α) ψ x := by
  simpa [deltaPseudoAdjOp] using (timeRev_cliffordMomentum_rashbaPot (-γ) α hψ).1

/-- Pseudo-SUSY supercharge `Λ^+_γ = (1/√2) [[0, Δ^B_γ], [0, 0]]` (`main.tex`, line 806). -/
noncomputable def psusyLambdaPlusSym (γ : ℝ) (α p : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • blockMat4 0 (wpSymbolB γ α p) 0 0

/-- Pseudo-SUSY supercharge `Λ^-_γ = (1/√2) [[0, 0], [(Δ^B_γ)^#, 0]]` (`main.tex`, line 809). -/
noncomputable def psusyLambdaMinusSym (γ : ℝ) (α p : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • blockMat4 0 0 (deltaPseudoAdjSym γ α p) 0

/-- Pseudo-SUSY Hamiltonian `H^pSUSY_γ = {Λ^+_γ, Λ^-_γ}` (Section 7, line 803). -/
noncomputable def psusyHamSym (γ : ℝ) (α p : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  psusyLambdaPlusSym γ α p * psusyLambdaMinusSym γ α p +
    psusyLambdaMinusSym γ α p * psusyLambdaPlusSym γ α p

/-- Exact coincidence `Λ^±_γ = Θ^±_γ` and `H^pSUSY_γ = H^SUSY_γ` (Section 7, line 814). -/
theorem psusyHamSym_eq_susyHamSym (γ : ℝ) (α p : Fin 3 → ℝ) :
    psusyLambdaPlusSym γ α p = susyThetaPlusSym γ α p ∧
    psusyLambdaMinusSym γ α p = susyThetaMinusSym γ α p ∧
    psusyHamSym γ α p = susyHamSym γ α p := by
  have hp : psusyLambdaPlusSym γ α p = susyThetaPlusSym γ α p := by
    rw [psusyLambdaPlusSym, susyThetaPlusSym]
  have hm : psusyLambdaMinusSym γ α p = susyThetaMinusSym γ α p := by
    rw [psusyLambdaMinusSym, susyThetaMinusSym, deltaPseudoAdjSym_eq_wpSymbolA]
  exact ⟨hp, hm, by rw [psusyHamSym, susyHamSym, hp, hm]⟩

/-- Intertwining relations `R^+_γ Δ^B_γ = Δ^B_γ R^-_γ` and `R^-_γ (Δ^B_γ)^# = (Δ^B_γ)^# R^+_γ`
(Section 7, line 814). -/
theorem rashba_psusy_intertwining {γ : ℝ} (hγ : |γ| < 1) (β : ℝ) (p : Fin 2 → ℝ) :
    let p3 : Fin 3 → ℝ := ![p 0, p 1, 0]
    let ΔB := wpSymbolB γ (rashbaAlpha β) p3
    let ΔBsharp := deltaPseudoAdjSym γ (rashbaAlpha β) p3
    rashbaSymbolPlus γ β p * ΔB = ΔB * rashbaSymbolMinus γ β p ∧
    rashbaSymbolMinus γ β p * ΔBsharp = ΔBsharp * rashbaSymbolPlus γ β p := by
  intro p3 ΔB ΔBsharp
  obtain ⟨h1, h2⟩ := wpSymbol_mul_rashba hγ β p
  have hs : ΔBsharp = wpSymbolA γ (rashbaAlpha β) p3 :=
    deltaPseudoAdjSym_eq_wpSymbolA γ (rashbaAlpha β) p3
  dsimp only [ΔB, p3]
  rw [← h1, ← h2, hs]
  dsimp only [p3]
  exact ⟨by rw [smul_mul_assoc, mul_smul_comm, Matrix.mul_assoc],
    by rw [smul_mul_assoc, mul_smul_comm, Matrix.mul_assoc]⟩

/-- Super-time-reversal `4 × 4` spin matrix `𝔗_mat = diag(e₁₃, e₁₃)` (lines 815–817). -/
noncomputable def superTimeRevMat : Matrix (Fin 4) (Fin 4) ℂ :=
  blockMat4 timeRevMat 0 0 timeRevMat

@[simp]
theorem superTimeRevMat_mul_self : superTimeRevMat * superTimeRevMat = -1 := by
  simp only [superTimeRevMat, blockMat4_mul, timeRevMat_mul_self, mul_zero, zero_mul,
    add_zero, zero_add, ← blockMat4_one, blockMat4_neg, neg_zero]

/-- Super-time-reversal operator conjugation `𝔗⁻¹ M 𝔗` on `4 × 4` matrices (`M_ij ↦ T⁻¹ M_ij T`
blockwise). -/
noncomputable def superTimeRevOpConj (M : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (-superTimeRevMat) * M.map conj * superTimeRevMat

private lemma superTimeRevOpConj_block (A B C D : Matrix (Fin 2) (Fin 2) ℂ) :
    superTimeRevOpConj (blockMat4 A B C D) =
      blockMat4 (timeRevOpConj A) (timeRevOpConj B) (timeRevOpConj C) (timeRevOpConj D) := by
  rw [superTimeRevOpConj, blockMat4_map, superTimeRevMat, blockMat4_neg, blockMat4_mul,
    blockMat4_mul]
  simp [timeRevOpConj_def]

/-- Super-time-reversal action on `4 × 4` momentum-dependent superoperators (lines 814–817):
`(Λ^+_γ)^# := 𝔗⁻¹ (Λ^+_γ(-p))† 𝔗 = Λ^-_γ(p)`, `(Λ^-_γ)^# = Λ^+_γ(p)`, so the combined Hermitian-form
supercharge `Q_γ = Λ^+_γ + Λ^-_γ` is `𝔗`-pseudo-self-adjoint (`Q_γ^# = Q_γ`, `Q_γ² = H^pSUSY_γ`),
and `H^SUSY_γ` is `𝔗`-pseudo-Hermitian (`𝔗⁻¹ H^SUSY_γ(-p) 𝔗 = (H^SUSY_γ(p))†`). -/
theorem superTimeRev_psusy_relations (γ : ℝ) (α p : Fin 3 → ℝ) :
    superTimeRevOpConj ((psusyLambdaPlusSym γ α (-p))ᴴ) = psusyLambdaMinusSym γ α p ∧
    superTimeRevOpConj ((psusyLambdaMinusSym γ α (-p))ᴴ) = psusyLambdaPlusSym γ α p ∧
    (let Q := fun q ↦ psusyLambdaPlusSym γ α q + psusyLambdaMinusSym γ α q
     superTimeRevOpConj ((Q (-p))ᴴ) = Q p ∧ Q p * Q p = psusyHamSym γ α p) ∧
    superTimeRevOpConj (susyHamSym γ α (-p)) = (susyHamSym γ α p)ᴴ := by
  have hcs : conj ((1 / Real.sqrt 2 : ℝ) : ℂ) = ((1 / Real.sqrt 2 : ℝ) : ℂ) :=
    Complex.conj_ofReal _
  have hsmul_conj : ∀ (c : ℂ) (M : Matrix (Fin 4) (Fin 4) ℂ),
      superTimeRevOpConj (c • M) = conj c • superTimeRevOpConj M := fun c M ↦ by
    have hmap : (c • M).map conj = conj c • M.map conj := by ext i j; simp
    rw [superTimeRevOpConj, hmap, Matrix.mul_smul, Matrix.smul_mul]; rfl
  have hadd_conj : ∀ A B : Matrix (Fin 4) (Fin 4) ℂ,
      superTimeRevOpConj (A + B) = superTimeRevOpConj A + superTimeRevOpConj B := fun A B ↦ by
    have hmap : (A + B).map conj = A.map conj + B.map conj := by ext i j; simp
    rw [superTimeRevOpConj, superTimeRevOpConj, superTimeRevOpConj, hmap,
      Matrix.mul_add, Matrix.add_mul]
  have h0_conj : timeRevOpConj 0 = 0 := by simp [timeRevOpConj_def]
  have h1 : superTimeRevOpConj ((psusyLambdaPlusSym γ α (-p))ᴴ) = psusyLambdaMinusSym γ α p := by
    rw [psusyLambdaPlusSym, psusyLambdaMinusSym, deltaPseudoAdjSym, conjTranspose_smul, star_def,
      hcs, blockMat4_conjTranspose, hsmul_conj, hcs, superTimeRevOpConj_block, conjTranspose_zero,
      h0_conj]
  have h2 : superTimeRevOpConj ((psusyLambdaMinusSym γ α (-p))ᴴ) = psusyLambdaPlusSym γ α p := by
    rw [psusyLambdaMinusSym, psusyLambdaPlusSym, deltaPseudoAdjSym_eq_wpSymbolA,
      conjTranspose_smul, star_def, hcs, blockMat4_conjTranspose, hsmul_conj, hcs,
      superTimeRevOpConj_block, (wpSymbol_conjTranspose γ α (-p)).1,
      (wpSymbol_timeRev (-γ) α p).2, neg_neg, conjTranspose_zero, h0_conj]
  refine ⟨h1, h2, ⟨?_, ?_⟩, ?_⟩
  · dsimp only
    rw [conjTranspose_add, hadd_conj, h1, h2, add_comm]
  · dsimp only
    obtain ⟨hp, hm, hH⟩ := psusyHamSym_eq_susyHamSym γ α p
    obtain ⟨hp2, hm2, _, _⟩ := susyTheta_sq_zero γ α p 0 0 (fun _ ↦ 0) 0
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hp, hm, hp2, hm2, zero_add, add_zero,
      hH, susyHamSym]
  · have hmul_conj : ∀ A B : Matrix (Fin 4) (Fin 4) ℂ,
        superTimeRevOpConj (A * B) = superTimeRevOpConj A * superTimeRevOpConj B := fun A B ↦ by
      have hmap : (A * B).map conj = A.map conj * B.map conj := by
        ext i j; simp [Matrix.mul_apply]
      have hmid : superTimeRevMat * (-superTimeRevMat) = 1 := by
        rw [Matrix.mul_neg, superTimeRevMat_mul_self, neg_neg]
      calc (-superTimeRevMat) * (A * B).map conj * superTimeRevMat
          = (-superTimeRevMat) * A.map conj * 1 * B.map conj * superTimeRevMat := by
              rw [hmap]; simp [Matrix.mul_assoc]
        _ = (-superTimeRevMat) * A.map conj * (superTimeRevMat * (-superTimeRevMat)) *
              B.map conj * superTimeRevMat := by rw [hmid]
        _ = superTimeRevOpConj A * superTimeRevOpConj B := by
              simp only [superTimeRevOpConj, Matrix.mul_assoc]
    have htp : superTimeRevOpConj (susyThetaPlusSym γ α (-p)) =
        (susyThetaMinusSym γ α p)ᴴ := by
      rw [susyThetaPlusSym, susyThetaMinusSym, hsmul_conj, hcs, superTimeRevOpConj_block,
        h0_conj, (wpSymbol_timeRev γ α p).2, conjTranspose_smul, star_def, hcs,
        blockMat4_conjTranspose, conjTranspose_zero, (wpSymbol_conjTranspose γ α p).1]
    have htm : superTimeRevOpConj (susyThetaMinusSym γ α (-p)) =
        (susyThetaPlusSym γ α p)ᴴ := by
      rw [susyThetaMinusSym, susyThetaPlusSym, hsmul_conj, hcs, superTimeRevOpConj_block,
        h0_conj, (wpSymbol_timeRev γ α p).1, conjTranspose_smul, star_def, hcs,
        blockMat4_conjTranspose, conjTranspose_zero, (wpSymbol_conjTranspose γ α p).2]
    rw [susyHamSym, hadd_conj, hmul_conj, hmul_conj, htp, htm, ← conjTranspose_mul,
      ← conjTranspose_mul, ← conjTranspose_add, susyHamSym]

end Papers.arxiv_2304_08097
