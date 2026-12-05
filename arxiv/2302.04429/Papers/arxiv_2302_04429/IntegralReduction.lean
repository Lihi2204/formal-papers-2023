module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahiro Watanabe, "On the calculation of
   the ramified Siegel series", arXiv:2302.04429 (v2), https://arxiv.org/abs/2302.04429, DOI:
   https://doi.org/10.1007/s40993-026-00708-3. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04429.InducedRep
public import PaperLib.NumberTheory.LocalField.SymmetricJordan
public import PaperLib.NumberTheory.LocalField.IwahoriOrbitClassification
public import PaperLib.NumberTheory.LocalField.IwahoriOrbitMeasure
public import PaperLib.NumberTheory.LocalField.IwahoriGaussIntegral
public import PaperLib.NumberTheory.LocalField.IwahoriOrbitDensity
import PaperLib.NumberTheory.LocalField.WeilConstant
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Integral Orbit Reduction and Theorem 3.5 for the Ramified Siegel Series

Defines $S_t(B, s)^\omega$ (Definition 2.1), proves the non-dyadic Jordan splitting (Lemma 3.1)
and $\mathrm{GL}_n(\mathfrak{o}_F)$-congruence invariance, evaluates $f_t$ on Iwahori orbit
representatives, and derives orbit decomposition, compact-lattice stabilization, Theorem 3.5
(`\label{main}`, $t = 0$), and $S_n(B, s)^\omega = 1$ for Masahiro Watanabe, *On the calculation
of the ramified Siegel series* (`arXiv:2302.04429v2`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2302_04429.siegelSeries`: the ramified Siegel series $S_t(B, s)^\omega$
  (Definition 2.1).
- `Papers.arxiv_2302_04429.integral_jordan_splitting`,
  `Papers.arxiv_2302_04429.jordan_splitting_uniqueness`,
  `Papers.arxiv_2302_04429.jordan_splitting_raw_unit_ne_padicThree`: non-dyadic Jordan
  splitting (Lemma 3.1), uniqueness modulo $(\mathfrak{o}_F^\times)^2$, and
  $\mathbb{Q}_3$ sharpness witness.
- `Papers.arxiv_2302_04429.siegelSeries_symCongrTranspose`:
  $\mathrm{GL}_n(\mathfrak{o}_F)$-congruence invariance of $S_t(B, s)^\omega$.
- `Papers.arxiv_2302_04429.siegelBasisFun_J_unip_iwahoriRepSym`: evaluation of
  $f_t(w_n u_+(S(\sigma, h, \varepsilon)))$.
- `Papers.arxiv_2302_04429.siegelTruncatedIntegral_eq_of_le`,
  `Papers.arxiv_2302_04429.siegelSeries_hasSum`,
  `Papers.arxiv_2302_04429.siegelSeries_zero_eq_sum`: compact-lattice stabilization, general
  orbit decomposition, and Theorem 3.5 at $t = 0$.
- `Papers.arxiv_2302_04429.siegelSeries_last_eq_one`: identity $S_n(B, s)^\omega = 1$ for
  integral $B$.

## Source correspondence

- `On_the_calculation_of_the_ramified_Siegel_series_250901.tex`
  lines 339–349 (Definition 2.1), 388–396 (Lemma 3.1 `\label{Jordan}`, with "modulo
  ${\mathfrak{o}^\times}^2$" added in `v2` at line 395), 398–567 ($\mathrm{GL}_n(\mathfrak{o})$
  congruence invariance and $f_t$ evaluation), 687–754 (Section 3.3, Theorem 3.5 `\label{main}`
  at lines 748–752), 925–939 (Section 4 orbit sum), and 1236–1239 ($S_n(B, s) = 1$).
-/

public section
namespace Papers.arxiv_2302_04429
open Filter IsLocalRing IsNonarchimedeanLocalField Matrix MeasureTheory TauCeti
open scoped Topology ValuativeRel

section Definitions
variable {F : Type*} [Field F]
/-- The integrand $X \mapsto \varphi(w_n u_+(X)) \psi(-\mathrm{tr}(BX))$ on $\mathrm{Sym}_n(F)$. -/
noncomputable def siegelIntegrand {n : ℕ} (ψ : AddChar F ℂ) (φ : GLSymplectic (Fin n) F → ℂ)
    (B X : symSubmodule F n) : ℂ :=
  φ (weylRep F n ⟨n, Nat.lt_succ_self n⟩ * siegelUnipUpper (X : Matrix (Fin n) (Fin n) F)
    (isSymm_coe X)) * ψ (-((B : Matrix (Fin n) (Fin n) F) * (X : Matrix (Fin n) (Fin n) F)).trace)
/-- Defining formula for `siegelIntegrand`. -/
theorem siegelIntegrand_def {n : ℕ} (ψ : AddChar F ℂ) (φ : GLSymplectic (Fin n) F → ℂ)
    (B X : symSubmodule F n) : siegelIntegrand ψ φ B X = φ (weylRep F n ⟨n, Nat.lt_succ_self n⟩ *
      siegelUnipUpper (X : Matrix (Fin n) (Fin n) F) (isSymm_coe X)) *
      ψ (-((B : Matrix (Fin n) (Fin n) F) * (X : Matrix (Fin n) (Fin n) F)).trace) := by rfl

section Measures
variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
/-- Truncated Siegel integral over $\mathrm{Sym}_n(\mathfrak{m}_F^{-N})$. -/
noncomputable def siegelTruncatedIntegral {n : ℕ} (ψ : AddChar F ℂ)
    (φ : GLSymplectic (Fin n) F → ℂ) (B : symSubmodule F n) (N : ℕ) : ℂ :=
  ∫ X in symLattice F n (-(N : ℤ)), siegelIntegrand ψ φ B X ∂(symAddHaar F n)
/-- Defining formula for `siegelTruncatedIntegral`. -/
theorem siegelTruncatedIntegral_def {n : ℕ} (ψ : AddChar F ℂ)
    (φ : GLSymplectic (Fin n) F → ℂ) (B : symSubmodule F n) (N : ℕ) :
    siegelTruncatedIntegral ψ φ B N =
      ∫ X in symLattice F n (-(N : ℤ)), siegelIntegrand ψ φ B X ∂(symAddHaar F n) := by rfl
/-- Full Bochner integral over $\mathrm{Sym}_n(F)$. -/
noncomputable def siegelBochnerIntegral {n : ℕ} (ψ : AddChar F ℂ)
    (φ : GLSymplectic (Fin n) F → ℂ) (B : symSubmodule F n) : ℂ :=
  ∫ X : symSubmodule F n, siegelIntegrand ψ φ B X ∂(symAddHaar F n)
/-- Defining formula for `siegelBochnerIntegral`. -/
theorem siegelBochnerIntegral_def {n : ℕ} (ψ : AddChar F ℂ)
    (φ : GLSymplectic (Fin n) F → ℂ) (B : symSubmodule F n) : siegelBochnerIntegral ψ φ B =
      ∫ X : symSubmodule F n, siegelIntegrand ψ φ B X ∂(symAddHaar F n) := by rfl
/-- Limit as $N \to \infty$ of the truncated Siegel integrals. -/
noncomputable def siegelSeriesIntegral {n : ℕ} (ψ : AddChar F ℂ) (φ : GLSymplectic (Fin n) F → ℂ)
    (B : symSubmodule F n) : ℂ := Filter.limUnder Filter.atTop (siegelTruncatedIntegral ψ φ B)
/-- Defining formula for `siegelSeriesIntegral`. -/
theorem siegelSeriesIntegral_def {n : ℕ} (ψ : AddChar F ℂ) (φ : GLSymplectic (Fin n) F → ℂ)
    (B : symSubmodule F n) : siegelSeriesIntegral ψ φ B =
      Filter.limUnder Filter.atTop (siegelTruncatedIntegral ψ φ B) := by rfl
/-- The ramified Siegel series $S_t(B, s)^\omega$ associated to $f_t$ (Definition 2.1,
`On_the_calculation_of_the_ramified_Siegel_series_250901.tex:339-349`). -/
noncomputable def siegelSeries (h2u : IsUnit (2 : 𝒪[F])) {n : ℕ} (ψ : AddChar F ℂ)
    (ω : Fˣ →* ℂˣ) (hω : ∀ x : Fˣ, ω x ^ 2 = 1) (t : Fin (n + 1)) (B : symSubmodule F n)
    (s : ℂ) : ℂ := siegelSeriesIntegral ψ
  (siegelBasisFun h2u n ω hω (s - ((n : ℂ) + 1) / 2) t : GLSymplectic (Fin n) F → ℂ) B
/-- Defining formula for `siegelSeries`. -/
theorem siegelSeries_def (h2u : IsUnit (2 : 𝒪[F])) {n : ℕ} (ψ : AddChar F ℂ) (ω : Fˣ →* ℂˣ)
    (hω : ∀ x : Fˣ, ω x ^ 2 = 1) (t : Fin (n + 1)) (B : symSubmodule F n) (s : ℂ) :
    siegelSeries h2u ψ ω hω t B s = siegelSeriesIntegral ψ (siegelBasisFun h2u n ω hω
      (s - ((n : ℂ) + 1) / 2) t : GLSymplectic (Fin n) F → ℂ) B := by rfl
end Measures

private lemma continuous_siegelUnipUpper [TopologicalSpace F] [IsTopologicalRing F] (n : ℕ) :
    Continuous (fun X : symSubmodule F n ↦
      siegelUnipUpper (X : Matrix (Fin n) (Fin n) F) (isSymm_coe X)) := by
  have hc : Continuous (fun M : Matrix (Fin n) (Fin n) F ↦
      fromBlocks (1 : Matrix (Fin n) (Fin n) F) M 0 (1 : Matrix (Fin n) (Fin n) F)) :=
    continuous_const.matrix_fromBlocks continuous_id continuous_const continuous_const
  refine continuous_induced_rng.2 (Units.continuous_iff.2
    ⟨(hc.comp continuous_subtype_val).congr fun X ↦ (coe_siegelUnipUpper _ _).symm,
     (hc.comp continuous_subtype_val.neg).congr fun X ↦ by
       change fromBlocks (1 : Matrix (Fin n) (Fin n) F) (-(X : Matrix (Fin n) (Fin n) F)) 0 1 =
         ((siegelUnipUpper (X : Matrix (Fin n) (Fin n) F) (isSymm_coe X)).1⁻¹).val
       rw [Matrix.coe_units_inv]; refine (Matrix.inv_eq_left_inv ?_).symm
       rw [coe_siegelUnipUpper, fromBlocks_multiply]; simp [fromBlocks_one]⟩)
/-- Continuity of `siegelIntegrand` for locally constant $\varphi$ and smooth unitary $\psi$. -/
theorem continuous_siegelIntegrand_of_isLocallyConstant [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n : ℕ} {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    {φ : GLSymplectic (Fin n) F → ℂ} (hφ : IsLocallyConstant φ) (B : symSubmodule F n) :
    Continuous (siegelIntegrand ψ φ B) :=
  (hφ.continuous.comp (continuous_const.mul (continuous_siegelUnipUpper n))).mul
    ((isSmoothUnitaryAddChar_iff.mp hψ).1.comp
      (continuous_const.matrix_mul continuous_subtype_val).matrix_trace.neg)
/-- Continuity of `siegelIntegrand` for $\varphi \in I_n(\omega, s')^{\Gamma, \omega}$. -/
theorem continuous_siegelIntegrand [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {h2u : IsUnit (2 : 𝒪[F])} {n : ℕ} {ω : Fˣ →* ℂˣ}
    {hω : ∀ x : Fˣ, ω x ^ 2 = 1} {s' : ℂ} {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    {φ : GLSymplectic (Fin n) F → ℂ} (hφ : φ ∈ parahoricSubspace h2u n ω hω s')
    (B : symSubmodule F n) : Continuous (siegelIntegrand ψ φ B) :=
  continuous_siegelIntegrand_of_isLocallyConstant hψ
    (mem_inducedSpace_iff.mp (mem_parahoricSubspace_iff.mp hφ).1).1 B
/-- Local integrability of `siegelIntegrand` on each compact lattice. -/
theorem integrableOn_symLattice_siegelIntegrand [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] {n : ℕ} {ψ : AddChar F ℂ}
    (hψ : IsSmoothUnitaryAddChar ψ) {φ : GLSymplectic (Fin n) F → ℂ} (hφ : IsLocallyConstant φ)
    (B : symSubmodule F n) (N : ℕ) :
    IntegrableOn (siegelIntegrand ψ φ B) (symLattice F n (-(N : ℤ))) (symAddHaar F n) :=
  (continuous_siegelIntegrand_of_isLocallyConstant hψ hφ B).continuousOn.integrableOn_compact
    (isCompact_symLattice F n (-(N : ℤ)))
end Definitions

section JordanAndCongruence
variable {F : Type*} [Field F] [ValuativeRel F]
private lemma mapInt_mul_inv {n : ℕ} (U : GL (Fin n) 𝒪[F]) :
    U.val.map (algebraMap 𝒪[F] F) * U⁻¹.val.map (algebraMap 𝒪[F] F) = 1 := by
  rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul, Units.mul_inv, map_one]
private lemma congr_cancel_intUnit {n : ℕ} (U : GL (Fin n) 𝒪[F]) {A B : Matrix (Fin n) (Fin n) F}
    (h : (U.val.map (algebraMap 𝒪[F] F))ᵀ * A * U.val.map (algebraMap 𝒪[F] F) = B) :
    A = (U⁻¹.val.map (algebraMap 𝒪[F] F))ᵀ * B * U⁻¹.val.map (algebraMap 𝒪[F] F) := by
  rw [← h]; simp only [← Matrix.mul_assoc]
  rw [show (U⁻¹.val.map (algebraMap 𝒪[F] F))ᵀ * (U.val.map (algebraMap 𝒪[F] F))ᵀ = 1 by
    rw [← transpose_mul, mapInt_mul_inv, transpose_one], Matrix.one_mul, Matrix.mul_assoc,
    mapInt_mul_inv, Matrix.mul_one]
/-- **Lemma 3.1 (existence,
`On_the_calculation_of_the_ramified_Siegel_series_250901.tex:388-396`)**: Jordan splitting on
$\mathrm{Sym}_n(\mathfrak{o}_F) \cap S_n(F)$. -/
theorem integral_jordan_splitting [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (h2u : IsUnit (2 : 𝒪[F])) {ϖ : Fˣ} (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1)
    {n : ℕ} {X : symSubmodule F n} (hX : X ∈ symLattice F n 0 ∩ nondegSymSet F n) :
    ∃ (U : GL (Fin n) 𝒪[F]) (α : Fin n → 𝒪[F]ˣ) (ν : Fin n → ℤ),
      Monotone ν ∧ (∀ i, 0 ≤ ν i) ∧ X = symCongrTranspose (U.val.map (algebraMap 𝒪[F] F))
        (symDiagonal fun i ↦ ((α i : 𝒪[F]) : F) * (ϖ : F) ^ (ν i)) := by
  obtain ⟨U, α, ν, hmono, hnn, heq⟩ := exists_integral_jordan_splitting F h2u hϖ hX.1 hX.2
  exact ⟨U⁻¹, α, ν, hmono, hnn, Subtype.ext <| by
    rw [coe_symCongrTranspose, coe_symDiagonal]; exact congr_cancel_intUnit U heq⟩
/-- **Lemma 3.1 (uniqueness,
`On_the_calculation_of_the_ramified_Siegel_series_250901.tex:388-396`)**: multiplicity and
square class modulo $(\mathfrak{o}_F^\times)^2$ of block products. -/
theorem jordan_splitting_uniqueness [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (h2u : IsUnit (2 : 𝒪[F])) {ϖ : Fˣ} (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1)
    {n : ℕ} (U U' : GL (Fin n) 𝒪[F]) (α α' : Fin n → 𝒪[F]ˣ) (ν ν' : Fin n → ℤ)
    (hcongr : symCongrTranspose (U.val.map (algebraMap 𝒪[F] F))
        (symDiagonal fun i ↦ ((α i : 𝒪[F]) : F) * (ϖ : F) ^ (ν i)) =
      symCongrTranspose (U'.val.map (algebraMap 𝒪[F] F))
        (symDiagonal fun i ↦ ((α' i : 𝒪[F]) : F) * (ϖ : F) ^ (ν' i))) (m : ℤ) :
    (Finset.univ.filter fun i ↦ ν i = m).card = (Finset.univ.filter fun i ↦ ν' i = m).card ∧
    IsSquare ((∏ i ∈ Finset.univ.filter fun i ↦ ν i = m, α i) *
      (∏ i ∈ Finset.univ.filter fun i ↦ ν' i = m, α' i)⁻¹) ∧
    ((∏ i ∈ Finset.univ.filter fun i ↦ ν i = m, α i : 𝒪[F]ˣ) :
        𝒪[F]ˣ ⧸ Subgroup.square 𝒪[F]ˣ) =
      (∏ i ∈ Finset.univ.filter fun i ↦ ν' i = m, α' i : 𝒪[F]ˣ) := by
  have h0 := congrArg (fun Z : symSubmodule F n ↦ (Z : Matrix (Fin n) (Fin n) F)) hcongr
  simp only [coe_symCongrTranspose, coe_symDiagonal] at h0
  have h1 := congr_cancel_intUnit U' h0.symm
  have hmat : ((U * U'⁻¹).val.map (algebraMap 𝒪[F] F))ᵀ *
      (Matrix.diagonal fun i ↦ ((α i : 𝒪[F]) : F) * (ϖ : F) ^ (ν i)) *
      ((U * U'⁻¹).val.map (algebraMap 𝒪[F] F)) =
      Matrix.diagonal fun i ↦ ((α' i : 𝒪[F]) : F) * (ϖ : F) ^ (ν' i) := by
    rw [show (U * U'⁻¹).val.map (algebraMap 𝒪[F] F) = U.val.map (algebraMap 𝒪[F] F) *
        U'⁻¹.val.map (algebraMap 𝒪[F] F) by simp [← RingHom.mapMatrix_apply], Matrix.transpose_mul]
    simpa only [Matrix.mul_assoc] using h1.symm
  have hr := jordan_splitting_multiplicity_and_squareClass_unique F h2u hϖ
    (U * U'⁻¹) α α' ν ν' hmat m
  exact ⟨hr.1, hr.2, jordan_splitting_quotientSquare_eq F h2u hϖ (U * U'⁻¹) α α' ν ν' hmat m⟩
/-- Sharpness witness over $\mathbb{Q}_3$ for Lemma 3.1: `arXiv:2302.04429v1`
omitted "modulo ${\mathfrak{o}^\times}^2$", whereas `arXiv:2302.04429v2` added it at
`On_the_calculation_of_the_ramified_Siegel_series_250901.tex:395`; raw unit products are not
congruence-invariant. -/
theorem jordan_splitting_raw_unit_ne_padicThree :
    ∃ (U : GL (Fin 1) 𝒪[ℚ_[3]]) (u : 𝒪[ℚ_[3]]ˣ),
      (U.val.map (algebraMap 𝒪[ℚ_[3]] ℚ_[3]))ᵀ * (Matrix.diagonal fun _ : Fin 1 ↦ (1 : ℚ_[3])) *
        (U.val.map (algebraMap 𝒪[ℚ_[3]] ℚ_[3])) =
        (Matrix.diagonal fun _ : Fin 1 ↦ ((u : 𝒪[ℚ_[3]]) : ℚ_[3])) ∧ u ≠ 1 :=
  jordan_splitting_sharpness_raw_unit_padicThree

private noncomputable def glTranspose {n : ℕ} (U : GL (Fin n) 𝒪[F]) : GL (Fin n) 𝒪[F] :=
  ⟨U.valᵀ, (U⁻¹).valᵀ, by rw [← transpose_mul, Units.inv_mul, transpose_one],
    by rw [← transpose_mul, Units.mul_inv, transpose_one]⟩
private noncomputable def mapIntGL {n : ℕ} : GL (Fin n) 𝒪[F] →* GL (Fin n) F :=
  Units.map (RingHom.mapMatrix (algebraMap 𝒪[F] F)).toMonoidHom
private lemma parahoricChar_of_blockD_gl [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (h2u : IsUnit (2 : 𝒪[F])) {n : ℕ} (ω : Fˣ →* ℂˣ) (hω : ∀ x : Fˣ, ω x ^ 2 = 1)
    (γ : siegelParahoric F n) (D : GL (Fin n) 𝒪[F])
    (hD : ∀ r c, γ.1.1.val (Sum.inr r) (Sum.inr c) = (D.val r c : F)) : parahoricChar h2u ω hω γ =
      ω (Units.map (Subring.subtype 𝒪[F]).toMonoidHom (Matrix.GeneralLinearGroup.det D)) := by
  rw [parahoricChar_apply]; congr 1; ext; change ((Matrix.det _ : 𝒪[F]) : F) = _
  rw [show (fun r c : Fin n ↦ (⟨γ.1.1.val (Sum.inr r) (Sum.inr c), (mem_maxCompactSp_iff.mp
      (mem_siegelParahoric_iff.mp γ.2).1) (Sum.inr r) (Sum.inr c)⟩ : 𝒪[F])) = D.val from
    Matrix.ext fun r c ↦ Subtype.ext (hD r c), ← Matrix.GeneralLinearGroup.val_det_apply]; rfl
/-- Left-$\mathrm{GL}_n(\mathfrak{o}_F)$-congruence invariance at $w_n u_+(X)$. -/
theorem parahoricSubspace_J_unip_symCongr [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {h2u : IsUnit (2 : 𝒪[F])} {n : ℕ} {ω : Fˣ →* ℂˣ} {hω : ∀ x : Fˣ, ω x ^ 2 = 1} {s' : ℂ}
    {φ : GLSymplectic (Fin n) F → ℂ} (hφ : φ ∈ parahoricSubspace h2u n ω hω s')
    (U : GL (Fin n) 𝒪[F]) (X : symSubmodule F n) :
    φ (weylRep F n ⟨n, Nat.lt_succ_self n⟩ *
        siegelUnipUpper ((symCongr (U.val.map (algebraMap 𝒪[F] F)) X : symSubmodule F n) :
          Matrix (Fin n) (Fin n) F) (isSymm_coe _)) =
      φ (weylRep F n ⟨n, Nat.lt_succ_self n⟩ *
        siegelUnipUpper (X : Matrix (Fin n) (Fin n) F) (isSymm_coe X)) := by
  let U₀ := U.val.map (algebraMap 𝒪[F] F)
  let pL : siegelParabolic F n :=
    ⟨siegelLevi (mapIntGL (glTranspose U)⁻¹), siegelLevi_mem_siegelParabolic _⟩
  let γR : siegelParahoric F n := ⟨siegelLevi (mapIntGL U⁻¹),
    siegelParabolic_inf_maxCompactSp_le_siegelParahoric F n ⟨siegelLevi_mem_siegelParabolic _,
      mem_maxCompactSp_iff.mpr fun x y ↦ by rw [coe_siegelLevi, ← map_inv]; cases x <;>
        cases y <;> first | exact (U⁻¹.val _ _).2 | exact (U.val _ _).2 | exact zero_mem _⟩⟩
  have hprod : weylRep F n ⟨n, Nat.lt_succ_self n⟩ * siegelUnipUpper ((symCongr U₀ X :
      symSubmodule F n) : Matrix (Fin n) (Fin n) F) (isSymm_coe _) = pL.1 * (weylRep F n
      ⟨n, Nat.lt_succ_self n⟩ * siegelUnipUpper (X : Matrix _ _ F) (isSymm_coe X)) * γR.1 := by
    have hT₁ : ((mapIntGL (glTranspose U)⁻¹)⁻¹.val)ᵀ = U₀ := by
      change ((U.valᵀ).map (algebraMap 𝒪[F] F))ᵀ = U₀
      rw [Matrix.transpose_map, transpose_transpose]
    have hT₂ : (mapIntGL (glTranspose U)⁻¹).val * U₀ᵀ = 1 := by
      change (U⁻¹.valᵀ).map (algebraMap 𝒪[F] F) * U₀ᵀ = 1
      rw [Matrix.transpose_map, ← transpose_mul, mapInt_mul_inv, transpose_one]
    ext x y; simp only [Subgroup.coe_mul, Units.val_mul, coe_weylRep_last, coe_siegelUnipUpper,
      coe_symCongr, coe_siegelLevi, pL, γR, Matrix.J, fromBlocks_multiply, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg]
    rw [hT₁, show ((mapIntGL U⁻¹)⁻¹.val)ᵀ = U₀ᵀ from rfl, Matrix.neg_mul, hT₂, neg_zero,
      zero_add, show (mapIntGL U⁻¹).val = U⁻¹.val.map (algebraMap 𝒪[F] F) from rfl,
      mapInt_mul_inv U, Matrix.mul_assoc]
  have hdetL : (siegelUpperLeft pL).det =
      Units.map (Subring.subtype 𝒪[F]).toMonoidHom (Matrix.GeneralLinearGroup.det U)⁻¹ := by
    ext; change (siegelUpperLeft pL).val.det = _; rw [coe_siegelUpperLeft]
    have hUL : pL.1.1.val.toBlocks₁₁ = (U⁻¹.valᵀ).map (algebraMap 𝒪[F] F) := by
      ext r c; change (siegelLevi _).1.val (Sum.inl r) (Sum.inl c) = _; rw [coe_siegelLevi]; rfl
    rw [hUL, ← RingHom.mapMatrix_apply, ← RingHom.map_det, det_transpose,
      ← Matrix.GeneralLinearGroup.val_det_apply, map_inv]; rfl
  have hcharR : parahoricChar h2u ω hω γR =
      ω (Units.map (Subring.subtype 𝒪[F]).toMonoidHom (Matrix.GeneralLinearGroup.det U)) := by
    rw [parahoricChar_of_blockD_gl h2u ω hω γR (glTranspose U) fun r c ↦ by
      simp [γR, coe_siegelLevi, ← map_inv, glTranspose]; rfl]
    congr 2; ext; simp [Matrix.GeneralLinearGroup.val_det_apply, glTranspose]
  have hmem := mem_parahoricSubspace_iff.mp hφ
  change φ (weylRep F n ⟨n, Nat.lt_succ_self n⟩ * siegelUnipUpper
    ((symCongr U₀ X : symSubmodule F n) : Matrix (Fin n) (Fin n) F) (isSymm_coe _)) = _
  rw [hprod, hmem.2 γR _, (mem_inducedSpace_iff.mp hmem.1).2 pL _,
    show normalizedAbsoluteValue F ((siegelUpperLeft pL).det : F) = 1 from
      hdetL ▸ TauCeti.normalizedAbsoluteValue_coe_unit _, hdetL, hcharR]; simp [map_inv]

section CongruenceHaar
variable [TopologicalSpace F] [IsNonarchimedeanLocalField F]
private lemma symCongr_mem_symLattice_iff {n : ℕ} (U : GL (Fin n) 𝒪[F]) (k : ℤ)
    (X : symSubmodule F n) :
    symCongr (U.val.map (algebraMap 𝒪[F] F)) X ∈ symLattice F n k ↔ X ∈ symLattice F n k := by
  have hfwd (V : GL (Fin n) 𝒪[F]) (Y : symSubmodule F n) (hY : Y ∈ symLattice F n k) :
      symCongr (V.val.map (algebraMap 𝒪[F] F)) Y ∈ symLattice F n k := by
    rw [mem_symLattice_iff, mem_matrixLattice_iff] at hY ⊢; intro i j
    rw [coe_symCongr, Matrix.mul_apply]; refine (valuationBallAddSubgroup F k).sum_mem fun c _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine (valuationBallAddSubgroup F k).sum_mem fun d _ ↦ ?_
    have hV (a b : Fin n) : (V.val.map (algebraMap 𝒪[F] F)) a b ∈ valuationBall F 0 :=
      valuationBall_zero (K := F) ▸ SetLike.mem_coe.mpr (V.val a b).2
    simpa [mem_valuationBallAddSubgroup_iff] using
      mul_mem_valuationBall (mul_mem_valuationBall (hV i d) (hY d c)) (hV j c)
  refine ⟨fun h ↦ ?_, hfwd U X⟩; have h1 := hfwd U⁻¹ _ h
  rwa [← symCongr_mul, show U⁻¹.val.map (algebraMap 𝒪[F] F) * U.val.map (algebraMap 𝒪[F] F) = 1
    by simpa only [inv_inv] using mapInt_mul_inv U⁻¹, symCongr_one] at h1
private noncomputable def symCongrHomeo {n : ℕ} (U : GL (Fin n) 𝒪[F]) :
    symSubmodule F n ≃ₜ symSubmodule F n where
  toFun := symCongr (U.val.map (algebraMap 𝒪[F] F))
  invFun := symCongr (U⁻¹.val.map (algebraMap 𝒪[F] F))
  left_inv X := by rw [← symCongr_mul, show U⁻¹.val.map (algebraMap 𝒪[F] F) * U.val.map
    (algebraMap 𝒪[F] F) = 1 by simpa only [inv_inv] using mapInt_mul_inv U⁻¹, symCongr_one]
  right_inv X := by rw [← symCongr_mul, mapInt_mul_inv, symCongr_one]
  continuous_toFun := continuous_induced_rng.mpr <| ((continuous_const.mul
    continuous_subtype_val).mul continuous_const).congr fun X ↦ (coe_symCongr _ X).symm
  continuous_invFun := continuous_induced_rng.mpr <| ((continuous_const.mul
    continuous_subtype_val).mul continuous_const).congr fun X ↦ (coe_symCongr _ X).symm
private lemma measurePreserving_symCongr_intUnit [MeasurableSpace F] [BorelSpace F] {n : ℕ}
    (U : GL (Fin n) 𝒪[F]) :
    MeasurePreserving (symCongrHomeo U) (symAddHaar F n) (symAddHaar F n) where
  measurable := (symCongrHomeo U).continuous.measurable
  map_eq := Measure.ext fun E _ ↦ by
    change ((symAddHaar F n).map (symCongrHomeo U).toMeasurableEquiv) E = symAddHaar F n E
    have hdet : normalizedAbsoluteValue F (mapIntGL U⁻¹ : GL (Fin n) F).val.det = 1 := by
      rw [show (mapIntGL U⁻¹ : GL (Fin n) F).val.det = ((U⁻¹.det : 𝒪[F]) : F) by
        change (U⁻¹.val.map (algebraMap 𝒪[F] F)).det = _
        rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; rfl]
      exact normalizedAbsoluteValue_coe_unit (Matrix.GeneralLinearGroup.det U⁻¹)
    rw [(symCongrHomeo U).toMeasurableEquiv.map_apply]
    change symAddHaar F n ((symCongrHomeo U).toEquiv ⁻¹' E) = symAddHaar F n E
    rw [((symCongrHomeo U).toEquiv.image_symm_eq_preimage E).symm]
    change symAddHaar F n (symCongr ((mapIntGL U⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) ''
      E) = symAddHaar F n E
    have hcast1 : (((1 : ℚ≥0) : ENNReal) ^ (n + 1)) = 1 := by
      change (((1 : ℚ≥0) : NNReal) : ENNReal) ^ (n + 1) = 1; simp
    rw [symAddHaar_image_symCongr F (mapIntGL U⁻¹), hdet, hcast1, one_mul]
/-- $\mathrm{GL}_n(\mathfrak{o}_F)$-congruence invariance of truncated Siegel integrals. -/
theorem siegelTruncatedIntegral_symCongrTranspose [MeasurableSpace F] [BorelSpace F]
    {h2u : IsUnit (2 : 𝒪[F])} {n : ℕ} {ω : Fˣ →* ℂˣ} {hω : ∀ x : Fˣ, ω x ^ 2 = 1} {s' : ℂ}
    (ψ : AddChar F ℂ) {φ : GLSymplectic (Fin n) F → ℂ}
    (hφ : φ ∈ parahoricSubspace h2u n ω hω s') (U : GL (Fin n) 𝒪[F]) (B : symSubmodule F n)
    (N : ℕ) :
    siegelTruncatedIntegral ψ φ (symCongrTranspose (U.val.map (algebraMap 𝒪[F] F)) B) N =
      siegelTruncatedIntegral ψ φ B N := by
  have hpre : (symCongrHomeo U) ⁻¹' symLattice F n (-(N : ℤ)) = symLattice F n (-(N : ℤ)) :=
    Set.ext fun X ↦ symCongr_mem_symLattice_iff U (-(N : ℤ)) X
  rw [siegelTruncatedIntegral_def, siegelTruncatedIntegral_def,
    ← (measurePreserving_symCongr_intUnit U).setIntegral_preimage_emb
      (symCongrHomeo U).measurableEmbedding (siegelIntegrand ψ φ B) (symLattice F n (-(N : ℤ))),
    hpre]
  refine setIntegral_congr_fun (isOpen_symLattice F n (-(N : ℤ))).measurableSet fun X _ ↦ ?_
  simp only [siegelIntegrand_def]; rw [show (symCongrHomeo U X : symSubmodule F n) =
      symCongr (U.val.map (algebraMap 𝒪[F] F)) X from rfl, parahoricSubspace_J_unip_symCongr hφ U X]
  congr 2; rw [coe_symCongrTranspose, coe_symCongr]; simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm ((U.val.map (algebraMap 𝒪[F] F))ᵀ)]; simp only [Matrix.mul_assoc]
/-- $\mathrm{GL}_n(\mathfrak{o}_F)$-congruence invariance of `siegelSeriesIntegral`. -/
theorem siegelSeriesIntegral_symCongrTranspose [MeasurableSpace F] [BorelSpace F]
    {h2u : IsUnit (2 : 𝒪[F])} {n : ℕ} {ω : Fˣ →* ℂˣ} {hω : ∀ x : Fˣ, ω x ^ 2 = 1} {s' : ℂ}
    (ψ : AddChar F ℂ) {φ : GLSymplectic (Fin n) F → ℂ}
    (hφ : φ ∈ parahoricSubspace h2u n ω hω s') (U : GL (Fin n) 𝒪[F]) (B : symSubmodule F n) :
    siegelSeriesIntegral ψ φ (symCongrTranspose (U.val.map (algebraMap 𝒪[F] F)) B) =
      siegelSeriesIntegral ψ φ B := by
  rw [siegelSeriesIntegral_def, siegelSeriesIntegral_def]
  congr 1; ext N; exact siegelTruncatedIntegral_symCongrTranspose ψ hφ U B N
/-- Congruence invariance $S_t({}^{\mathrm{T}}U B U, s)^\omega = S_t(B, s)^\omega$. -/
theorem siegelSeries_symCongrTranspose [MeasurableSpace F] [BorelSpace F]
    (h2u : IsUnit (2 : 𝒪[F])) {n : ℕ} (ψ : AddChar F ℂ) (ω : Fˣ →* ℂˣ)
    (hω : ∀ x : Fˣ, ω x ^ 2 = 1) (t : Fin (n + 1)) (U : GL (Fin n) 𝒪[F]) (B : symSubmodule F n)
    (s : ℂ) :
    siegelSeries h2u ψ ω hω t (symCongrTranspose (U.val.map (algebraMap 𝒪[F] F)) B) s =
      siegelSeries h2u ψ ω hω t B s :=
  siegelSeriesIntegral_symCongrTranspose ψ (siegelBasisFun h2u n ω hω _ t).2 U B
end CongruenceHaar
end JordanAndCongruence

section BasisEvaluation
variable {F : Type*} [Field F] [ValuativeRel F]
/-- Half the number of non-fixed indices $i$ with $h_i < 0$. -/
def c2Neg {n : ℕ} (σ : Equiv.Perm (Fin n)) (h : Fin n → ℤ) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ σ i ≠ i ∧ h i < 0).card / 2
/-- Defining formula for `c2Neg`. -/
theorem c2Neg_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (h : Fin n → ℤ) :
    c2Neg σ h = (Finset.univ.filter fun i : Fin n ↦ σ i ≠ i ∧ h i < 0).card / 2 := by rfl

private lemma sign_perm_invol {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α)
    (hσ : σ * σ = 1) : Equiv.Perm.sign σ = (-1 : ℤˣ) ^ (σ.support.card / 2) := by
  suffices ∀ k (τ : Equiv.Perm α), τ * τ = 1 → τ.support.card = k →
      Equiv.Perm.sign τ = (-1 : ℤˣ) ^ (k / 2) from this _ σ hσ rfl
  intro k; induction k using Nat.strong_induction_on with | ind k ih =>
  intro τ hτ hk; rcases τ.support.eq_empty_or_nonempty with hemp | ⟨a, ha⟩
  · have hτ1 := Equiv.Perm.support_eq_empty_iff.mp hemp; subst hτ1; simp [← hk, hemp]
  · set b := τ a; have hab : a ≠ b := (Equiv.Perm.mem_support.mp ha).symm
    have hτi : ∀ x, τ (τ x) = x := Equiv.Perm.ext_iff.mp hτ; let σ' := Equiv.swap a b * τ
    have hσ'o {x} (h1 : x ≠ a) (h2 : x ≠ b) : σ' x = τ x :=
      Equiv.swap_apply_of_ne_of_ne (fun h ↦ h2 (τ.injective (h.trans (hτi a).symm)))
        (fun h ↦ h1 (τ.injective h))
    have hσ'_inv : σ' * σ' = 1 := Equiv.ext fun x ↦ by
      by_cases h1 : x = a; · simp [h1, σ', b]
      by_cases h2 : x = b; · simp [h2, σ', b, hτi a]
      exact (congrArg σ' (hσ'o h1 h2)).trans ((hσ'o (fun h ↦ h2 (τ.injective
        (h.trans (hτi a).symm))) (fun h ↦ h1 (τ.injective h))).trans (hτi x))
    have hsupp : τ.support = insert a (insert b σ'.support) := by
      ext x; simp only [Equiv.Perm.mem_support, Finset.mem_insert]
      by_cases h1 : x = a; · rw [h1]; exact iff_of_true hab.symm (.inl rfl)
      by_cases h2 : x = b; · rw [h2]; simp [b, hτi a, hab]
      simp [h1, h2, hσ'o h1 h2]
    have hcard : σ'.support.card + 2 = k := by
      rw [← hk, hsupp, Finset.card_insert_of_notMem (by simp [hab, σ', b]),
        Finset.card_insert_of_notMem (by simp [σ', b, hτi a])]
    rw [show τ = Equiv.swap a b * σ' by dsimp [σ']; rw [← mul_assoc, Equiv.swap_mul_self,
      one_mul], map_mul, Equiv.Perm.sign_swap hab, ih σ'.support.card (by omega) σ' hσ'_inv rfl,
      show k / 2 = σ'.support.card / 2 + 1 by omega, pow_succ']
private lemma isIwahoriRepIndex_inv {n : ℕ} {δ : 𝒪[F]ˣ} {σ : Equiv.Perm (Fin n)} {h : Fin n → ℤ}
    {ε : Fin n → 𝒪[F]ˣ} (h_idx : IsIwahoriRepIndex δ σ h ε) :
    IsIwahoriRepIndex δ⁻¹ σ (fun a ↦ -h a) (fun a ↦ (ε a)⁻¹) :=
  have hidx := isIwahoriRepIndex_iff.mp h_idx
  isIwahoriRepIndex_iff.mpr ⟨hidx.1, fun a ↦ by simp [hidx.2.1 a], fun a ↦ (hidx.2.2.1 a).imp
    (fun h1 ↦ by simp [h1]) (fun hδ ↦ by simp [hδ]), fun a ha ↦ by simp [hidx.2.2.2 a ha]⟩
private lemma iwahoriRepMat_mul_inv {n : ℕ} {δ : 𝒪[F]ˣ} (ϖ : Fˣ) {σ : Equiv.Perm (Fin n)}
    {h : Fin n → ℤ} {ε : Fin n → 𝒪[F]ˣ} (h_idx : IsIwahoriRepIndex δ σ h ε) :
    iwahoriRepMat ϖ σ h ε * iwahoriRepMat ϖ σ (fun a ↦ -h a) (fun a ↦ (ε a)⁻¹) = 1 ∧
    iwahoriRepMat ϖ σ (fun a ↦ -h a) (fun a ↦ (ε a)⁻¹) * iwahoriRepMat ϖ σ h ε = 1 := by
  have hidx := isIwahoriRepIndex_iff.mp h_idx
  have hσi : ∀ x, σ (σ x) = x := Equiv.Perm.ext_iff.mp hidx.1
  have hmul : iwahoriRepMat ϖ σ h ε * iwahoriRepMat ϖ σ (fun a ↦ -h a) (fun a ↦ (ε a)⁻¹) = 1 := by
    ext a c; rw [Matrix.mul_apply]; simp only [iwahoriRepMat_apply]
    rw [Finset.sum_eq_single (σ c) (fun _ _ hb ↦ by simp [hb])
      fun hm ↦ (hm (Finset.mem_univ _)).elim]
    have hε : ε (σ c) = ε c := if h1 : σ c = c then by rw [h1] else
      by rw [hidx.2.2.2 c h1, hidx.2.2.2 (σ c) fun h3 ↦ h1 (by rw [← h3, hσi c])]
    rcases eq_or_ne a c with rfl | hac
    · simp only [hσi a, ↓reduceIte, hε, hidx.2.1 a, Matrix.one_apply_eq]
      rw [mul_mul_mul_comm,
        show ((ε a : 𝒪[F]) : F) * ((((ε a)⁻¹ : 𝒪[F]ˣ) : 𝒪[F]) : F) = 1 by
          rw [← Subring.coe_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
            OneMemClass.coe_one],
        one_mul, ← zpow_add₀ ϖ.ne_zero, add_neg_cancel, zpow_zero]
    · simp [hσi c, hac]
  refine ⟨hmul, ?_⟩; rw [← Matrix.transpose_inj, Matrix.transpose_mul,
    (isSymm_iwahoriRepMat ϖ h_idx).eq, (isSymm_iwahoriRepMat ϖ (isIwahoriRepIndex_inv h_idx)).eq,
    hmul, transpose_one]
private lemma siegelUnipUpper_iwahoriRepSym {ϖ : Fˣ} {n : ℕ} {δ : 𝒪[F]ˣ}
    {σ : Equiv.Perm (Fin n)} {h : Fin n → ℤ} {ε : Fin n → 𝒪[F]ˣ}
    (h_idx : IsIwahoriRepIndex δ σ h ε) :
    siegelUnipUpper (iwahoriRepSym ϖ h_idx : Matrix (Fin n) (Fin n) F) (isSymm_coe _) =
      siegelUnipUpper (iwahoriRepMat ϖ σ h ε) (isSymm_iwahoriRepMat ϖ h_idx) := by
  ext x y; simp [coe_siegelUnipUpper, coe_iwahoriRepSym]
private lemma diagLt_comm_iwahoriRepMat {n m : ℕ} (ϖ : Fˣ) (τ : Equiv.Perm (Fin n)) (k : Fin n → ℤ)
    (η : Fin n → 𝒪[F]ˣ) (hτ : ∀ i : Fin n, (τ i).val < m ↔ i.val < m) :
    (diagonal fun i : Fin n ↦ if i.val < m then (1 : F) else 0) * iwahoriRepMat ϖ τ k η =
      iwahoriRepMat ϖ τ k η * (diagonal fun i : Fin n ↦ if i.val < m then (1 : F) else 0) := by
  ext i j; simp only [diagonal_mul, mul_diagonal, iwahoriRepMat_apply]
  by_cases hij : i = τ j
  · have htj : (τ j).val < m ↔ j.val < m := hτ j
    by_cases hj : j.val < m
    · simp [hij, hj, htj.mpr hj]
    · simp [hij, hj, htj.not.mpr hj]
  · simp [hij]

variable [TopologicalSpace F] [IsNonarchimedeanLocalField F]
private lemma coe_unit_mul_zpow_mem_valuationBall_iff {ϖ : Fˣ}
    (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1) (u : 𝒪[F]ˣ) (k m : ℤ) :
    ((u : 𝒪[F]) : F) * (ϖ : F) ^ k ∈ valuationBall F m ↔ m ≤ k := by
  have hu : ((u : 𝒪[F]) : F) * (ϖ : F) ^ k ≠ 0 :=
    mul_ne_zero (fun h ↦ u.ne_zero (Subtype.ext h)) (zpow_ne_zero k ϖ.ne_zero)
  have hval : normalizedValuationWithZero F (((u : 𝒪[F]) : F) * (ϖ : F) ^ k) =
      WithZero.exp k := by
    change normalizedValuationWithZero F ((Units.mk0 _ hu : Fˣ) : F) = _
    rw [TauCeti.normalizedValuationWithZero_coe, show Units.mk0 (((u : 𝒪[F]) : F) *
        (ϖ : F) ^ k) hu = Units.map (Subring.subtype 𝒪[F] : 𝒪[F] →* F) u * ϖ ^ k by ext; simp,
      map_mul, (TauCeti.normalizedValuation_eq_one_iff _).mpr
        ((TauCeti.normalizedAbsoluteValue_eq_one_iff _).mp (normalizedAbsoluteValue_coe_unit u)),
      one_mul, map_zpow, hϖ, ← ofAdd_zsmul, zsmul_one]; rfl
  rw [TauCeti.mem_valuationBall_iff, hval, WithZero.exp_le_exp]; exact or_iff_right hu
private lemma omega_and_abs_iwahoriRepMat {ϖ : Fˣ}
    (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1) (ω : Fˣ →* ℂˣ) {m : ℕ} {δ : 𝒪[F]ˣ}
    {τ : Equiv.Perm (Fin m)} {k : Fin m → ℤ} {η : Fin m → 𝒪[F]ˣ}
    (h_idx : IsIwahoriRepIndex δ τ k η) (hk : ∀ a : Fin m, τ a ≠ a → k a < 0) (s : ℂ)
    (hdet : (iwahoriRepMat ϖ τ k η).det ≠ 0) :
    (ω (Units.mk0 (iwahoriRepMat ϖ τ k η).det hdet) : ℂ) = (ω (-1) : ℂ) ^ c2Neg τ k *
      (ω ϖ : ℂ) ^ (∑ a : Fin m, k a) * (∏ a : Fin m, (ω (Units.map
        (Subring.subtype 𝒪[F]).toMonoidHom (η a)) : ℂ)) ∧
    ((normalizedAbsoluteValue F (iwahoriRepMat ϖ τ k η).det : ℝ) : ℂ) ^ (-s) =
      (Nat.card 𝓀[F] : ℂ) ^ (s * ((∑ a : Fin m, k a : ℤ) : ℂ)) := by
  have hc2 : τ.support.card / 2 = c2Neg τ k := by
    rw [c2Neg_def]; congr 2; ext a; simp only [Equiv.Perm.mem_support, ne_eq, Finset.mem_filter,
      Finset.mem_univ, true_and]; exact iff_self_and.mpr (hk a)
  have hu_eq : Units.mk0 (iwahoriRepMat ϖ τ k η).det hdet = ((-1 : Fˣ) ^ c2Neg τ k) *
      (∏ a : Fin m, Units.map (Subring.subtype 𝒪[F]).toMonoidHom (η a)) *
      ϖ ^ (∑ a : Fin m, k a) := by
    ext; rw [Units.val_mk0, det_iwahoriRepMat, sign_perm_invol τ (isIwahoriRepIndex_iff.mp h_idx).1,
      hc2]; simp [Units.coe_prod]
  refine ⟨?_, ?_⟩
  · rw [hu_eq, map_mul, map_mul, map_pow, map_prod, map_zpow]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_zpow_eq_zpow_val,
      Units.coe_prod]; ring
  · have habs_q : normalizedAbsoluteValue F (iwahoriRepMat ϖ τ k η).det =
        (Nat.card 𝓀[F] : ℚ≥0) ^ (-(∑ a : Fin m, k a)) := by
      rw [det_iwahoriRepMat, map_mul, map_mul, map_zpow₀,
        show normalizedAbsoluteValue F (((Equiv.Perm.sign τ : ℤ) : F)) = 1 by
          rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h1 | h1 <;> simp [h1],
        show normalizedAbsoluteValue F (∏ a : Fin m, ((η a : 𝒪[F]) : F)) = 1 by
          rw [map_prod]; exact Finset.prod_eq_one fun a _ ↦ normalizedAbsoluteValue_coe_unit (η a),
        show normalizedAbsoluteValue F (ϖ : F) = (Nat.card 𝓀[F] : ℚ≥0)⁻¹ by
          rw [TauCeti.normalizedAbsoluteValue_coe ϖ, hϖ]; simp,
        one_mul, one_mul, _root_.inv_zpow, ← _root_.zpow_neg]
    rw [habs_q, NNRat.cast_zpow, NNRat.cast_natCast, ← Real.rpow_intCast,
      ← Complex.cpow_mul_ofReal_nonneg (Nat.cast_nonneg _), mul_comm]; simp

/-- Exact evaluation of $f_t$ at $w_n u_+(S(\sigma, h, \varepsilon))$. -/
theorem siegelBasisFun_J_unip_iwahoriRepSym (h2u : IsUnit (2 : 𝒪[F])) {n : ℕ}
    (ω : Fˣ →* ℂˣ) (hω : ∀ x : Fˣ, ω x ^ 2 = 1) (s : ℂ) (t : Fin (n + 1)) {δ : 𝒪[F]ˣ}
    {ϖ : Fˣ} (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1)
    {σ : Equiv.Perm (Fin n)} {h : Fin n → ℤ} {ε : Fin n → 𝒪[F]ˣ}
    (h_idx : IsIwahoriRepIndex δ σ h ε) :
    (siegelBasisFun h2u n ω hω (s - ((n : ℂ) + 1) / 2) t : GLSymplectic (Fin n) F → ℂ)
        (weylRep F n ⟨n, Nat.lt_succ_self n⟩ *
          siegelUnipUpper (iwahoriRepMat ϖ σ h ε) (isSymm_iwahoriRepMat ϖ h_idx)) =
      if t.val = (Finset.univ.filter fun i : Fin n ↦ 0 ≤ h i).card then
        (ω (-1) : ℂ) ^ c2Neg σ h *
          (ω ϖ : ℂ) ^ (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ h i < 0), h i) *
          (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ h i < 0),
            (ω (Units.map (Subring.subtype 𝒪[F]).toMonoidHom (ε i)) : ℂ)) *
          (Nat.card 𝓀[F] : ℂ) ^
            (s * ((∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ h i < 0), h i : ℤ) : ℂ))
      else 0 := by
  classical
  have hidx := isIwahoriRepIndex_iff.mp h_idx; have hσi : ∀ i, σ (σ i) = i :=
    Equiv.Perm.ext_iff.mp hidx.1
  let I_pos := Finset.univ.filter fun i : Fin n ↦ 0 ≤ h i
  let I_neg := Finset.univ.filter fun i : Fin n ↦ h i < 0
  let t₀ := I_pos.card; let m := I_neg.card
  have hm_eq : m + t₀ = n := by
    have h1 := Finset.card_filter_add_card_filter_not (fun i : Fin n ↦ 0 ≤ h i) (s := Finset.univ)
    rw [show (Finset.univ.filter fun i : Fin n ↦ ¬0 ≤ h i) = I_neg from by ext; simp [I_neg],
      Finset.card_univ, Fintype.card_fin] at h1; change t₀ + m = n at h1; omega
  obtain ⟨ht₀_le, hmt⟩ : t₀ ≤ n ∧ n - t₀ = m := ⟨by omega, by omega⟩
  let ePos : Fin t₀ ≃ I_pos := (Fintype.equivFinOfCardEq (Fintype.card_coe I_pos)).symm
  let eNeg : Fin m ≃ I_neg := (Fintype.equivFinOfCardEq (Fintype.card_coe I_neg)).symm
  let p : Equiv.Perm (Fin n) :=
    { toFun := fun k ↦ if hk : k.1 < m then (eNeg ⟨k.1, hk⟩).1 else (ePos ⟨k.1 - m, by omega⟩).1
      invFun := fun i ↦ if hi : h i < 0 then
          ⟨(eNeg.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩).1,
            Nat.lt_of_lt_of_le
              (eNeg.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩).isLt (by omega)⟩
        else ⟨m + (ePos.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hi⟩⟩).1,
          by have := (ePos.symm ⟨i, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, not_lt.mp hi⟩⟩).isLt; omega⟩
      left_inv := fun k ↦ by
        by_cases hk : k.1 < m
        · simp [hk, (Finset.mem_filter.mp (eNeg ⟨k.1, hk⟩).2).2]
        · simp [hk, not_lt.mpr (Finset.mem_filter.mp (ePos ⟨k.1 - m, by omega⟩).2).2,
            Fin.ext_iff]; omega
      right_inv := fun i ↦ by
        by_cases hi : h i < 0
        · simp [hi, (eNeg.symm _).isLt]
        · have := (ePos.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hi⟩⟩).isLt
          simp [hi, show ¬ m + (ePos.symm _).1 < m by omega] }
  have hp_lt (k : Fin n) : h (p k) < 0 ↔ k.val < m := by
    by_cases hk : k.val < m <;>
      [simp [p, hk, (Finset.mem_filter.mp (eNeg _).2).2];
       simp [p, hk, not_lt.mpr (Finset.mem_filter.mp (ePos _).2).2]]
  let Up : GL (Fin n) 𝒪[F] := ⟨p.permMatrix 𝒪[F], p⁻¹.permMatrix 𝒪[F],
    by rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one],
    by rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]⟩
  let Y' := symCongr (Up.val.map (algebraMap 𝒪[F] F)) (iwahoriRepSym ϖ h_idx)
  let σ' : Equiv.Perm (Fin n) := p⁻¹ * σ * p
  let h' : Fin n → ℤ := fun k ↦ h (p k); let ε' : Fin n → 𝒪[F]ˣ := fun k ↦ ε (p k)
  have hσ'i : ∀ k, σ' (σ' k) = k := fun k ↦ by change p⁻¹ (σ (p (p⁻¹ (σ (p k))))) = k; simp [hσi]
  have h_idx' : IsIwahoriRepIndex δ σ' h' ε' := isIwahoriRepIndex_iff.mpr
    ⟨Equiv.ext hσ'i, fun k ↦ by simp [σ', h', hidx.2.1], fun k ↦ hidx.2.2.1 (p k),
      fun k hk ↦ hidx.2.2.2 (p k) fun heq ↦ hk (by change p⁻¹ (σ (p k)) = k; simp [heq])⟩
  have hY'eq : (Y' : Matrix (Fin n) (Fin n) F) = iwahoriRepMat ϖ σ' h' ε' := by
    have hp_map : Up.val.map (algebraMap 𝒪[F] F) = p.permMatrix F := by
      ext a b; change ((p.permMatrix 𝒪[F] a b : 𝒪[F]) : F) = p.permMatrix F a b
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]; split_ifs <;> simp
    ext i j; rw [coe_symCongr, hp_map, coe_iwahoriRepSym]
    simp only [Equiv.Perm.permMatrix, Matrix.mul_apply, PEquiv.toMatrix_apply,
      Matrix.transpose_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', iwahoriRepMat_apply]
    have hij : p i = σ (p j) ↔ i = σ' j := ⟨fun h1 ↦ by change i = p⁻¹ (σ (p j)); rw [← h1]; simp,
      fun h1 ↦ by rw [h1]; change p (p⁻¹ (σ (p j))) = _; simp⟩
    simp only [hij]; split_ifs with heq
    · dsimp only [h', ε']; rw [← hij.mpr heq]
    · rfl
  have hσ'_lt (k : Fin n) : (σ' k).val < m ↔ k.val < m := by
    rw [← hp_lt, ← hp_lt]
    exact iff_of_eq (congrArg (· < 0) ((isIwahoriRepIndex_iff.mp h_idx').2.1 k))
  let σ'' : Equiv.Perm (Fin n) :=
    { toFun := fun k ↦ if k.val < m then σ' k else k
      invFun := fun k ↦ if k.val < m then σ' k else k
      left_inv := fun k ↦ by by_cases hk : k.val < m <;> simp [hk, (hσ'_lt k).mpr, hσ'i]
      right_inv := fun k ↦ by by_cases hk : k.val < m <;> simp [hk, (hσ'_lt k).mpr, hσ'i] }
  let h'' : Fin n → ℤ := fun k ↦ if k.val < m then h' k else 0
  let ε'' : Fin n → 𝒪[F]ˣ := fun k ↦ if k.val < m then ε' k else 1
  have hσ''_lt (k : Fin n) : (σ'' k).val < m ↔ k.val < m := by
    by_cases hk : k.val < m <;> simp [σ'', hk, (hσ'_lt k).mpr]
  have h_idx'' : IsIwahoriRepIndex δ σ'' h'' ε'' := isIwahoriRepIndex_iff.mpr
    ⟨Equiv.ext fun k ↦ σ''.left_inv k,
     fun k ↦ by
       by_cases hk : k.val < m <;>
         simp [σ'', h'', hk, (hσ'_lt k).mpr, (isIwahoriRepIndex_iff.mp h_idx').2.1 k],
     fun k ↦ by
       by_cases hk : k.val < m <;> simp [ε'', hk, (isIwahoriRepIndex_iff.mp h_idx').2.2.1 k],
     fun k hk ↦ by by_cases hlt : k.val < m <;> simp_all [σ'', ε'',
       (isIwahoriRepIndex_iff.mp h_idx').2.2.2]⟩
  let A_val := iwahoriRepMat ϖ σ'' (fun k ↦ -h'' k) (fun k ↦ (ε'' k)⁻¹)
  let A_inv := iwahoriRepMat ϖ σ'' h'' ε''
  obtain ⟨hA1, hA2⟩ := iwahoriRepMat_mul_inv ϖ h_idx''
  let A_levi : GL (Fin n) F := ⟨A_val, A_inv, hA2, hA1⟩
  let P_neg : Matrix (Fin n) (Fin n) F := diagonal fun k ↦ if k.val < m then 1 else 0
  let P_pos : Matrix (Fin n) (Fin n) F := diagonal fun k ↦ if k.val < m then 0 else 1
  let Yneg_inv_n := P_neg * A_val; let Ypos_n := P_pos * (Y' : Matrix (Fin n) (Fin n) F)
  have hP_sum : P_neg + P_pos = 1 := by
    ext i j; simp only [P_neg, P_pos, Matrix.add_apply, diagonal_apply, Matrix.one_apply]
    split_ifs <;> simp
  have hP_mul1 : P_neg * P_pos = 0 := by
    ext i j; simp only [P_neg, P_pos, diagonal_mul_diagonal, diagonal_apply, Matrix.zero_apply]
    split_ifs <;> simp
  have hP_id1 : P_neg * P_neg = P_neg := by
    ext i j; simp only [P_neg, diagonal_mul_diagonal, diagonal_apply]; split_ifs <;> simp
  have hP_id2 : P_pos * P_pos = P_pos := by
    ext i j; simp only [P_pos, diagonal_mul_diagonal, diagonal_apply]; split_ifs <;> simp
  have hcomm_Av : P_neg * A_val = A_val * P_neg := diagLt_comm_iwahoriRepMat ϖ σ'' _ _ hσ''_lt
  have hcomm_Y' :
      P_neg * (Y' : Matrix (Fin n) (Fin n) F) = (Y' : Matrix (Fin n) (Fin n) F) * P_neg :=
    hY'eq ▸ diagLt_comm_iwahoriRepMat ϖ σ' h' ε' hσ'_lt
  have hPpos_Y' :
      P_pos * (Y' : Matrix (Fin n) (Fin n) F) = (Y' : Matrix (Fin n) (Fin n) F) * P_pos := by
    rw [eq_sub_of_add_eq' hP_sum, sub_mul, mul_sub, one_mul, mul_one, hcomm_Y']
  have hPpos_m (k' : Fin n → ℤ) (η' : Fin n → 𝒪[F]ˣ) (hk' : ∀ a, ¬a.val < m → k' a = 0)
      (hη' : ∀ a, ¬a.val < m → η' a = 1) : P_pos * iwahoriRepMat ϖ σ'' k' η' = P_pos := by
    ext i j; simp only [P_pos, diagonal_mul, diagonal_apply, iwahoriRepMat_apply]
    by_cases hi : i.val < m
    · simp [hi]
    · have hiff : i = σ'' j ↔ i = j := ⟨fun heq ↦ by
        have hj : ¬ j.val < m := fun hj ↦ hi (heq ▸ (hσ''_lt j).mpr hj)
        simpa [σ'', hj] using heq, fun heq ↦ by subst heq; simp [σ'', hi]⟩
      by_cases hij : i = j
      · subst hij; simp [hi, hiff, hk' i hi, hη' i hi]
      · simp [hi, hiff, hij]
  have hPpos_Av : P_pos * A_val = P_pos :=
    hPpos_m _ _ (fun a ha ↦ by simp [h'', ha]) (fun a ha ↦ by simp [ε'', ha])
  have hPpos_Ai : P_pos * A_inv = P_pos :=
    hPpos_m _ _ (fun a ha ↦ by simp [h'', ha]) (fun a ha ↦ by simp [ε'', ha])
  have hAv_Ppos : A_val * P_pos = P_pos := by
    rw [← Matrix.transpose_inj, Matrix.transpose_mul, diagonal_transpose,
      (isSymm_iwahoriRepMat ϖ (isIwahoriRepIndex_inv h_idx'')).eq]; exact hPpos_Av
  have hAi_Ppos : A_inv * P_pos = P_pos := by
    rw [← Matrix.transpose_inj, Matrix.transpose_mul, diagonal_transpose,
      (isSymm_iwahoriRepMat ϖ h_idx'').eq]; exact hPpos_Ai
  have hPneg_Ai : P_neg * A_inv = P_neg * (Y' : Matrix (Fin n) (Fin n) F) := by
    rw [hY'eq]; ext i j; simp only [P_neg, A_inv, diagonal_mul, iwahoriRepMat_apply]
    by_cases hi : i.val < m
    · have hiff : i = σ'' j ↔ i = σ' j := ⟨fun heq ↦ by
        have hj : j.val < m := (hσ''_lt j).mp (heq ▸ hi); simpa [σ'', hj] using heq,
        fun heq ↦ by have hj : j.val < m := (hσ'_lt j).mp (heq ▸ hi); simp [σ'', hj, heq]⟩
      simp [hi, hiff, h'', ε'']
    · simp [hi]
  have hAi_Pneg : A_inv * P_neg = P_neg * (Y' : Matrix (Fin n) (Fin n) F) := by
    rw [← Matrix.transpose_inj, Matrix.transpose_mul, diagonal_transpose,
      (isSymm_iwahoriRepMat ϖ h_idx'').eq, hPneg_Ai, Matrix.transpose_mul,
      (isSymm_coe Y').eq, diagonal_transpose, hcomm_Y']
  have hYneg_inv_symm : Yneg_inv_n.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul,
      (isSymm_iwahoriRepMat ϖ (isIwahoriRepIndex_inv h_idx'')).eq, diagonal_transpose, ← hcomm_Av]
  have hYpos_symm : Ypos_n.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, (isSymm_coe Y').eq, diagonal_transpose]
    exact hPpos_Y'.symm
  have hYneg_inv_ball (i j : Fin n) : Yneg_inv_n i j ∈ valuationBall F 1 := by
    simp only [Yneg_inv_n, P_neg, A_val, diagonal_mul, iwahoriRepMat_apply]
    by_cases hi : i.val < m
    · by_cases hσ : i = σ'' j
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h, ite_eq_left_iff.mpr fun h ↦ absurd hσ h,
          one_mul, coe_unit_mul_zpow_mem_valuationBall_iff hϖ]
        have := (hp_lt i).mpr hi
        dsimp only [h'', h']; rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h]; omega
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hσ, mul_zero]; exact zero_mem_valuationBall 1
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi, zero_mul]; exact zero_mem_valuationBall 1
  have hYpos_int (i j : Fin n) : Ypos_n i j ∈ 𝒪[F] := by
    simp only [Ypos_n, P_pos, hY'eq, diagonal_mul, iwahoriRepMat_apply]
    by_cases hi : i.val < m
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h, zero_mul]; exact zero_mem _
    · by_cases hσ : i = σ' j
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi, ite_eq_left_iff.mpr fun h ↦ absurd hσ h,
          one_mul]
        change ((ε' i : 𝒪[F]) : F) * (ϖ : F) ^ h' i ∈ (𝒪[F] : Set F)
        rw [← TauCeti.valuationBall_zero (K := F), coe_unit_mul_zpow_mem_valuationBall_iff hϖ]
        have hge := (hp_lt i).not.mpr hi; dsimp [h']; omega
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hσ, mul_zero]; exact zero_mem _
  let p_fac : siegelParabolic F n := ⟨siegelUnipUpper (-Yneg_inv_n) hYneg_inv_symm.neg *
    siegelLevi A_levi, (siegelParabolic F n).mul_mem (siegelUnipUpper_mem_siegelParabolic _ _)
      (siegelLevi_mem_siegelParabolic _)⟩
  let γ_elt := siegelUnipLower Yneg_inv_n hYneg_inv_symm * siegelUnipUpper Ypos_n hYpos_symm
  have hR0 : Yneg_inv_n * Ypos_n = 0 := by
    calc Yneg_inv_n * Ypos_n = A_val * (P_neg * P_pos) * (Y' : Matrix _ _ F) := by
          simp only [Yneg_inv_n, Ypos_n, hcomm_Av, Matrix.mul_assoc]
      _ = 0 := by rw [hP_mul1, Matrix.mul_zero, Matrix.zero_mul]
  have hγ_mem : γ_elt ∈ siegelParahoric F n := by
    rw [mem_siegelParahoric_iff, mem_maxCompactSp_iff]
    have hγ_coe : γ_elt.1.val = fromBlocks 1 Ypos_n Yneg_inv_n 1 := by
      simp [γ_elt, Subgroup.coe_mul, Units.val_mul, fromBlocks_multiply, hR0]
    refine ⟨fun x y ↦ ?_, fun r c ↦ ?_⟩
    · rw [hγ_coe]; rcases x with _ | r <;> rcases y with c | _
      · simp [Matrix.one_apply]; split_ifs <;> simp
      · simpa using hYpos_int _ _
      · change Yneg_inv_n r c ∈ (𝒪[F] : Set F)
        rw [← TauCeti.valuationBall_zero (K := F), TauCeti.mem_valuationBall_iff]
        exact (TauCeti.mem_valuationBall_iff.mp (hYneg_inv_ball r c)).imp_right fun h1 ↦
          (WithZero.exp_le_exp.mpr zero_le_one).trans h1
      · simp [Matrix.one_apply]; split_ifs <;> simp
    · have hball := TauCeti.image_maximalIdeal_pow_eq_valuationBall (K := F) 1
      rw [pow_one, Nat.cast_one] at hball; rw [hγ_coe, fromBlocks_apply₂₁, hball]
      exact hYneg_inv_ball r c
  let γ_fac : siegelParahoric F n := ⟨γ_elt, hγ_mem⟩
  have hchar : parahoricChar h2u ω hω γ_fac = 1 :=
    (parahoricChar_of_blockD_gl h2u ω hω γ_fac 1 fun r c ↦ by
      simp [γ_fac, γ_elt, Subgroup.coe_mul, Units.val_mul, fromBlocks_multiply, hR0,
        Matrix.one_apply]; split_ifs <;> simp).trans (by simp)
  have hdecomp : weylRep F n ⟨n, Nat.lt_succ_self n⟩ *
      siegelUnipUpper (Y' : Matrix (Fin n) (Fin n) F) (isSymm_coe Y') =
      p_fac.1 * weylRep F n ⟨t₀, Nat.lt_succ_of_le ht₀_le⟩ * γ_fac.1 := by
    have hAinvT : ((A_levi⁻¹).val)ᵀ = A_inv := (isSymm_iwahoriRepMat ϖ h_idx'').eq
    apply Subtype.ext; apply Units.ext; rw [Subgroup.coe_mul, Units.val_mul, coe_weylRep_last,
      coe_siegelUnipUpper, Matrix.J, fromBlocks_multiply, Subgroup.coe_mul, Subgroup.coe_mul,
      Units.val_mul, Units.val_mul]
    simp only [p_fac, γ_fac, γ_elt, Subgroup.coe_mul, Units.val_mul, coe_siegelUnipUpper,
      coe_siegelLevi, coe_weylRep, coe_siegelUnipLower, hAinvT, hmt, fromBlocks_multiply,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one, Matrix.one_mul,
      Matrix.neg_mul, Matrix.mul_neg, hR0, neg_zero]
    have hYAi : Yneg_inv_n * A_inv = P_neg := by
      change P_neg * A_val * A_inv = P_neg; rw [Matrix.mul_assoc, hA2, Matrix.mul_one]
    have h12 : -(A_val * P_pos) + -(Yneg_inv_n * A_inv * P_neg) = -1 := by
      rw [hAv_Ppos, hYAi, hP_id1, ← neg_add, add_comm, hP_sum]
    have h11 : A_val * P_neg + -(Yneg_inv_n * A_inv * P_pos) = Yneg_inv_n := by
      rw [hYAi, hP_mul1, neg_zero, add_zero, ← hcomm_Av]
    have hAi_comm : A_inv * P_neg = P_neg * A_inv := hAi_Pneg.trans hPneg_Ai.symm
    have h21 : A_inv * P_pos + A_inv * P_neg * Yneg_inv_n = 1 := by
      have hterm : A_inv * P_neg * Yneg_inv_n = P_neg := by
        calc A_inv * P_neg * (P_neg * A_val)
            = (P_neg * A_inv) * (P_neg * A_val) := by rw [hAi_comm]
          _ = P_neg * (A_inv * P_neg) * A_val := by simp only [Matrix.mul_assoc]
          _ = (P_neg * P_neg) * (A_inv * A_val) := by rw [hAi_comm]; simp only [Matrix.mul_assoc]
          _ = P_neg := by rw [hP_id1, hA1, Matrix.mul_one]
      rw [hAi_Ppos, hterm, add_comm, hP_sum]
    have h22 : A_inv * P_pos * Ypos_n + A_inv * P_neg = (Y' : Matrix (Fin n) (Fin n) F) := by
      rw [hAi_Ppos, hAi_Pneg, show P_pos * Ypos_n = Ypos_n from by
          dsimp [Ypos_n]; rw [← Matrix.mul_assoc, hP_id2],
        ← Matrix.add_mul, add_comm, hP_sum, one_mul]
    change fromBlocks (0 : Matrix _ _ F) (-1) 1 (Y' : Matrix _ _ F) =
      fromBlocks (A_val * P_neg + -(Yneg_inv_n * A_inv * P_pos) +
        (-(A_val * P_pos) + -(Yneg_inv_n * A_inv * P_neg)) * Yneg_inv_n)
        ((A_val * P_neg + -(Yneg_inv_n * A_inv * P_pos)) * Ypos_n +
          (-(A_val * P_pos) + -(Yneg_inv_n * A_inv * P_neg)))
        (A_inv * P_pos + A_inv * P_neg * Yneg_inv_n) (A_inv * P_pos * Ypos_n + A_inv * P_neg)
    rw [h11, h12, h21, h22, Matrix.neg_mul, Matrix.one_mul, add_neg_cancel, hR0, zero_add]
  rw [← siegelUnipUpper_iwahoriRepSym h_idx, ← parahoricSubspace_J_unip_symCongr
    (siegelBasisFun h2u n ω hω _ t).2 Up (iwahoriRepSym ϖ h_idx)]
  change (siegelBasisFun h2u n ω hω (s - ((n : ℂ) + 1) / 2) t : GLSymplectic (Fin n) F → ℂ)
    (weylRep F n ⟨n, Nat.lt_succ_self n⟩ * siegelUnipUpper (Y' : Matrix (Fin n) (Fin n) F) _) = _
  rw [hdecomp]; split_ifs with ht
  · rw [show (⟨t₀, Nat.lt_succ_of_le ht₀_le⟩ : Fin (n + 1)) = t from Fin.ext ht.symm,
      siegelBasisFun_apply_mul_weylRep_mul, hchar, Units.val_one]
    simp only [mul_one, sub_add_cancel]
    have hUL : (siegelUpperLeft p_fac).val = A_levi.val := by
      ext r c; simp [coe_siegelUpperLeft, p_fac, coe_siegelUnipUpper, coe_siegelLevi,
        Subgroup.coe_mul, Units.val_mul, fromBlocks_multiply]
    have hdet_ne : A_inv.det ≠ 0 := fun h0 ↦ zero_ne_one <| by
      have h1 := congrArg Matrix.det hA2
      rwa [Matrix.det_mul, show iwahoriRepMat ϖ σ'' h'' ε'' = A_inv from rfl, h0, mul_zero,
        det_one] at h1
    obtain ⟨hω_neg, habs_neg⟩ := omega_and_abs_iwahoriRepMat hϖ ω h_idx'' (fun k hk ↦ by
      by_cases hlt : k.val < m
      · simp only [h'', h', hlt, ↓reduceIte]; exact (hp_lt k).mpr hlt
      · exact absurd (by simp [σ'', hlt]) hk) s hdet_ne
    have hdet_eq : ((siegelUpperLeft p_fac)⁻¹.det : Fˣ) = Units.mk0 A_inv.det hdet_ne := by
      ext; rw [Matrix.GeneralLinearGroup.val_det_apply,
        show (siegelUpperLeft p_fac)⁻¹ = A_levi⁻¹ from congrArg Inv.inv (Units.ext hUL)]; rfl
    have hc2 : c2Neg σ'' h'' = c2Neg σ h := by
      rw [c2Neg_def, c2Neg_def]; congr 1
      refine Finset.card_bij (fun k _ ↦ p k) (fun k hk ↦ ?_) (fun _ _ _ _ h1 ↦ p.injective h1)
        fun i hi ↦ ?_
      · obtain ⟨_, hne, _⟩ := Finset.mem_filter.mp hk
        have hlt : k.val < m := by by_contra hge; exact hne (by simp [σ'', hge])
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun heq ↦ hne (by
          change (if k.val < m then p⁻¹ (σ (p k)) else k) = k; simp [hlt, heq]), (hp_lt k).mpr hlt⟩
      · obtain ⟨_, hne, hlti⟩ := Finset.mem_filter.mp hi
        have hlt : (p⁻¹ i).val < m := (hp_lt (p⁻¹ i)).mp (by simpa using hlti)
        refine ⟨p⁻¹ i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun heq ↦ hne ?_, by
          have hlt' : (p.symm i).val < m := hlt; simpa [h'', h', hlt'] using hlti⟩, by simp⟩
        change (if (p⁻¹ i).val < m then p⁻¹ (σ (p (p⁻¹ i))) else p⁻¹ i) = p⁻¹ i at heq
        simp only [hlt, ↓reduceIte] at heq; simpa using congrArg p heq
    have hsum_neg : ∑ k : Fin n, h'' k = ∑ i ∈ I_neg, h i := by
      rw [show ∑ k : Fin n, h'' k = ∑ k : Fin n, (if h (p k) < 0 then h (p k) else 0) from
        Finset.sum_congr rfl fun k _ ↦ by by_cases hk : k.val < m <;>
          simp [h'', h', hk, (hp_lt k).mpr, (hp_lt k).not.mpr],
        Fintype.sum_equiv p _ (fun i ↦ if h i < 0 then h i else 0) fun _ ↦ rfl]
      simp [I_neg, Finset.sum_filter]
    have hprod_neg : ∏ k : Fin n, (ω (Units.map (Subring.subtype 𝒪[F]).toMonoidHom
        (ε'' k)) : ℂ) = ∏ i ∈ I_neg, (ω (Units.map (Subring.subtype 𝒪[F]).toMonoidHom
          (ε i)) : ℂ) := by
      rw [show (∏ k : Fin n, (ω (Units.map (Subring.subtype 𝒪[F]).toMonoidHom (ε'' k)) : ℂ)) =
        ∏ k : Fin n, (if h (p k) < 0 then (ω (Units.map (Subring.subtype 𝒪[F]).toMonoidHom
          (ε (p k))) : ℂ) else 1) from Finset.prod_congr rfl fun k _ ↦ by
          by_cases hk : k.val < m <;> simp [ε'', ε', hk, (hp_lt k).mpr, (hp_lt k).not.mpr],
        Fintype.prod_equiv p _ (fun i ↦ if h i < 0 then
          (ω (Units.map (Subring.subtype 𝒪[F]).toMonoidHom (ε i)) : ℂ) else 1) fun _ ↦ rfl]
      simp [I_neg, Finset.prod_filter]
    have hω_sq : ∀ x : Fˣ, (ω x⁻¹ : ℂ) = (ω x : ℂ) := fun x ↦ by
      rw [map_inv, Units.val_inv_eq_inv_val]
      exact inv_eq_of_mul_eq_one_right (by simpa [sq] using congrArg Units.val (hω x))
    have habs_s : ((normalizedAbsoluteValue F ((siegelUpperLeft p_fac).det : F) : ℝ) : ℂ) ^ s =
        ((normalizedAbsoluteValue F A_inv.det : ℝ) : ℂ) ^ (-s) := by
      have hpos : (siegelUpperLeft p_fac).val.det = (A_inv.det)⁻¹ := by
        rw [← Matrix.GeneralLinearGroup.val_det_apply, show (siegelUpperLeft p_fac).det =
            ((siegelUpperLeft p_fac)⁻¹.det)⁻¹ by rw [map_inv, inv_inv], Units.val_inv_eq_inv_val,
          hdet_eq]; rfl
      change ((normalizedAbsoluteValue F ((siegelUpperLeft p_fac).val.det) : ℝ) : ℂ) ^ s = _
      rw [hpos, map_inv₀, NNRat.cast_inv, ← Real.rpow_neg_one, ← Complex.cpow_mul_ofReal_nonneg
        (NNRat.cast_nonneg _), Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul]
    rw [habs_s, show (siegelUpperLeft p_fac).det = ((siegelUpperLeft p_fac)⁻¹.det)⁻¹ by
      rw [map_inv, inv_inv], hω_sq, hdet_eq, hω_neg, hc2, hsum_neg, hprod_neg, habs_neg, hsum_neg]
  · have hnot : (⟨t₀, Nat.lt_succ_of_le ht₀_le⟩ : Fin (n + 1)) ≠ t :=
      fun h1 ↦ ht (congrArg Fin.val h1).symm
    have hmem := mem_parahoricSubspace_iff.mp
      (siegelBasisFun h2u n ω hω (s - ((n : ℂ) + 1) / 2) t).2
    rw [hmem.2 γ_fac _, (mem_inducedSpace_iff.mp hmem.1).2 p_fac _, siegelBasisFun_weylRep,
      ite_eq_right_iff.mpr fun h1 ↦ absurd h1.symm hnot, mul_zero, mul_zero]
end BasisEvaluation

section OrbitReduction
variable {F : Type*} [Field F] [ValuativeRel F]
/-- Combined admissibility and Gauss-sum non-vanishing condition on $(\sigma, h, \varepsilon)$. -/
def IsContribOrbitIndex (δ : 𝒪[F]ˣ) {n : ℕ} (t : Fin (n + 1)) (e : Fin n → ℤ)
    (σ : Equiv.Perm (Fin n)) (h : Fin n → ℤ) (ε : Fin n → 𝒪[F]ˣ) : Prop :=
  IsIwahoriRepIndex δ σ h ε ∧ (Finset.univ.filter fun i : Fin n ↦ 0 ≤ h i).card = t.val ∧
    ∀ i : Fin n, (σ i ≤ i → -e i - 1 ≤ h i) ∧ (i < σ i → -e i ≤ h i)
/-- Defining equivalence for `IsContribOrbitIndex`. -/
theorem isContribOrbitIndex_def (δ : 𝒪[F]ˣ) {n : ℕ} (t : Fin (n + 1)) (e : Fin n → ℤ)
    (σ : Equiv.Perm (Fin n)) (h : Fin n → ℤ) (ε : Fin n → 𝒪[F]ˣ) :
    IsContribOrbitIndex δ t e σ h ε ↔ IsIwahoriRepIndex δ σ h ε ∧
      (Finset.univ.filter fun i : Fin n ↦ 0 ≤ h i).card = t.val ∧
      ∀ i : Fin n, (σ i ≤ i → -e i - 1 ≤ h i) ∧ (i < σ i → -e i ≤ h i) := by rfl
/-- Characterization of `IsContribOrbitIndex`. -/
@[grind =]
theorem isContribOrbitIndex_iff {δ : 𝒪[F]ˣ} {n : ℕ} {t : Fin (n + 1)} {e : Fin n → ℤ}
    {σ : Equiv.Perm (Fin n)} {h : Fin n → ℤ} {ε : Fin n → 𝒪[F]ˣ} :
    IsContribOrbitIndex δ t e σ h ε ↔ IsIwahoriRepIndex δ σ h ε ∧
      (Finset.univ.filter fun i : Fin n ↦ 0 ≤ h i).card = t.val ∧
      ∀ i : Fin n, (σ i ≤ i → -e i - 1 ≤ h i) ∧ (i < σ i → -e i ≤ h i) := by rfl

section OrbitTerms
variable [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F]
/-- Single Iwahori-orbit contribution to the Siegel series $S_t(B, s)^\omega$. -/
noncomputable def orbitTerm (ϖ : Fˣ) (ψ : AddChar F ℂ) (ω : Fˣ →* ℂˣ) {n : ℕ}
    (B : symSubmodule F n) (σ : Equiv.Perm (Fin n)) (h : Fin n → ℤ) (ε : Fin n → 𝒪[F]ˣ)
    (s : ℂ) : ℂ :=
  (ω (-1) : ℂ) ^ c2Neg σ h * (ω ϖ : ℂ) ^ (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ h i < 0),
    h i) * (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ h i < 0),
      (ω (Units.map (Subring.subtype 𝒪[F]).toMonoidHom (ε i)) : ℂ)) *
    (Nat.card 𝓀[F] : ℂ) ^ (s * ((∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ h i < 0),
      h i : ℤ) : ℂ)) * (iwahoriGaussIntegral ψ (iwahoriRepMat ϖ σ h ε) (B : Matrix _ _ F) *
      @dite ℂ ((iwahoriRepMat ϖ σ h ε).IsSymm) (Classical.propDecidable _)
        (fun hS ↦ ((iwahoriLocalDensity F n (mkSym (iwahoriRepMat ϖ σ h ε) hS) : ℂ))⁻¹)
        (fun _ ↦ 0))
/-- Defining formula for `orbitTerm`. -/
theorem orbitTerm_def (ϖ : Fˣ) (ψ : AddChar F ℂ) (ω : Fˣ →* ℂˣ) {n : ℕ}
    (B : symSubmodule F n) (σ : Equiv.Perm (Fin n)) (h : Fin n → ℤ) (ε : Fin n → 𝒪[F]ˣ)
    (s : ℂ) : orbitTerm ϖ ψ ω B σ h ε s = (ω (-1) : ℂ) ^ c2Neg σ h * (ω ϖ : ℂ) ^
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ h i < 0), h i) * (∏ i ∈ Finset.univ.filter
        (fun i : Fin n ↦ h i < 0), (ω (Units.map (Subring.subtype 𝒪[F]).toMonoidHom
          (ε i)) : ℂ)) * (Nat.card 𝓀[F] : ℂ) ^ (s * ((∑ i ∈ Finset.univ.filter
        (fun i : Fin n ↦ h i < 0), h i : ℤ) : ℂ)) * (iwahoriGaussIntegral ψ
        (iwahoriRepMat ϖ σ h ε) (B : Matrix _ _ F) * @dite ℂ ((iwahoriRepMat ϖ σ h ε).IsSymm)
          (Classical.propDecidable _) (fun hS ↦ ((iwahoriLocalDensity F n
            (mkSym (iwahoriRepMat ϖ σ h ε) hS) : ℂ))⁻¹) (fun _ ↦ 0)) := by rfl
/-- For $h_i \le -1$, `orbitTerm` equals
$\omega(\det S) |\det S|_F^{-s} \mathscr{G}_{\Gamma_0}(S, B) / \alpha(\Gamma_0; S)$. -/
theorem orbitTerm_zero_eq {ϖ : Fˣ} (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1)
    (ψ : AddChar F ℂ) (ω : Fˣ →* ℂˣ) {n : ℕ} (B : symSubmodule F n) {δ : 𝒪[F]ˣ}
    {σ : Equiv.Perm (Fin n)} {h : Fin n → ℤ} {ε : Fin n → 𝒪[F]ˣ}
    (h_idx : IsIwahoriRepIndex δ σ h ε) (hh : ∀ i : Fin n, h i ≤ -1) (s : ℂ)
    (hdet : (iwahoriRepMat ϖ σ h ε).det ≠ 0) :
    orbitTerm ϖ ψ ω B σ h ε s = (ω (Units.mk0 (iwahoriRepMat ϖ σ h ε).det hdet) : ℂ) *
      ((normalizedAbsoluteValue F (iwahoriRepMat ϖ σ h ε).det : ℝ) : ℂ) ^ (-s) *
      (iwahoriGaussIntegral ψ (iwahoriRepMat ϖ σ h ε) (B : Matrix (Fin n) (Fin n) F) /
        (iwahoriLocalDensity F n (iwahoriRepSym ϖ h_idx) : ℂ)) := by
  classical
  obtain ⟨hω_det, habs_det⟩ := omega_and_abs_iwahoriRepMat hϖ ω h_idx
    (fun i _ ↦ by have := hh i; omega) s hdet
  have hneg : Finset.univ.filter (fun i : Fin n ↦ h i < 0) = Finset.univ := by
    ext i; simp [show h i < 0 by have := hh i; omega]
  rw [orbitTerm_def, hneg, hω_det, habs_det, div_eq_mul_inv]
  split_ifs with hS
  · rw [← iwahoriRepSym_def ϖ h_idx]
  · exact absurd (isSymm_iwahoriRepMat ϖ h_idx) hS
end OrbitTerms

/-- Countability of admissible Iwahori symmetric orbit indices $(\sigma, h, \varepsilon)$. -/
theorem countable_iwahoriRepIndex {n : ℕ} (δ : 𝒪[F]ˣ) :
    Countable {p : Equiv.Perm (Fin n) × (Fin n → ℤ) × (Fin n → 𝒪[F]ˣ) //
      IsIwahoriRepIndex δ p.1 p.2.1 p.2.2} := by
  classical
  let f : {p : Equiv.Perm (Fin n) × (Fin n → ℤ) × (Fin n → 𝒪[F]ˣ) //
      IsIwahoriRepIndex δ p.1 p.2.1 p.2.2} → Equiv.Perm (Fin n) × (Fin n → ℤ) × (Fin n → Bool) :=
    fun idx ↦ (idx.1.1, idx.1.2.1, fun i ↦ decide (idx.1.2.2 i = 1))
  refine Function.Injective.countable (f := f) fun a b hab ↦ Subtype.ext <| Prod.ext
    (congrArg (·.1) hab) (Prod.ext (congrArg (·.2.1) hab) (funext fun i ↦ ?_))
  have hbi := congrArg (fun x ↦ x.2.2 i) hab
  rcases (isIwahoriRepIndex_iff.mp a.2).2.2.1 i with ha1 | haδ <;>
    rcases (isIwahoriRepIndex_iff.mp b.2).2.2.1 i with hb1 | hbδ <;> try rw [ha1, hb1]
  · by_cases hδ1 : δ = 1 <;> [rw [ha1, hbδ, hδ1]; simp [f, ha1, hbδ, hδ1] at hbi]
  · by_cases hδ1 : δ = 1 <;> [rw [haδ, hb1, hδ1]; simp [f, haδ, hb1, hδ1] at hbi]
  · rw [haδ, hbδ]
/-- Explicit finite set of contributing orbit indices $(\sigma, h, \varepsilon)$ at $t = 0$. -/
noncomputable def contribZeroFinset (δ : 𝒪[F]ˣ) {n : ℕ} (e : Fin n → ℤ) :
    Finset (Equiv.Perm (Fin n) × (Fin n → ℤ) × (Fin n → 𝒪[F]ˣ)) :=
  @Finset.filter _ (fun p ↦ IsContribOrbitIndex δ ⟨0, Nat.zero_lt_succ n⟩ e p.1 p.2.1 p.2.2)
    (Classical.decPred _) (@Finset.image _ _ (Classical.decEq _)
      (fun q ↦ (q.1, q.2.1, fun i ↦ if q.2.2 i then (1 : 𝒪[F]ˣ) else δ))
      ((Finset.univ : Finset (Equiv.Perm (Fin n))) ×ˢ
        (Fintype.piFinset fun i : Fin n ↦ Finset.Icc (-e i - 1) (-1)) ×ˢ
        (Finset.univ : Finset (Fin n → Bool))))
/-- Membership characterization of `contribZeroFinset`. -/
@[simp, grind =]
theorem mem_contribZeroFinset_iff {δ : 𝒪[F]ˣ} {n : ℕ} {e : Fin n → ℤ}
    {p : Equiv.Perm (Fin n) × (Fin n → ℤ) × (Fin n → 𝒪[F]ˣ)} :
    p ∈ contribZeroFinset δ e ↔
      IsContribOrbitIndex δ ⟨0, Nat.zero_lt_succ n⟩ e p.1 p.2.1 p.2.2 := by
  classical
  simp only [contribZeroFinset, Finset.mem_filter, Finset.mem_image, Finset.mem_product,
    Finset.mem_univ, Fintype.mem_piFinset, Finset.mem_Icc, true_and, and_true,
    and_iff_right_iff_imp]; intro hp
  refine ⟨⟨p.1, p.2.1, fun i ↦ decide (p.2.2 i = 1)⟩, fun i ↦ ⟨?_, ?_⟩,
    Prod.ext rfl (Prod.ext rfl (funext fun i ↦ ?_))⟩
  · by_cases hσ : p.1 i ≤ i <;> [exact (hp.2.2 i).1 hσ; linarith [(hp.2.2 i).2 (lt_of_not_ge hσ)]]
  · dsimp only; by_contra hge
    have hpos : 0 < (Finset.univ.filter fun j : Fin n ↦ 0 ≤ p.2.1 j).card :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
    have hcard := hp.2.1; change _ = 0 at hcard; omega
  · rcases (isIwahoriRepIndex_iff.mp hp.1).2.2.1 i with h1 | hδ
    · simp [h1]
    · by_cases h1' : p.2.2 i = 1 <;> simp_all
/-- Finiteness of the contributing orbit index set for $t = 0$. -/
theorem finite_contribOrbitIndex_zero (δ : 𝒪[F]ˣ) {n : ℕ} (e : Fin n → ℤ) :
    {p : Equiv.Perm (Fin n) × (Fin n → ℤ) × (Fin n → 𝒪[F]ˣ) |
      IsContribOrbitIndex δ ⟨0, Nat.zero_lt_succ n⟩ e p.1 p.2.1 p.2.2}.Finite := by
  rw [show {p : Equiv.Perm (Fin n) × (Fin n → ℤ) × (Fin n → 𝒪[F]ˣ) |
      IsContribOrbitIndex δ ⟨0, Nat.zero_lt_succ n⟩ e p.1 p.2.1 p.2.2} =
      (contribZeroFinset δ e : Set _) from Set.ext fun _ ↦ mem_contribZeroFinset_iff.symm]
  exact (contribZeroFinset δ e).finite_toSet

section StabilizationAndMain
variable [TopologicalSpace F] [IsNonarchimedeanLocalField F]
private lemma exists_nonsquare_unit_local (h2u : IsUnit (2 : 𝒪[F])) :
    ∃ δ : 𝒪[F]ˣ, ¬ IsSquare δ := by
  have hc2 : ringChar 𝓀[F] ≠ 2 := fun h2 ↦ by
    have h0 : (2 : 𝓀[F]) = 0 := (CharP.cast_eq_zero_iff 𝓀[F] (ringChar 𝓀[F]) 2).2 (by simp [h2])
    rw [← map_ofNat (residue 𝒪[F]) 2] at h0; exact (h2u.map (residue 𝒪[F])).ne_zero h0
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare (F := 𝓀[F]) hc2
  obtain ⟨d, hd⟩ := IsLocalRing.residue_surjective a
  have hdu : IsUnit d := (IsLocalRing.residue_ne_zero_iff_isUnit d).mp fun h0 ↦
    ha ⟨0, by rw [← hd, h0, mul_zero]⟩
  exact ⟨hdu.unit, fun ⟨u, hu⟩ ↦ ha ⟨residue 𝒪[F] u, by
    rw [← hd, ← hdu.unit_spec, hu, Units.val_mul, map_mul]⟩⟩
private lemma iwahoriRepSym_mem_symLattice_iff {ϖ : Fˣ}
    (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1) {n : ℕ} {δ : 𝒪[F]ˣ}
    {σ : Equiv.Perm (Fin n)} {h : Fin n → ℤ} {ε : Fin n → 𝒪[F]ˣ}
    (h_idx : IsIwahoriRepIndex δ σ h ε) (k : ℤ) :
    iwahoriRepSym ϖ h_idx ∈ symLattice F n k ↔ ∀ i : Fin n, k ≤ h i := by
  rw [mem_symLattice_iff, mem_matrixLattice_iff]; refine ⟨fun hmem i ↦ ?_, fun hk i j ↦ ?_⟩
  · have hij := hmem i (σ⁻¹ i)
    rw [coe_iwahoriRepSym, iwahoriRepMat_apply, show σ (σ⁻¹ i) = (σ * σ⁻¹) i from rfl,
      mul_inv_cancel, Equiv.Perm.one_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at hij
    exact (coe_unit_mul_zpow_mem_valuationBall_iff hϖ (ε i) (h i) k).mp hij
  · simp only [coe_iwahoriRepSym, iwahoriRepMat_apply]; split_ifs
    · exact (coe_unit_mul_zpow_mem_valuationBall_iff hϖ (ε i) (h i) k).mpr (hk i)
    · exact zero_mem_valuationBall k
private lemma symLattice_inter_orbit_eq_or_empty {ϖ : Fˣ}
    (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1) {n : ℕ} {δ : 𝒪[F]ˣ}
    {σ : Equiv.Perm (Fin n)} {h : Fin n → ℤ} {ε : Fin n → 𝒪[F]ˣ}
    (h_idx : IsIwahoriRepIndex δ σ h ε) (k : ℤ) :
    (∀ i : Fin n, k ≤ h i) ∧ iwahoriOrbitSet F n (iwahoriRepSym ϖ h_idx) ∩ symLattice F n k =
        iwahoriOrbitSet F n (iwahoriRepSym ϖ h_idx) ∨
      (∃ i : Fin n, h i < k) ∧
        iwahoriOrbitSet F n (iwahoriRepSym ϖ h_idx) ∩ symLattice F n k = ∅ := by
  by_cases hk : ∀ i : Fin n, k ≤ h i
  · refine .inl ⟨hk, Set.inter_eq_left.mpr fun X hX ↦ ?_⟩
    obtain ⟨γ, _, rfl⟩ := mem_iwahoriOrbitSet_iff_exists_iwahoriSubgroup.mp hX
    rwa [symCongr_mem_symLattice_iff, iwahoriRepSym_mem_symLattice_iff hϖ h_idx]
  · push Not at hk; refine .inr ⟨hk, Set.eq_empty_iff_forall_notMem.mpr fun X hX ↦ ?_⟩
    obtain ⟨γ, _, rfl⟩ := mem_iwahoriOrbitSet_iff_exists_iwahoriSubgroup.mp hX.1; have h1 := hX.2
    rw [symCongr_mem_symLattice_iff, iwahoriRepSym_mem_symLattice_iff hϖ h_idx] at h1
    obtain ⟨i, hi⟩ := hk; exact not_le.mpr hi (h1 i)

variable [MeasurableSpace F] [BorelSpace F]
private lemma truncatedIntegral_hasSum_contrib (h2u : IsUnit (2 : 𝒪[F]))
    {δ : 𝒪[F]ˣ} (hδ : ¬ IsSquare δ) {ϖ : Fˣ} (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1)
    {n : ℕ} {ψ : AddChar F ℂ} (hψ0 : IsOrderZeroAddChar ψ) (ω : Fˣ →* ℂˣ)
    (hω : ∀ x : Fˣ, ω x ^ 2 = 1) (t : Fin (n + 1)) (α : Fin n → 𝒪[F]ˣ) (e : Fin n → ℤ)
    (s : ℂ) {N : ℕ} (hN : Finset.univ.sup (fun i : Fin n ↦ (e i + 1).natAbs) ≤ N) :
    let B : symSubmodule F n := symDiagonal fun i ↦ ((α i : 𝒪[F]) : F) * (ϖ : F) ^ (e i)
    HasSum (fun idx : {p : Equiv.Perm (Fin n) × (Fin n → ℤ) × (Fin n → 𝒪[F]ˣ) //
        IsContribOrbitIndex δ t e p.1 p.2.1 p.2.2} ↦
      orbitTerm ϖ ψ ω B idx.1.1 idx.1.2.1 idx.1.2.2 s)
      (siegelTruncatedIntegral ψ (siegelBasisFun h2u n ω hω (s - ((n : ℂ) + 1) / 2) t :
        GLSymplectic (Fin n) F → ℂ) B N) := by
  classical
  intro B
  let f := (siegelBasisFun h2u n ω hω (s - ((n : ℂ) + 1) / 2) t : GLSymplectic (Fin n) F → ℂ)
  have hf_mem := (siegelBasisFun h2u n ω hω (s - ((n : ℂ) + 1) / 2) t).2
  have hψs := (isOrderZeroAddChar_iff.mp hψ0).1
  let O : {p : Equiv.Perm (Fin n) × (Fin n → ℤ) × (Fin n → 𝒪[F]ˣ) //
        IsIwahoriRepIndex δ p.1 p.2.1 p.2.2} → Set (symSubmodule F n) :=
    fun idx ↦ iwahoriOrbitSet F n (iwahoriRepSym ϖ idx.2) ∩ symLattice F n (-(N : ℤ))
  have hU_eq : (⋃ idx, O idx) = symLattice F n (-(N : ℤ)) ∩ nondegSymSet F n := by
    rw [← Set.iUnion_inter, ← nondegSymSet_eq_iUnion_iwahoriOrbitSet h2u hδ hϖ n, Set.inter_comm]
  have hU_ae : (⋃ idx, O idx) =ᵐ[symAddHaar F n] symLattice F n (-(N : ℤ)) := by
    rw [hU_eq]; exact MeasureTheory.ae_eq_set.mpr ⟨by rw [Set.sdiff_eq_empty.mpr
      Set.inter_subset_left, measure_empty], measure_mono_null (t := (nondegSymSet F n)ᶜ)
      (fun X hX hc ↦ hX.2 ⟨hX.1, hc⟩) (symAddHaar_compl_nondegSymSet F n)⟩
  have : Countable {p : Equiv.Perm (Fin n) × (Fin n → ℤ) × (Fin n → 𝒪[F]ˣ) //
      IsIwahoriRepIndex δ p.1 p.2.1 p.2.2} := countable_iwahoriRepIndex δ
  have hsum := MeasureTheory.hasSum_integral_iUnion (f := siegelIntegrand ψ f B) (s := O)
    (fun idx ↦ ((isOpen_iwahoriOrbitSet h2u (iwahoriRepSym_mem_nondegSymSet ϖ idx.2)).inter
      (isOpen_symLattice F n (-(N : ℤ)))).measurableSet)
    (fun a b hab ↦ by
      rcases disjoint_or_eq_iwahoriOrbitSet (iwahoriRepSym ϖ a.2) (iwahoriRepSym ϖ b.2) with
        hd | heq
      · exact hd.mono Set.inter_subset_left Set.inter_subset_left
      · obtain ⟨h1, h2, h3⟩ := iwahoriRepIndex_unique_of_iwahoriOrbitSet_eq h2u hδ hϖ a.2 b.2 heq
        exact absurd (Subtype.ext (Prod.ext h1 (Prod.ext h2 h3))) hab)
    ((integrableOn_symLattice_siegelIntegrand hψs
      (mem_inducedSpace_iff.mp (mem_parahoricSubspace_iff.mp hf_mem).1).1 B N).mono_set
      (by rw [hU_eq]; exact Set.inter_subset_left))
  rw [MeasureTheory.setIntegral_congr_set hU_ae] at hsum
  let g_term : {p : Equiv.Perm (Fin n) × (Fin n → ℤ) × (Fin n → 𝒪[F]ˣ) //
      IsIwahoriRepIndex δ p.1 p.2.1 p.2.2} → ℂ := fun idx ↦
    if IsContribOrbitIndex δ t e idx.1.1 idx.1.2.1 idx.1.2.2 then
      orbitTerm ϖ ψ ω B idx.1.1 idx.1.2.1 idx.1.2.2 s else 0
  have hterm_eq : ∀ idx, g_term idx = ∫ X in O idx, siegelIntegrand ψ f B X ∂(symAddHaar F n) :=
    fun ⟨⟨σ, h, ε⟩, h_idx⟩ ↦ Eq.symm <| by
    rcases symLattice_inter_orbit_eq_or_empty hϖ h_idx (-(N : ℤ)) with ⟨_, heq⟩ | ⟨⟨i, hi⟩, hemp⟩
    · dsimp only [O]; rw [heq, setIntegral_iwahoriOrbitSet h2u (iwahoriRepSym_mem_nondegSymSet
        ϖ h_idx) (continuous_siegelIntegrand hψs hf_mem B).continuousOn]
      let c := f (weylRep F n ⟨n, Nat.lt_succ_self n⟩ *
        siegelUnipUpper (iwahoriRepMat ϖ σ h ε) (isSymm_iwahoriRepMat ϖ h_idx))
      have hfun : ∀ γ ∈ iwahoriSet F n,
          siegelIntegrand ψ f B (symCongr γ (iwahoriRepSym ϖ h_idx)) = c * ψ (-((B : Matrix
            (Fin n) (Fin n) F) * (γ * iwahoriRepMat ϖ σ h ε * γᵀ)).trace) := by
        intro γ hγ; obtain ⟨γ₀, _, rfl⟩ := mem_iwahoriSet_iff_exists_iwahoriSubgroup.mp hγ
        have h1 := parahoricSubspace_J_unip_symCongr hf_mem γ₀ (iwahoriRepSym ϖ h_idx)
        dsimp only [f] at h1 ⊢
        rw [siegelIntegrand_def, h1, siegelUnipUpper_iwahoriRepSym, coe_symCongr, coe_iwahoriRepSym]
      rw [setIntegral_congr_fun (isOpen_iwahoriSet F n).measurableSet hfun, integral_const_mul,
        iwahoriGaussIntegral_eq_setIntegral_congr]
      have hc_val := siegelBasisFun_J_unip_iwahoriRepSym h2u ω hω s t hϖ h_idx; dsimp only at hc_val
      by_cases hcon : IsContribOrbitIndex δ t e σ h ε
      · simp only [g_term, hcon, ↓reduceIte]
        change ((iwahoriLocalDensity F n (iwahoriRepSym ϖ h_idx) : ℂ)⁻¹) * (c * _) = _
        change c = _ at hc_val
        rw [hc_val, ite_eq_left_iff.mpr fun h0 ↦ absurd hcon.2.1.symm h0, orbitTerm_def]
        split_ifs with hS
        · rw [← iwahoriRepSym_def ϖ h_idx]; ring
        · exact absurd (isSymm_iwahoriRepMat ϖ h_idx) hS
      · simp only [g_term, hcon, ↓reduceIte]
        by_cases hcard : t.val = (Finset.univ.filter fun i : Fin n ↦ 0 ≤ h i).card
        · have hlt : ∃ i : Fin n, (σ i ≤ i ∧ h i < -e i - 1) ∨ (i < σ i ∧ h i < -e i) := by
            by_contra hall; push Not at hall; exact hcon ⟨h_idx, hcard.symm, hall⟩
          rw [show iwahoriGaussIntegral ψ (iwahoriRepMat ϖ σ h ε) (B : Matrix _ _ F) = 0 by
            dsimp only [B]; rw [coe_symDiagonal]
            exact iwahoriGaussIntegral_eq_zero_of_lt h2u hψ0 hϖ h_idx α e hlt, mul_zero, mul_zero]
        · rw [show c = 0 from hc_val.trans (ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hcard),
            zero_mul, mul_zero]
    · dsimp only [O]; rw [hemp, setIntegral_empty]; dsimp only at hi
      by_cases hcon : IsContribOrbitIndex δ t e σ h ε
      · exfalso; have hle : ((e i + 1).natAbs : ℤ) ≤ N :=
          Int.ofNat_le.mpr ((Finset.le_sup (Finset.mem_univ i)).trans hN)
        have h1 : -(N : ℤ) ≤ -e i - 1 := by linarith [Int.le_natAbs (a := e i + 1)]
        have h2 : -e i - 1 ≤ h i := if hσ : σ i ≤ i then (hcon.2.2 i).1 hσ
          else by linarith [(hcon.2.2 i).2 (lt_of_not_ge hσ)]
        omega
      · simp only [g_term, hcon, ↓reduceIte]
  have hsub := (hasSum_subtype_iff_of_support_subset (f := g_term)
    (s := {idx | IsContribOrbitIndex δ t e idx.1.1 idx.1.2.1 idx.1.2.2}) fun idx hidx ↦ by
      change g_term idx ≠ 0 at hidx; dsimp only [g_term] at hidx
      split_ifs at hidx with h <;> [exact h; exact absurd rfl hidx]).mpr (hsum.congr_fun hterm_eq)
  rw [siegelTruncatedIntegral_def]
  exact (Equiv.hasSum_iff ⟨fun q ↦ ⟨q.1.1, q.2⟩, fun p ↦ ⟨⟨p.1, p.2.1⟩, p.2⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩).mp <| hsub.congr_fun fun q ↦ by
    have hq : IsContribOrbitIndex δ t e q.1.1.1 q.1.1.2.1 q.1.1.2.2 := q.2
    change _ = g_term q.1; simp only [g_term, hq, ↓reduceIte]; rfl

/-- Stabilization of `siegelTruncatedIntegral` for $N \ge \sup_i |e_i + 1|$. -/
theorem siegelTruncatedIntegral_eq_of_le (h2u : IsUnit (2 : 𝒪[F])) {ϖ : Fˣ}
    (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1) {n : ℕ} {ψ : AddChar F ℂ}
    (hψ0 : IsOrderZeroAddChar ψ) (ω : Fˣ →* ℂˣ) (hω : ∀ x : Fˣ, ω x ^ 2 = 1)
    (t : Fin (n + 1)) (α : Fin n → 𝒪[F]ˣ) (e : Fin n → ℤ) (s : ℂ) {M N : ℕ}
    (hM : Finset.univ.sup (fun i : Fin n ↦ (e i + 1).natAbs) ≤ M) (hMN : M ≤ N) :
    let B : symSubmodule F n := symDiagonal fun i ↦ ((α i : 𝒪[F]) : F) * (ϖ : F) ^ (e i)
    siegelTruncatedIntegral ψ
      (siegelBasisFun h2u n ω hω (s - ((n : ℂ) + 1) / 2) t : GLSymplectic (Fin n) F → ℂ) B N =
    siegelTruncatedIntegral ψ
      (siegelBasisFun h2u n ω hω (s - ((n : ℂ) + 1) / 2) t : GLSymplectic (Fin n) F → ℂ) B M := by
  obtain ⟨δ, hδ⟩ := exists_nonsquare_unit_local h2u
  exact (truncatedIntegral_hasSum_contrib h2u hδ hϖ hψ0 ω hω t α e s (hM.trans hMN)).unique
    (truncatedIntegral_hasSum_contrib h2u hδ hϖ hψ0 ω hω t α e s hM)
/-- Convergence of the truncated Siegel integrals to their stabilized value as $N \to \infty$. -/
theorem tendsto_siegelTruncatedIntegral_atTop (h2u : IsUnit (2 : 𝒪[F])) {ϖ : Fˣ}
    (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1) {n : ℕ} {ψ : AddChar F ℂ}
    (hψ0 : IsOrderZeroAddChar ψ) (ω : Fˣ →* ℂˣ) (hω : ∀ x : Fˣ, ω x ^ 2 = 1)
    (t : Fin (n + 1)) (α : Fin n → 𝒪[F]ˣ) (e : Fin n → ℤ) (s : ℂ) :
    let N₀ := Finset.univ.sup fun i : Fin n ↦ (e i + 1).natAbs
    let B : symSubmodule F n := symDiagonal fun i ↦ ((α i : 𝒪[F]) : F) * (ϖ : F) ^ (e i)
    Filter.Tendsto (siegelTruncatedIntegral ψ
        (siegelBasisFun h2u n ω hω (s - ((n : ℂ) + 1) / 2) t : GLSymplectic (Fin n) F → ℂ) B)
      Filter.atTop (𝓝 (siegelTruncatedIntegral ψ
        (siegelBasisFun h2u n ω hω (s - ((n : ℂ) + 1) / 2) t : GLSymplectic (Fin n) F → ℂ)
        B N₀)) :=
  tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨_, fun _ hN ↦
    (siegelTruncatedIntegral_eq_of_le h2u hϖ hψ0 ω hω t α e s le_rfl hN).symm⟩)
/-- **Orbit decomposition for all $0 \le t \le n$** (Section 3.3, Theorem 3.5 `\label{main}`,
and Section 4; `On_the_calculation_of_the_ramified_Siegel_series_250901.tex:748-752`,
`925-939`). -/
theorem siegelSeries_hasSum (h2u : IsUnit (2 : 𝒪[F])) {δ : 𝒪[F]ˣ} (hδ : ¬ IsSquare δ)
    {ϖ : Fˣ} (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1) {n : ℕ} {ψ : AddChar F ℂ}
    (hψ0 : IsOrderZeroAddChar ψ) (ω : Fˣ →* ℂˣ) (hω : ∀ x : Fˣ, ω x ^ 2 = 1)
    (t : Fin (n + 1)) (α : Fin n → 𝒪[F]ˣ) (e : Fin n → ℤ) (s : ℂ) :
    let B : symSubmodule F n := symDiagonal fun i ↦ ((α i : 𝒪[F]) : F) * (ϖ : F) ^ (e i)
    HasSum (fun idx : {p : Equiv.Perm (Fin n) × (Fin n → ℤ) × (Fin n → 𝒪[F]ˣ) //
        IsContribOrbitIndex δ t e p.1 p.2.1 p.2.2} ↦
      orbitTerm ϖ ψ ω B idx.1.1 idx.1.2.1 idx.1.2.2 s) (siegelSeries h2u ψ ω hω t B s) := by
  intro B; rw [siegelSeries_def, siegelSeriesIntegral_def,
    (tendsto_siegelTruncatedIntegral_atTop h2u hϖ hψ0 ω hω t α e s).limUnder_eq]
  exact truncatedIntegral_hasSum_contrib h2u hδ hϖ hψ0 ω hω t α e s le_rfl
/-- **Theorem 3.5 (`\label{main}`,
`On_the_calculation_of_the_ramified_Siegel_series_250901.tex:748-754`)**: finite sum formula at
$t = 0$. -/
theorem siegelSeries_zero_eq_sum (h2u : IsUnit (2 : 𝒪[F])) {δ : 𝒪[F]ˣ} (hδ : ¬ IsSquare δ)
    {ϖ : Fˣ} (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1) {n : ℕ} {ψ : AddChar F ℂ}
    (hψ0 : IsOrderZeroAddChar ψ) (ω : Fˣ →* ℂˣ) (hω : ∀ x : Fˣ, ω x ^ 2 = 1)
    (α : Fin n → 𝒪[F]ˣ) (e : Fin n → ℤ) (s : ℂ) :
    let B : symSubmodule F n := symDiagonal fun i ↦ ((α i : 𝒪[F]) : F) * (ϖ : F) ^ (e i)
    siegelSeries h2u ψ ω hω ⟨0, Nat.zero_lt_succ n⟩ B s =
      ∑ p ∈ contribZeroFinset δ e, orbitTerm ϖ ψ ω B p.1 p.2.1 p.2.2 s := by
  intro B; let eF : {p // p ∈ contribZeroFinset δ e} ≃
      {p : Equiv.Perm (Fin n) × (Fin n → ℤ) × (Fin n → 𝒪[F]ˣ) //
        IsContribOrbitIndex δ ⟨0, Nat.zero_lt_succ n⟩ e p.1 p.2.1 p.2.2} :=
    ⟨fun p ↦ ⟨p.1, mem_contribZeroFinset_iff.mp p.2⟩,
      fun p ↦ ⟨p.1, mem_contribZeroFinset_iff.mpr p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact ((Equiv.hasSum_iff eF).mpr
    (siegelSeries_hasSum h2u hδ hϖ hψ0 ω hω ⟨0, Nat.zero_lt_succ n⟩ α e s)).unique
    (Finset.hasSum (contribZeroFinset δ e) fun p ↦ orbitTerm ϖ ψ ω B p.1 p.2.1 p.2.2 s)

/-- **Identity $S_n(B, s)^\omega = 1$** (Section 4.1,
`On_the_calculation_of_the_ramified_Siegel_series_250901.tex:1236-1239`) for integral $B$. -/
theorem siegelSeries_last_eq_one (h2u : IsUnit (2 : 𝒪[F])) {n : ℕ} {ψ : AddChar F ℂ}
    (hψ0 : IsOrderZeroAddChar ψ) (ω : Fˣ →* ℂˣ) (hω : ∀ x : Fˣ, ω x ^ 2 = 1)
    {B : symSubmodule F n} (hB : B ∈ symLattice F n 0) (s : ℂ) :
    siegelSeries h2u ψ ω hω ⟨n, Nat.lt_succ_self n⟩ B s = 1 := by
  obtain ⟨δ, hδ⟩ := exists_nonsquare_unit_local h2u
  obtain ⟨ϖ, hϖu⟩ := TauCeti.exists_isUniformizer (K := F)
  have hϖ := (TauCeti.isUniformizer_def ϖ).mp hϖu
  let f := (siegelBasisFun h2u n ω hω (s - ((n : ℂ) + 1) / 2) ⟨n, Nat.lt_succ_self n⟩ :
    GLSymplectic (Fin n) F → ℂ)
  have hf_mem := (siegelBasisFun h2u n ω hω (s - ((n : ℂ) + 1) / 2) ⟨n, Nat.lt_succ_self n⟩).2
  have htrunc (N : ℕ) : siegelTruncatedIntegral ψ f B N = 1 := by
    have hae_nd : ∀ᵐ X ∂((symAddHaar F n).restrict (symLattice F n (-(N : ℤ)))),
        X ∈ nondegSymSet F n := ae_iff.mpr (by
      rw [Measure.restrict_apply' (isOpen_symLattice F n (-(N : ℤ))).measurableSet]
      exact measure_mono_null Set.inter_subset_left (symAddHaar_compl_nondegSymSet F n))
    have hae : ∀ᵐ X ∂((symAddHaar F n).restrict (symLattice F n (-(N : ℤ)))),
        siegelIntegrand ψ f B X = (symLattice F n 0).indicator (fun _ ↦ (1 : ℂ)) X := by
      filter_upwards [hae_nd] with X hX_nd
      by_cases hX0 : X ∈ symLattice F n 0
      · have hu_mem : siegelUnipUpper (X : Matrix (Fin n) (Fin n) F) (isSymm_coe X) ∈
            siegelParahoric F n := by
          refine siegelParabolic_inf_maxCompactSp_le_siegelParahoric F n
            ⟨siegelUnipUpper_mem_siegelParabolic _ _, mem_maxCompactSp_iff.mpr fun x y ↦ ?_⟩
          rw [coe_siegelUnipUpper]; cases x <;> cases y <;>
            first | exact (symLattice_zero F n ▸ hX0) _ _ | exact zero_mem _ |
              (simp [Matrix.one_apply]; split_ifs <;> simp)
        let γ : siegelParahoric F n := ⟨_, hu_mem⟩
        have hchar : parahoricChar h2u ω hω γ = 1 :=
          (parahoricChar_of_blockD_gl h2u ω hω γ 1 fun r c ↦ by
            simp [γ, coe_siegelUnipUpper, Matrix.one_apply]; split_ifs <;> simp).trans (by simp)
        have hf1 : f (weylRep F n ⟨n, Nat.lt_succ_self n⟩ * γ.1) = 1 := by
          dsimp only [f]; rw [(mem_parahoricSubspace_iff.mp hf_mem).2 γ _, hchar, Units.val_one,
            one_mul]; exact (siegelBasisFun_weylRep h2u ω hω _ _ _).trans (by simp)
        have htr : -((B : Matrix (Fin n) (Fin n) F) * (X : Matrix (Fin n) (Fin n) F)).trace ∈
            (𝒪[F] : Set F) := by
          rw [SetLike.mem_coe, neg_mem_iff]; rw [symLattice_zero] at hB hX0
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
          exact Subring.sum_mem _ fun i _ ↦
            Subring.sum_mem _ fun k _ ↦ Subring.mul_mem _ (hB i k) (hX0 k i)
        simp only [siegelIntegrand_def, Set.indicator_of_mem hX0]
        change f (weylRep F n ⟨n, Nat.lt_succ_self n⟩ * γ.1) * _ = 1
        rw [hf1, (isOrderZeroAddChar_iff.mp hψ0).2.1 _ htr, mul_one]
      · obtain ⟨σ, h, ε, h_idx, horb⟩ := exists_iwahoriRepIndex h2u hδ hϖ hX_nd
        obtain ⟨γ, _, rfl⟩ := mem_iwahoriOrbitSet_iff_exists_iwahoriSubgroup.mp horb
        have hS0 : iwahoriRepSym ϖ h_idx ∉ symLattice F n 0 := fun hS ↦
          hX0 ((symCongr_mem_symLattice_iff γ 0 (iwahoriRepSym ϖ h_idx)).mpr hS)
        rw [iwahoriRepSym_mem_symLattice_iff hϖ h_idx] at hS0
        push Not at hS0; obtain ⟨i₀, hi₀⟩ := hS0
        have hlt : (Finset.univ.filter fun i : Fin n ↦ 0 ≤ h i).card < n :=
          (Finset.card_lt_card ⟨Finset.subset_univ _, fun hsub ↦ not_le.mpr hi₀
            (Finset.mem_filter.mp (hsub (Finset.mem_univ i₀))).2⟩).trans_eq (Finset.card_fin n)
        have hf0 : f (weylRep F n ⟨n, Nat.lt_succ_self n⟩ *
            siegelUnipUpper ((symCongr (γ.val.map (algebraMap 𝒪[F] F))
              (iwahoriRepSym ϖ h_idx) : symSubmodule F n) : Matrix (Fin n) (Fin n) F)
              (isSymm_coe _)) = 0 := by
          dsimp only [f]; rw [parahoricSubspace_J_unip_symCongr hf_mem γ (iwahoriRepSym ϖ h_idx),
            siegelUnipUpper_iwahoriRepSym]
          exact (siegelBasisFun_J_unip_iwahoriRepSym h2u ω hω s ⟨n, Nat.lt_succ_self n⟩ hϖ
            h_idx).trans (ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (Ne.symm (ne_of_lt hlt)))
        simp only [siegelIntegrand_def, Set.indicator_of_notMem hX0]
        change f _ * _ = 0; rw [hf0, zero_mul]
    have hsub : symLattice F n 0 ⊆ symLattice F n (-(N : ℤ)) := fun X hX ↦ by
      rw [mem_symLattice_iff, mem_matrixLattice_iff] at hX ⊢; intro i j
      exact TauCeti.mem_valuationBall_iff.mpr <| ((TauCeti.mem_valuationBall_iff.mp
        (hX i j)).imp_right fun h1 ↦ (WithZero.exp_le_exp.mpr (by omega)).trans h1)
    rw [siegelTruncatedIntegral_def, MeasureTheory.setIntegral_congr_ae
        (isOpen_symLattice F n (-(N : ℤ))).measurableSet ((ae_restrict_iff'
          (isOpen_symLattice F n (-(N : ℤ))).measurableSet).mp hae),
      MeasureTheory.setIntegral_indicator (isOpen_symLattice F n 0).measurableSet,
      Set.inter_eq_self_of_subset_right hsub, MeasureTheory.setIntegral_const,
      Measure.real, symAddHaar_zero]; simp
  rw [siegelSeries_def, siegelSeriesIntegral_def]
  exact (tendsto_const_nhds.congr fun N ↦ (htrunc N).symm).limUnder_eq
end StabilizationAndMain
end OrbitReduction
end Papers.arxiv_2302_04429
