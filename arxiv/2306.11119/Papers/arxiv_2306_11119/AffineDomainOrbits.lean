module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Cellarosi, Tariq Osman, "Bounds
   for smooth theta sums with rational parameters", arXiv:2306.11119v2,
   https://arxiv.org/abs/2306.11119v2, DOI: https://doi.org/10.1016/j.jnt.2024.10.002. Original
   paper copyright (c) 2023 Francesco Cellarosi, Tariq Osman, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_11119.Basic
public import PaperLib.NumberTheory.Modular.LevelTwoDomain
public import PaperLib.NumberTheory.ArithmeticFunction.JordanTotient
public import Mathlib.Topology.Instances.AddCircle.Defs

import PaperLib.NumberTheory.Harmonic.OddHarmonic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fundamental Domains, Cusp Decomposition, and Rational $\Gamma$-Orbits

This module formalizes the group-theoretic structure of
$\Gamma = \Gamma_\theta \ltimes \mathbb{Z}^{2k}$, its fundamental domain $\mathcal{F}_\Gamma$ in
Iwasawa coordinates, the two-cusp decomposition into $\mathcal{F}^{(\infty)}$ and
$\mathcal{F}^{(1)}$, the orbit-infimum functional $m_k(\alpha, \beta)$, the parity classification
and symmetries of rational $\Gamma_\theta$-orbits on the two-torus, and the Jordan-totient
enumeration of admissible rational parameter pairs from Cellarosi and Osman (`arXiv:2306.11119`).

## Main declarations

- `GammaTheta_eq_closure`, `mem_GammaGroup_iff`: generation of `ModularGroup.GammaTheta` by `S` and
  `T²` and semidirect-product description of `GammaGroup k`.
- `fundDomainGammaTheta`, `fundDomainGammaThetaClosed`, `fundDomainGamma`, `fundDomainGammaClosed`,
  `fundDomainGammaInterior`, `exists_gammaTheta_smul_mem_fundDomainGammaThetaClosed`,
  `exists_gamma_smul_mem_fundDomainGammaClosed`, `fundDomainGamma_unique`,
  `fundDomainGamma_interior_unique`.
- `fundDomainInfty`, `fundDomainOne`, `im_ge_half_of_mem_fundDomainInfty`, `rhoCuspOne`,
  `rhoCuspOne_mem_DeltaGroup`, `rhoCuspOne_vec_snd`, `im_rhoCuspOne_ge_half_of_mem_fundDomainOne`,
  `fundDomainInftyLiteral`, `fundDomainOneLiteral`, `fundDomainOneLiteral_eq_empty`,
  `one_add_eps_I_mem_fundDomainInftyLiteral`.
- `orbitGamma`, `mFun`, `mFunOne`, `mFun_ge_coord`, `orbitGammaThetaTorus`, `lineU`, `lineV`,
  `Uset`, `Vset`, `Uset_Vset_empty_iff`, `Uset_Vset_empty_iff_of_fract`, `mFunOne_symm`,
  `mFunOne_ge_inv_two_m`, `card_goodRationalPairs_eq_jordanTotient`, `jordanTotient_two_bounds`.

## Source correspondence

- `background_material-01.tex`: `\eqref{def-Gamma_theta}`,
  `\eqref{fund-dom-gamma}`, `\eqref{F-infty-def}`–`\eqref{F-one-def}`.
- `uniform-bounds-v1.tex`: `\label{corFinfty}`, `\label{corFone}`,
  `\eqref{g'_in_terms_of_rho.g}`.
- `key-ingredients.tex`: `\eqref{m-function}`.
- `study-of-the-orbits.tex`: `\label{set-K-classification}`,
  `\label{orbit-symmetries}`, proof of `\label{thm:main-theorem}`.
- `theta-function-bounds.tex`:
  `\label{abundance-of-pairs-with-same-bound}`.
-/

@[expose] public section

namespace Papers.arxiv_2306_11119

open Complex Real UpperHalfPlane Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups RealInnerProductSpace Topology

/-! ### Generation of $\Gamma_\theta$ and Semidirect Structure of $\Gamma$ -/

private lemma S_mem_closure_S_T_sq :
    ModularGroup.S ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T ^ (2 : ℤ)} :=
  Subgroup.subset_closure (Set.mem_insert ModularGroup.S _)

private lemma neg_one_mem_closure_S_T_sq :
    (-1 : SL(2, ℤ)) ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T ^ (2 : ℤ)} := by
  have hSS : ModularGroup.S * ModularGroup.S = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [ModularGroup.coe_S, Matrix.mul_apply, Fin.sum_univ_two]
  exact hSS ▸ mul_mem S_mem_closure_S_T_sq S_mem_closure_S_T_sq

private lemma T_two_mul_mem_closure_S_T_sq (q : ℤ) :
    ModularGroup.T ^ (2 * q) ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T ^ (2 : ℤ)} := by
  rw [_root_.zpow_mul]; exact zpow_mem (Subgroup.subset_closure (by simp)) q

private lemma mem_closure_S_T_sq_of_c_eq_zero {M : SL(2, ℤ)}
    (hM : M ∈ ModularGroup.GammaTheta) (hc : M 1 0 = 0) :
    M ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T ^ (2 : ℤ)} := by
  have hdet : M 0 0 * M 1 1 = 1 := by have hd := M.det_coe; rw [Matrix.det_fin_two, hc] at hd; omega
  have hunit {N : SL(2, ℤ)} (hN : N ∈ ModularGroup.GammaTheta)
      (hNc : N 1 0 = 0) (hNa : N 0 0 = 1) (hNd : N 1 1 = 1) :
      N ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T ^ (2 : ℤ)} := by
    have ⟨q, hq⟩ : 2 ∣ N 0 1 :=
      (ModularGroup.mem_GammaTheta_iff.mp hN).elim (fun ⟨ha, _⟩ ↦ by rw [hNa] at ha; omega) And.left
    have hEq : N = ModularGroup.T ^ (2 * q) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_T_zpow, hNa, hNc, hNd, hq]
    exact hEq ▸ T_two_mul_mem_closure_S_T_sq q
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdet with ⟨ha, hd⟩ | ⟨ha, hd⟩
  · exact hunit hM hc ha hd
  · simpa using mul_mem neg_one_mem_closure_S_T_sq (hunit
      (ModularGroup.neg_mem_GammaTheta_iff.mpr hM) (by simp [hc]) (by simp [ha]) (by simp [hd]))

private lemma natAbs_c_ne_natAbs_d_of_mem_GammaTheta {M : SL(2, ℤ)}
    (hM : M ∈ ModularGroup.GammaTheta) : (M 1 0).natAbs ≠ (M 1 1).natAbs := by
  intro heq
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    have hd := M.det_coe; rwa [Matrix.det_fin_two] at hd
  have habs : |M 1 0| = |M 1 1| := by
    simpa [Int.natCast_natAbs] using congrArg (Nat.cast (R := ℤ)) heq
  rcases ModularGroup.mem_GammaTheta_iff.mp hM with ⟨ha, hd⟩ | ⟨_, hc⟩
  · have hc2 : 2 ∣ M 1 0 :=
      (abs_eq_abs.mp habs).elim (fun h ↦ h ▸ hd) (fun h ↦ h ▸ dvd_neg.mpr hd)
    have h2 := dvd_sub (dvd_mul_of_dvd_left ha (M 1 1)) (dvd_mul_of_dvd_right hc2 (M 0 1))
    rw [hdet] at h2; omega
  · have hd2 : 2 ∣ M 1 1 :=
      (abs_eq_abs.mp habs.symm).elim (fun h ↦ h ▸ hc) (fun h ↦ h ▸ dvd_neg.mpr hc)
    have h2 := dvd_sub (dvd_mul_of_dvd_right hd2 (M 0 0)) (dvd_mul_of_dvd_right hc (M 0 1))
    rw [hdet] at h2; omega

private lemma exists_even_shift_natAbs_le (c d : ℤ) (hc : c ≠ 0) :
    ∃ q : ℤ, (d + 2 * q * c).natAbs ≤ c.natAbs := by
  let C : ℕ := c.natAbs
  have hC : 0 < C := Int.natAbs_pos.mpr hc
  let q₀ : ℕ := (d.natAbs + C) / (2 * C)
  let r₀ : ℕ := (d.natAbs + C) % (2 * C)
  have hdiv : 2 * C * q₀ + r₀ = d.natAbs + C := Nat.div_add_mod (d.natAbs + C) (2 * C)
  have hmod : r₀ < 2 * C := Nat.mod_lt (d.natAbs + C) (by omega)
  have hdivZ : 2 * (q₀ : ℤ) * (C : ℤ) + (r₀ : ℤ) = (d.natAbs : ℤ) + (C : ℤ) := by
    have : 2 * (C : ℤ) * (q₀ : ℤ) + (r₀ : ℤ) = (d.natAbs : ℤ) + (C : ℤ) := by exact_mod_cast hdiv
    linarith
  rcases Int.natAbs_eq c with hc_eq | hc_eq <;> rcases Int.natAbs_eq d with hd_eq | hd_eq
  · exact ⟨-(q₀ : ℤ), by have : d + 2 * (-(q₀ : ℤ)) * c = r₀ - C := by rw [hc_eq, hd_eq]; linarith
                         omega⟩
  · exact ⟨(q₀ : ℤ), by have : d + 2 * (q₀ : ℤ) * c = -(r₀ - C) := by rw [hc_eq, hd_eq]; linarith
                        omega⟩
  · exact ⟨(q₀ : ℤ), by have : d + 2 * (q₀ : ℤ) * c = r₀ - C := by rw [hc_eq, hd_eq]; linarith
                        omega⟩
  · exact ⟨-(q₀ : ℤ), by have : d + 2 * (-(q₀ : ℤ)) * c = -(r₀ - C) := by
                           rw [hc_eq, hd_eq]; linarith
                         omega⟩

private lemma mem_closure_S_T_sq_aux :
    ∀ n : ℕ, ∀ M : SL(2, ℤ), (M 1 0).natAbs + (M 1 1).natAbs ≤ n →
      M ∈ ModularGroup.GammaTheta →
      M ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T ^ (2 : ℤ)}
  | n, M, hle, hM => by
    by_cases hc : M 1 0 = 0
    · exact mem_closure_S_T_sq_of_c_eq_zero hM hc
    · by_cases hd : M 1 1 = 0
      · have hMS_c : (M * ModularGroup.S) 1 0 = 0 := by
          simp [ModularGroup.coe_S, Matrix.mul_apply, Fin.sum_univ_two, hd]
        simpa [mul_assoc] using mul_mem (mem_closure_S_T_sq_of_c_eq_zero
          (mul_mem hM ModularGroup.S_mem_GammaTheta) hMS_c) (inv_mem S_mem_closure_S_T_sq)
      · have hne := natAbs_c_ne_natAbs_d_of_mem_GammaTheta hM
        have step {N : SL(2, ℤ)} (hN : N ∈ ModularGroup.GammaTheta) (hNc : N 1 0 ≠ 0)
            (hlt : (N 1 0).natAbs < (N 1 1).natAbs)
            (hNle : (N 1 0).natAbs + (N 1 1).natAbs ≤ n) :
            N ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T ^ (2 : ℤ)} := by
          obtain ⟨q, hq⟩ := exists_even_shift_natAbs_le (N 1 0) (N 1 1) hNc
          let N' : SL(2, ℤ) := N * ModularGroup.T ^ (2 * q)
          have hN'10 : N' 1 0 = N 1 0 := by
            simp [N', ModularGroup.coe_T_zpow, Matrix.mul_apply, Fin.sum_univ_two]
          have hN'11 : N' 1 1 = N 1 1 + 2 * q * N 1 0 := by
            simp [N', ModularGroup.coe_T_zpow, Matrix.mul_apply, Fin.sum_univ_two]; ring
          have hTmem : ModularGroup.T ^ (2 * q) ∈ ModularGroup.GammaTheta := by
            rw [_root_.zpow_mul]; exact zpow_mem ModularGroup.T_sq_mem_GammaTheta q
          simpa [N', mul_assoc] using mul_mem (mem_closure_S_T_sq_aux (n - 1) N'
            (by rw [hN'10, hN'11]; omega) (mul_mem hN hTmem))
            (inv_mem (T_two_mul_mem_closure_S_T_sq q))
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact step hM hc hlt hle
        · let M₁ : SL(2, ℤ) := M * ModularGroup.S
          have hM₁10 : M₁ 1 0 = M 1 1 := by
            simp [M₁, ModularGroup.coe_S, Matrix.mul_apply, Fin.sum_univ_two]
          have hM₁11 : M₁ 1 1 = -M 1 0 := by
            simp [M₁, ModularGroup.coe_S, Matrix.mul_apply, Fin.sum_univ_two]
          simpa [M₁, mul_assoc] using mul_mem (step (mul_mem hM ModularGroup.S_mem_GammaTheta)
            (hM₁10 ▸ hd) (by rw [hM₁10, hM₁11, Int.natAbs_neg]; exact hgt)
            (by rw [hM₁10, hM₁11, Int.natAbs_neg]; omega)) (inv_mem S_mem_closure_S_T_sq)

/-- The theta subgroup `ModularGroup.GammaTheta` is generated by `S` and `T²`. -/
theorem GammaTheta_eq_closure :
    ModularGroup.GammaTheta = Subgroup.closure {ModularGroup.S, ModularGroup.T ^ (2 : ℤ)} := by
  refine le_antisymm
    (fun M hM ↦ mem_closure_S_T_sq_aux ((M 1 0).natAbs + (M 1 1).natAbs) M le_rfl hM) ?_
  rw [Subgroup.closure_le]
  rintro M (rfl | rfl)
  · exact ModularGroup.S_mem_GammaTheta
  · exact ModularGroup.T_sq_mem_GammaTheta

private lemma sl2ActVec_intVec {k : ℕ} (M : SL(2, ℤ)) (m n : Fin k → ℤ) :
    sl2ActVec (sl2IntToReal M) (intVec m, intVec n) =
      (intVec (fun i ↦ M 0 0 * m i + M 0 1 * n i),
       intVec (fun i ↦ M 1 0 * m i + M 1 1 * n i)) := by ext i <;> simp

private def gammaSemidirectSubgroup (k : ℕ) : Subgroup (AffineSL2 k) where
  carrier := {g | ∃ (M : SL(2, ℤ)) (m n : Fin k → ℤ),
    M ∈ ModularGroup.GammaTheta ∧ g = ⟨sl2IntToReal M, (intVec m, intVec n)⟩}
  one_mem' := ⟨1, 0, 0, one_mem _, AffineSL2.ext (by simp) (Prod.ext (by simp) (by simp))⟩
  mul_mem' := by
    rintro _ _ ⟨M₁, m₁, n₁, hM₁, rfl⟩ ⟨M₂, m₂, n₂, hM₂, rfl⟩
    exact ⟨M₁ * M₂, m₁ + fun i ↦ M₁ 0 0 * m₂ i + M₁ 0 1 * n₂ i,
      n₁ + fun i ↦ M₁ 1 0 * m₂ i + M₁ 1 1 * n₂ i, mul_mem hM₁ hM₂,
      AffineSL2.ext (by simp) (by simp [sl2ActVec_intVec, intVec_add])⟩
  inv_mem' := by
    rintro _ ⟨M, m, n, hM, rfl⟩
    refine ⟨M⁻¹, -(fun i ↦ M⁻¹ 0 0 * m i + M⁻¹ 0 1 * n i),
      -(fun i ↦ M⁻¹ 1 0 * m i + M⁻¹ 1 1 * n i), inv_mem hM, AffineSL2.ext (by simp) ?_⟩
    rw [AffineSL2.inv_vec, ← map_inv, sl2ActVec_intVec]; simp [intVec_neg]

private def embedSL2Int (k : ℕ) : SL(2, ℤ) →* AffineSL2 k where
  toFun M := ⟨sl2IntToReal M, 0⟩
  map_one' := by ext1 <;> simp
  map_mul' M N := by ext1 <;> simp

/-- Elements of `GammaGroup k` are precisely the pairs `(M; (m, n))` with
`M ∈ ModularGroup.GammaTheta` and `m, n ∈ ℤ^k`. -/
theorem mem_GammaGroup_iff {k : ℕ} (g : AffineSL2 k) :
    g ∈ GammaGroup k ↔ ∃ (M : SL(2, ℤ)) (m n : Fin k → ℤ),
      M ∈ ModularGroup.GammaTheta ∧ g = ⟨sl2IntToReal M, (intVec m, intVec n)⟩ := by
  suffices hEq : GammaGroup k = gammaSemidirectSubgroup k from SetLike.ext_iff.mp hEq g
  apply le_antisymm
  · rw [GammaGroup_def, Subgroup.closure_le]
    rintro x ((rfl | rfl) | ⟨⟨m, n⟩, rfl⟩)
    · exact ⟨ModularGroup.S, 0, 0, ModularGroup.S_mem_GammaTheta,
        by rw [rho1_def]; exact AffineSL2.ext rfl (Prod.ext (by simp) (by simp))⟩
    · exact ⟨ModularGroup.T ^ (2 : ℤ), 0, 0, ModularGroup.T_sq_mem_GammaTheta,
        by rw [gamma2_def]; exact AffineSL2.ext rfl (Prod.ext (by simp) (by simp))⟩
    · exact ⟨1, m, n, one_mem _, by dsimp only; rw [rhoInt_def]; exact AffineSL2.ext (by simp) rfl⟩
  · rintro x ⟨M, m, n, hM, rfl⟩
    have hMat_le : ModularGroup.GammaTheta ≤ (GammaGroup k).comap (embedSL2Int k) := by
      rw [GammaTheta_eq_closure, Subgroup.closure_le]
      rintro N (rfl | rfl)
      · change (⟨sl2IntToReal ModularGroup.S, 0⟩ : AffineSL2 k) ∈ GammaGroup k
        rw [← rho1_def]; exact rho1_mem_GammaGroup k
      · change (⟨sl2IntToReal (ModularGroup.T ^ (2 : ℤ)), 0⟩ : AffineSL2 k) ∈ GammaGroup k
        rw [← gamma2_def]; exact gamma2_mem_GammaGroup k
    have hdecomp : (⟨sl2IntToReal M, (intVec m, intVec n)⟩ : AffineSL2 k) =
        rhoInt m n * embedSL2Int k M := by rw [rhoInt_def]; ext1 <;> simp [embedSL2Int]
    exact hdecomp ▸ mul_mem (rhoInt_mem_GammaGroup m n) (hMat_le hM)

/-! ### Fundamental Domains for $\Gamma_\theta$ and $\Gamma$ -/

/-- The fundamental domain `{z ∈ ℍ | 1 < ‖z‖ ∧ 1 < ‖z - 2‖ ∧ 0 ≤ Re z < 2}` for `GammaTheta`
with strict circular-arc inequalities. -/
def fundDomainGammaTheta : Set ℍ :=
  {z | 1 < ‖(z : ℂ)‖ ∧ 1 < ‖(z : ℂ) - 2‖ ∧ 0 ≤ z.re ∧ z.re < 2}

@[simp] theorem mem_fundDomainGammaTheta_iff {z : ℍ} :
    z ∈ fundDomainGammaTheta ↔ 1 < ‖(z : ℂ)‖ ∧ 1 < ‖(z : ℂ) - 2‖ ∧ 0 ≤ z.re ∧ z.re < 2 := Iff.rfl

/-- Closure-side fundamental domain `{z ∈ ℍ | 1 ≤ ‖z‖ ∧ 1 ≤ ‖z - 2‖ ∧ 0 ≤ Re z < 2}` for
`GammaTheta`, including the lower circular boundary arcs so every `GammaTheta`-orbit meets it. -/
def fundDomainGammaThetaClosed : Set ℍ :=
  {z | 1 ≤ ‖(z : ℂ)‖ ∧ 1 ≤ ‖(z : ℂ) - 2‖ ∧ 0 ≤ z.re ∧ z.re < 2}

@[simp] theorem mem_fundDomainGammaThetaClosed_iff {z : ℍ} :
    z ∈ fundDomainGammaThetaClosed ↔
      1 ≤ ‖(z : ℂ)‖ ∧ 1 ≤ ‖(z : ℂ) - 2‖ ∧ 0 ≤ z.re ∧ z.re < 2 := Iff.rfl

/-- The fundamental domain `ℱ_Γ = ℱ_{Γ_θ} × [0, π) × [0, 1)^{2k}` for the action of `GammaGroup k`
on Iwasawa coordinates `ℍ × ℝ × (ℝ^k × ℝ^k)`. -/
def fundDomainGamma (k : ℕ) :
    Set (ℍ × ℝ × (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k))) :=
  {p | p.1 ∈ fundDomainGammaTheta ∧ 0 ≤ p.2.1 ∧ p.2.1 < Real.pi ∧
    (∀ i : Fin k, 0 ≤ p.2.2.1 i ∧ p.2.2.1 i < 1) ∧
    (∀ i : Fin k, 0 ≤ p.2.2.2 i ∧ p.2.2.2 i < 1)}

@[simp] theorem mem_fundDomainGamma_iff {k : ℕ}
    {p : ℍ × ℝ × (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k))} :
    p ∈ fundDomainGamma k ↔ p.1 ∈ fundDomainGammaTheta ∧ 0 ≤ p.2.1 ∧ p.2.1 < Real.pi ∧
      (∀ i : Fin k, 0 ≤ p.2.2.1 i ∧ p.2.2.1 i < 1) ∧
      (∀ i : Fin k, 0 ≤ p.2.2.2 i ∧ p.2.2.2 i < 1) := Iff.rfl

/-- The fundamental domain `ℱ_{Γ_θ}^{\mathrm{cl}} × [0, π) × [0, 1)^{2k}` including the circular
arcs `‖z‖ = 1` and `‖z - 2‖ = 1`, which meets every `GammaGroup k`-orbit modulo `2π` in angle. -/
def fundDomainGammaClosed (k : ℕ) :
    Set (ℍ × ℝ × (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k))) :=
  {p | p.1 ∈ fundDomainGammaThetaClosed ∧ 0 ≤ p.2.1 ∧ p.2.1 < Real.pi ∧
    (∀ i : Fin k, 0 ≤ p.2.2.1 i ∧ p.2.2.1 i < 1) ∧
    (∀ i : Fin k, 0 ≤ p.2.2.2 i ∧ p.2.2.2 i < 1)}

@[simp] theorem mem_fundDomainGammaClosed_iff {k : ℕ}
    {p : ℍ × ℝ × (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k))} :
    p ∈ fundDomainGammaClosed k ↔ p.1 ∈ fundDomainGammaThetaClosed ∧ 0 ≤ p.2.1 ∧ p.2.1 < Real.pi ∧
      (∀ i : Fin k, 0 ≤ p.2.2.1 i ∧ p.2.2.1 i < 1) ∧
      (∀ i : Fin k, 0 ≤ p.2.2.2 i ∧ p.2.2.2 i < 1) := Iff.rfl

/-- Hyperbolic-interior slice `{1 < ‖z‖ ∧ 1 < ‖z - 2‖ ∧ 0 < Re z < 2} × [0, π) × [0, 1)^{2k}` on
which `GammaGroup k` acts with trivial stabilizer. -/
def fundDomainGammaInterior (k : ℕ) :
    Set (ℍ × ℝ × (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k))) :=
  {p | (1 < ‖(p.1 : ℂ)‖ ∧ 1 < ‖(p.1 : ℂ) - 2‖ ∧ 0 < p.1.re ∧ p.1.re < 2) ∧
    0 ≤ p.2.1 ∧ p.2.1 < Real.pi ∧
    (∀ i : Fin k, 0 ≤ p.2.2.1 i ∧ p.2.2.1 i < 1) ∧
    (∀ i : Fin k, 0 ≤ p.2.2.2 i ∧ p.2.2.2 i < 1)}

@[simp] theorem mem_fundDomainGammaInterior_iff {k : ℕ}
    {p : ℍ × ℝ × (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k))} :
    p ∈ fundDomainGammaInterior k ↔
      (1 < ‖(p.1 : ℂ)‖ ∧ 1 < ‖(p.1 : ℂ) - 2‖ ∧ 0 < p.1.re ∧ p.1.re < 2) ∧
        0 ≤ p.2.1 ∧ p.2.1 < Real.pi ∧ (∀ i : Fin k, 0 ≤ p.2.2.1 i ∧ p.2.2.1 i < 1) ∧
        (∀ i : Fin k, 0 ≤ p.2.2.2 i ∧ p.2.2.2 i < 1) := Iff.rfl

private lemma sl2IntToReal_smul (M : SL(2, ℤ)) (z : ℍ) : (sl2IntToReal M) • z = M • z := by
  ext; simp [UpperHalfPlane.specialLinearGroup_apply]

private lemma one_le_norm_iff_one_le_normSq (w : ℂ) : 1 ≤ ‖w‖ ↔ 1 ≤ Complex.normSq w := by
  rw [Complex.normSq_eq_norm_sq]
  exact ⟨fun h ↦ by nlinarith [norm_nonneg w], fun h ↦ by nlinarith [norm_nonneg w]⟩

private lemma one_lt_norm_iff_one_lt_normSq (w : ℂ) : 1 < ‖w‖ ↔ 1 < Complex.normSq w := by
  rw [Complex.normSq_eq_norm_sq]
  exact ⟨fun h ↦ by nlinarith [norm_nonneg w], fun h ↦ by nlinarith [norm_nonneg w]⟩

private lemma normSq_sub_nat (z : ℍ) (n : ℝ) :
    Complex.normSq ((z : ℂ) - (n : ℂ)) = (z.re - n) ^ 2 + z.im ^ 2 := by
  rw [Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero,
    UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]; ring

/-- Every point `z ∈ ℍ` can be mapped into `fundDomainGammaThetaClosed` by an element of
`ModularGroup.GammaTheta`. -/
theorem exists_gammaTheta_smul_mem_fundDomainGammaThetaClosed (z : ℍ) :
    ∃ M ∈ ModularGroup.GammaTheta, (sl2IntToReal M) • z ∈ fundDomainGammaThetaClosed := by
  obtain ⟨γ, hγ, hw⟩ := ModularGroup.exists_smul_mem_fdThree z
  obtain ⟨hns, hre_lo, hre_hi⟩ := ModularGroup.mem_fdThree_iff'.mp hw
  rcases le_or_gt 0 (γ • z).re with hre0 | hre0
  · refine ⟨γ, hγ, ?_⟩
    rw [sl2IntToReal_smul, mem_fundDomainGammaThetaClosed_iff,
      one_le_norm_iff_one_le_normSq, one_le_norm_iff_one_le_normSq]
    refine ⟨hns, ?_, hre0, by linarith⟩
    have h2 : ((γ • z : ℍ) : ℂ) - 2 = ((γ • z : ℍ) : ℂ) - ((2 : ℝ) : ℂ) := by norm_num
    rw [h2, normSq_sub_nat]
    rw [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at hns; nlinarith
  · refine ⟨ModularGroup.T ^ (2 : ℤ) * γ, mul_mem ModularGroup.T_sq_mem_GammaTheta hγ, ?_⟩
    rw [sl2IntToReal_smul, mul_smul, mem_fundDomainGammaThetaClosed_iff,
      one_le_norm_iff_one_le_normSq, one_le_norm_iff_one_le_normSq]
    have hcoe : ((ModularGroup.T ^ (2 : ℤ) • (γ • z) : ℍ) : ℂ) = ((γ • z : ℍ) : ℂ) + 2 := by
      rw [ModularGroup.coe_T_zpow_smul_eq]; norm_num
    have hre : (ModularGroup.T ^ (2 : ℤ) • (γ • z)).re = (γ • z).re + 2 := by
      rw [ModularGroup.re_T_zpow_smul]; norm_num
    refine ⟨?_, ?_, by linarith, by linarith⟩
    · rw [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, hre]
      nlinarith [(ModularGroup.T ^ (2 : ℤ) • (γ • z)).im_pos]
    · rwa [hcoe, add_sub_cancel_right]

/-- Every point of `ℍ × ℝ × (ℝ^k × ℝ^k)` can be moved into `fundDomainGammaClosed k` by an element
of `GammaGroup k` up to an integer multiple of `2π` in the angle coordinate. -/
theorem exists_gamma_smul_mem_fundDomainGammaClosed {k : ℕ}
    (p : ℍ × ℝ × (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k))) :
    ∃ γ ∈ GammaGroup k, ∃ m : ℤ,
      ((affineAct γ p).1, (affineAct γ p).2.1 + m * (2 * Real.pi), (affineAct γ p).2.2) ∈
        fundDomainGammaClosed k := by
  obtain ⟨M₀, hM₀, hz₀⟩ := exists_gammaTheta_smul_mem_fundDomainGammaThetaClosed p.1
  have hM : ∃ M ∈ ModularGroup.GammaTheta, ∃ m : ℤ,
      (sl2IntToReal M) • p.1 ∈ fundDomainGammaThetaClosed ∧
        0 ≤ p.2.1 + Complex.arg (UpperHalfPlane.denom (sl2IntToReal M) p.1) + m * (2 * Real.pi) ∧
        p.2.1 + Complex.arg (UpperHalfPlane.denom (sl2IntToReal M) p.1) + m * (2 * Real.pi) <
          Real.pi := by
    let w : ℂ := UpperHalfPlane.denom (sl2IntToReal M₀) p.1
    let n₀ : ℤ := ⌊(p.2.1 + w.arg) / Real.pi⌋
    have hpi : 0 < Real.pi := Real.pi_pos
    have hlo : (n₀ : ℝ) * Real.pi ≤ p.2.1 + w.arg :=
      (le_div_iff₀ hpi).mp (Int.floor_le ((p.2.1 + w.arg) / Real.pi))
    have hhi : p.2.1 + w.arg < ((n₀ : ℝ) + 1) * Real.pi := by
      simpa [add_one_mul] using
        (div_lt_iff₀ hpi).mp (Int.lt_floor_add_one ((p.2.1 + w.arg) / Real.pi))
    rcases Int.even_or_odd n₀ with ⟨q, hq⟩ | ⟨q, hq⟩
    · have hqR : (n₀ : ℝ) = 2 * (q : ℝ) := by rw [hq]; push_cast; ring
      rw [hqR] at hlo hhi
      refine ⟨M₀, hM₀, -q, hz₀, ?_, ?_⟩
      · change 0 ≤ p.2.1 + w.arg + ((-q : ℤ) : ℝ) * (2 * Real.pi); push_cast; linarith
      · change p.2.1 + w.arg + ((-q : ℤ) : ℝ) * (2 * Real.pi) < Real.pi; push_cast; linarith
    · have hw_ne : w ≠ 0 := UpperHalfPlane.denom_ne_zero (toGL (sl2IntToReal M₀)) p.1
      have hden_neg : UpperHalfPlane.denom (sl2IntToReal (-M₀)) p.1 = -w := by
        change (((-M₀ : SL(2, ℤ)) 1 0 : ℝ) : ℂ) * (p.1 : ℂ) +
            (((-M₀ : SL(2, ℤ)) 1 1 : ℝ) : ℂ) =
          -(((M₀ 1 0 : ℝ) : ℂ) * (p.1 : ℂ) + ((M₀ 1 1 : ℝ) : ℂ))
        simp only [SpecialLinearGroup.coe_neg, Matrix.neg_apply, Int.cast_neg, Complex.ofReal_neg]
        ring
      have harg_angle : ((Complex.arg (-w) : ℝ) : Real.Angle) =
          ((Real.pi + w.arg : ℝ) : Real.Angle) := by
        have hm1 : (-1 : ℂ) ≠ 0 := by norm_num
        have hmul := Complex.arg_mul_coe_angle hm1 hw_ne
        rwa [neg_one_mul, Complex.arg_neg_one, ← Real.Angle.coe_add] at hmul
      obtain ⟨j, hj⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp harg_angle
      have hqR : (n₀ : ℝ) = 2 * (q : ℝ) + 1 := by rw [hq]; push_cast; ring
      rw [hqR] at hlo hhi
      refine ⟨-M₀, ModularGroup.neg_mem_GammaTheta_iff.mpr hM₀, -(q + 1) - j, ?_, ?_, ?_⟩
      · rwa [sl2IntToReal_smul, ModularGroup.SL_neg_smul, ← sl2IntToReal_smul]
      · rw [hden_neg]; push_cast; linarith
      · rw [hden_neg]; push_cast; linarith
  obtain ⟨M, hM_mem, m, hzM, hφ0, hφpi⟩ := hM
  let u := sl2ActVec (sl2IntToReal M) p.2.2
  refine ⟨⟨sl2IntToReal M, (intVec (fun i ↦ -⌊u.1 i⌋), intVec (fun i ↦ -⌊u.2 i⌋))⟩,
    (mem_GammaGroup_iff _).mpr ⟨M, _, _, hM_mem, rfl⟩, m, hzM, hφ0, hφpi, fun i ↦ ?_, fun i ↦ ?_⟩
  · change 0 ≤ ((-⌊u.1 i⌋ : ℤ) : ℝ) + u.1 i ∧ ((-⌊u.1 i⌋ : ℤ) : ℝ) + u.1 i < 1
    push_cast
    exact ⟨by linarith [Int.floor_le (u.1 i)], by linarith [Int.lt_floor_add_one (u.1 i)]⟩
  · change 0 ≤ ((-⌊u.2 i⌋ : ℤ) : ℝ) + u.2 i ∧ ((-⌊u.2 i⌋ : ℤ) : ℝ) + u.2 i < 1
    push_cast
    exact ⟨by linarith [Int.floor_le (u.2 i)], by linarith [Int.lt_floor_add_one (u.2 i)]⟩

private noncomputable def shiftToFdThree (w : ℍ) : SL(2, ℤ) :=
  if w.re ≤ 1 then 1 else ModularGroup.T ^ (-2 : ℤ)

private lemma shiftToFdThree_spec {w : ℍ}
    (hw : 1 < ‖(w : ℂ)‖ ∧ 1 < ‖(w : ℂ) - 2‖ ∧ 0 ≤ w.re ∧ w.re < 2) :
    shiftToFdThree w ∈ ModularGroup.GammaTheta ∧ shiftToFdThree w • w ∈ ModularGroup.fdThree ∧
      1 < Complex.normSq ((shiftToFdThree w • w : ℍ) : ℂ) ∧ -1 < (shiftToFdThree w • w).re ∧
      (0 ≤ (shiftToFdThree w • w).re ↔ w.re ≤ 1) := by
  obtain ⟨hn0, hn2, hre0, hre2⟩ := hw
  rw [one_lt_norm_iff_one_lt_normSq] at hn0 hn2
  by_cases hle : w.re ≤ 1
  · simp only [shiftToFdThree, hle, ↓reduceIte, one_smul, iff_true]
    exact ⟨one_mem _, ModularGroup.mem_fdThree_iff'.mpr ⟨hn0.le, by linarith, hle⟩,
      hn0, by linarith, hre0⟩
  · push Not at hle
    simp only [shiftToFdThree, not_le.mpr hle, ↓reduceIte, iff_false, not_le]
    have hmem : ModularGroup.T ^ (-2 : ℤ) ∈ ModularGroup.GammaTheta := by
      simpa [_root_.zpow_neg] using inv_mem ModularGroup.T_sq_mem_GammaTheta
    have hcoe : ((ModularGroup.T ^ (-2 : ℤ) • w : ℍ) : ℂ) = (w : ℂ) - 2 := by
      rw [ModularGroup.coe_T_zpow_smul_eq]; push_cast; ring
    have hre : (ModularGroup.T ^ (-2 : ℤ) • w).re = w.re - 2 := by
      rw [ModularGroup.re_T_zpow_smul]; push_cast; ring
    exact ⟨hmem, ModularGroup.mem_fdThree_iff'.mpr
      ⟨by rw [hcoe]; exact hn2.le, by linarith, by linarith⟩,
      by rwa [hcoe], by linarith, by linarith⟩

/-- Uniqueness of the `GammaGroup k`-representative on `fundDomainGamma k`: any element of
`GammaGroup k` mapping a point of `fundDomainGamma k` back into `fundDomainGamma k`
(modulo `2π` in the angle coordinate) is the identity. -/
theorem fundDomainGamma_unique {k : ℕ}
    {p : ℍ × ℝ × (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k))}
    {γ : AffineSL2 k} {m : ℤ}
    (hp : p ∈ fundDomainGamma k) (hγ : γ ∈ GammaGroup k)
    (hact : ((affineAct γ p).1, (affineAct γ p).2.1 + m * (2 * Real.pi),
      (affineAct γ p).2.2) ∈ fundDomainGamma k) : γ = 1 := by
  obtain ⟨M, m₁, n₁, hM, rfl⟩ := (mem_GammaGroup_iff γ).mp hγ
  obtain ⟨hz, hφ0, hφpi, hξ1, hξ2⟩ := mem_fundDomainGamma_iff.mp hp
  obtain ⟨hz', hφ0', hφpi', hξ1', hξ2'⟩ := mem_fundDomainGamma_iff.mp hact
  rw [mem_fundDomainGammaTheta_iff] at hz hz'
  simp only [affineAct_fst, sl2IntToReal_smul] at hz'
  obtain ⟨hA₁_mem, hz₀_fd, hz₀_ns, hz₀_re, hz₀_sign⟩ := shiftToFdThree_spec hz
  obtain ⟨hA₂_mem, hz₀'_fd, _, hz₀'_re, hz₀'_sign⟩ := shiftToFdThree_spec hz'
  let A₁ := shiftToFdThree p.1; let A₂ := shiftToFdThree (M • p.1)
  let M' : SL(2, ℤ) := A₂ * M * A₁⁻¹
  have hM'_mem : M' ∈ ModularGroup.GammaTheta := mul_mem (mul_mem hA₂_mem hM) (inv_mem hA₁_mem)
  have hM'_smul : M' • (A₁ • p.1) = A₂ • (M • p.1) := by simp [M', mul_smul]
  have hM'_pm : M' = 1 ∨ M' = -1 := by
    rcases ModularGroup.cases_of_mem_fdThree_smul_mem_fdThree hM'_mem hz₀_fd
        (hM'_smul ▸ hz₀'_fd) with h1 | ⟨_, hre⟩ | ⟨hT, hre⟩ | ⟨_, hns⟩
    · exact h1
    · linarith
    · exfalso
      have hsmul : ModularGroup.T ^ (-2 : ℤ) • (A₁ • p.1) = A₂ • (M • p.1) :=
        hT.elim (fun e ↦ e ▸ hM'_smul) (fun e ↦ by simpa [e] using hM'_smul)
      have hre' : (A₂ • (M • p.1)).re = (A₁ • p.1).re - 2 := by
        rw [← hsmul, ModularGroup.re_T_zpow_smul]; push_cast; ring
      linarith
    · linarith
  have hz₀_eq : A₁ • p.1 = A₂ • (M • p.1) :=
    hM'_pm.elim (fun e ↦ by simpa [e] using hM'_smul) (fun e ↦ by simpa [e] using hM'_smul)
  have hA_eq : A₁ = A₂ := if_congr (by rw [← hz₀_sign, hz₀_eq, hz₀'_sign]) rfl rfl
  have hM_pm : M = 1 ∨ M = -1 := by
    change A₂ * M * A₁⁻¹ = 1 ∨ A₂ * M * A₁⁻¹ = -1 at hM'_pm
    rw [← hA_eq] at hM'_pm
    exact hM'_pm.imp (fun h1 ↦ by calc M = A₁⁻¹ * (A₁ * M * A₁⁻¹) * A₁ := by group
                                       _ = 1 := by rw [h1]; group)
      (fun h1 ↦ by calc M = A₁⁻¹ * (A₁ * M * A₁⁻¹) * A₁ := by group
                        _ = -1 := by rw [h1]; simp)
  have hM1 : M = 1 := by
    rcases hM_pm with rfl | rfl
    · rfl
    · exfalso
      have hden : UpperHalfPlane.denom (sl2IntToReal (-1)) p.1 = (-1 : ℂ) := by
        change (((-1 : SL(2, ℤ)) 1 0 : ℝ) : ℂ) * (p.1 : ℂ) +
          (((-1 : SL(2, ℤ)) 1 1 : ℝ) : ℂ) = -1; simp
      simp only [affineAct_angle, hden, Complex.arg_neg_one] at hφ0' hφpi'
      have hm1 : -1 < m := by
        exact_mod_cast lt_of_mul_lt_mul_right
          (by linarith : (-1 : ℝ) * (2 * Real.pi) < (m : ℝ) * (2 * Real.pi)) (by positivity)
      have hm2 : m < 0 := by
        exact_mod_cast lt_of_mul_lt_mul_right
          (by linarith : (m : ℝ) * (2 * Real.pi) < (0 : ℝ) * (2 * Real.pi)) (by positivity)
      omega
  subst hM1
  simp only [affineAct_vec, map_one, sl2ActVec_one] at hξ1' hξ2'
  have hzero_vec (v : Fin k → ℤ) (w : EuclideanSpace ℝ (Fin k))
      (hw : ∀ i, 0 ≤ w i ∧ w i < 1) (hvw : ∀ i, 0 ≤ (intVec v + w) i ∧ (intVec v + w) i < 1) :
      v = 0 := by
    ext i; obtain ⟨h0, h1⟩ := hw i; obtain ⟨h0', h1'⟩ := hvw i
    simp only [PiLp.add_apply, intVec_apply] at h0' h1'
    have haZ : -1 < v i := by exact_mod_cast (by linarith : (-1 : ℝ) < (v i : ℝ))
    have hbZ : v i < 1 := by exact_mod_cast (by linarith : (v i : ℝ) < (1 : ℝ))
    change v i = 0; omega
  rw [hzero_vec m₁ p.2.2.1 hξ1 hξ1', hzero_vec n₁ p.2.2.2 hξ2 hξ2']
  exact AffineSL2.ext (by simp) (Prod.ext (by simp) (by simp))

/-- Uniqueness of the `GammaGroup k`-representative on `fundDomainGammaInterior k`: any element of
`GammaGroup k` mapping an interior point back into `fundDomainGammaInterior k` (modulo `2π` in
the angle coordinate) is the identity. -/
theorem fundDomainGamma_interior_unique {k : ℕ}
    {p : ℍ × ℝ × (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k))}
    {γ : AffineSL2 k} {m : ℤ}
    (hp : p ∈ fundDomainGammaInterior k) (hγ : γ ∈ GammaGroup k)
    (hact : ((affineAct γ p).1, (affineAct γ p).2.1 + m * (2 * Real.pi),
      (affineAct γ p).2.2) ∈ fundDomainGammaInterior k) : γ = 1 :=
  fundDomainGamma_unique
    ⟨⟨hp.1.1, hp.1.2.1, hp.1.2.2.1.le, hp.1.2.2.2⟩, hp.2⟩ hγ
    ⟨⟨hact.1.1, hact.1.2.1, hact.1.2.2.1.le, hact.1.2.2.2⟩, hact.2⟩

/-! ### Cusp Decomposition into $\mathcal{F}^{(\infty)}$ and $\mathcal{F}^{(1)}$ -/

/-- The cusp-at-infinity region `{p ∈ fundDomainGammaClosed k | 1 ≤ ‖p.1 - 1‖}`. -/
def fundDomainInfty (k : ℕ) :
    Set (ℍ × ℝ × (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k))) :=
  {p ∈ fundDomainGammaClosed k | 1 ≤ ‖(p.1 : ℂ) - 1‖}

@[simp] theorem mem_fundDomainInfty_iff {k : ℕ}
    {p : ℍ × ℝ × (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k))} :
    p ∈ fundDomainInfty k ↔ p ∈ fundDomainGammaClosed k ∧ 1 ≤ ‖(p.1 : ℂ) - 1‖ := Iff.rfl

/-- The cusp-at-one region `{p ∈ fundDomainGammaClosed k | ‖p.1 - 1‖ < 1}`. -/
def fundDomainOne (k : ℕ) :
    Set (ℍ × ℝ × (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k))) :=
  {p ∈ fundDomainGammaClosed k | ‖(p.1 : ℂ) - 1‖ < 1}

@[simp] theorem mem_fundDomainOne_iff {k : ℕ}
    {p : ℍ × ℝ × (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k))} :
    p ∈ fundDomainOne k ↔ p ∈ fundDomainGammaClosed k ∧ ‖(p.1 : ℂ) - 1‖ < 1 := Iff.rfl

/-- `fundDomainGammaClosed k` decomposes into `fundDomainInfty k` and `fundDomainOne k`. -/
theorem fundDomainGammaClosed_eq_union (k : ℕ) :
    fundDomainGammaClosed k = fundDomainInfty k ∪ fundDomainOne k := by
  ext p; simp only [Set.mem_union, mem_fundDomainInfty_iff, mem_fundDomainOne_iff]
  exact ⟨fun hp ↦ (le_or_gt 1 ‖(p.1 : ℂ) - 1‖).elim (fun h ↦ .inl ⟨hp, h⟩) (fun h ↦ .inr ⟨hp, h⟩),
    fun h ↦ h.elim And.left And.left⟩

/-- Every point in `fundDomainInfty k` has imaginary part at least `1 / 2`. -/
theorem im_ge_half_of_mem_fundDomainInfty {k : ℕ}
    {p : ℍ × ℝ × (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k))}
    (hp : p ∈ fundDomainInfty k) : (1 / 2 : ℝ) ≤ p.1.im := by
  obtain ⟨⟨⟨hz0, hz2, hre0, hre2⟩, _⟩, hz1⟩ := hp
  rw [one_le_norm_iff_one_le_normSq] at hz0 hz1 hz2
  have hc1 : ((p.1 : ℂ) - 1) = (p.1 : ℂ) - ((1 : ℝ) : ℂ) := by norm_num
  have hc2 : ((p.1 : ℂ) - 2) = (p.1 : ℂ) - ((2 : ℝ) : ℂ) := by norm_num
  rw [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at hz0
  rw [hc1, normSq_sub_nat] at hz1; rw [hc2, normSq_sub_nat] at hz2
  have hsq : (1 / 4 : ℝ) ≤ p.1.im ^ 2 := by
    rcases le_or_gt p.1.re (1 / 2) with h1 | h1
    · nlinarith
    · rcases le_or_gt p.1.re (3 / 2) with h2 | h2 <;> nlinarith
  nlinarith [p.1.im_pos]

/-- The cusp-switching element `ρ = ρ₁⁻¹ ρ₂⁻¹ = ([[0, 1], [-1, 1]]; (0, s))` in `AffineSL2 k`
sending the cusp at `1` to `i∞`. -/
noncomputable def rhoCuspOne (k : ℕ) : AffineSL2 k := (rho1 k)⁻¹ * (rho2 k)⁻¹

theorem rhoCuspOne_def (k : ℕ) : rhoCuspOne k = (rho1 k)⁻¹ * (rho2 k)⁻¹ := rfl

/-- `rhoCuspOne k` belongs to the full theta invariance lattice `DeltaGroup k`. -/
theorem rhoCuspOne_mem_DeltaGroup (k : ℕ) : rhoCuspOne k ∈ DeltaGroup k :=
  mul_mem (inv_mem (rho1_mem_DeltaGroup k)) (inv_mem (rho2_mem_DeltaGroup k))

private lemma rhoCuspOne_mat_eq (k : ℕ) :
    (rhoCuspOne k).mat = sl2IntToReal (ModularGroup.S⁻¹ * ModularGroup.T⁻¹) := by
  rw [rhoCuspOne_def, AffineSL2.mul_mat, AffineSL2.inv_mat, AffineSL2.inv_mat, rho1_def, rho2_def]
  dsimp only; rw [← map_inv, ← map_inv, ← map_mul]

private lemma rhoCuspOne_mat_apply (k : ℕ) (i j : Fin 2) :
    (rhoCuspOne k).mat i j =
      match i, j with | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => -1 | 1, 1 => 1 := by
  rw [rhoCuspOne_mat_eq, sl2IntToReal_apply]
  fin_cases i <;> fin_cases j <;> simp [ModularGroup.S_inv, ModularGroup.coe_S]

private lemma rhoCuspOne_vec_eq (k : ℕ) : (rhoCuspOne k).vec = (0, halfVec k) := by
  rw [rhoCuspOne_def, AffineSL2.mul_vec, AffineSL2.inv_mat, AffineSL2.inv_vec, AffineSL2.inv_vec,
    rho1_def, rho2_def]; dsimp only
  rw [sl2ActVec_zero, neg_zero, zero_add, ← map_inv, ← map_inv, sl2ActVec_neg, ← sl2ActVec_mul,
    ← map_mul]; ext i <;> simp [ModularGroup.S_inv, ModularGroup.coe_S]

/-- Action of `rhoCuspOne k` on the second vector coordinate:
`(ρ · (z, φ; ξ₁, ξ₂)).2.2.2 = ξ₂ - ξ₁ + s`. -/
theorem rhoCuspOne_vec_snd {k : ℕ}
    (p : ℍ × ℝ × (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k))) :
    (affineAct (rhoCuspOne k) p).2.2.2 = p.2.2.2 - p.2.2.1 + halfVec k := by
  rw [affineAct_vec, rhoCuspOne_vec_eq]; ext i
  simp only [Prod.snd_add, sl2ActVec_snd, rhoCuspOne_mat_apply, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul]; ring

/-- Every point in `fundDomainOne k` is mapped by `rhoCuspOne k` to a point with imaginary part
at least `1 / 2`. -/
theorem im_rhoCuspOne_ge_half_of_mem_fundDomainOne {k : ℕ}
    {p : ℍ × ℝ × (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k))}
    (hp : p ∈ fundDomainOne k) : (1 / 2 : ℝ) ≤ (affineAct (rhoCuspOne k) p).1.im := by
  obtain ⟨⟨⟨hz0, hz2, _, _⟩, _⟩, hz1⟩ := hp
  rw [one_le_norm_iff_one_le_normSq] at hz0 hz2
  have hz1_ns : Complex.normSq ((p.1 : ℂ) - 1) < 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg ((p.1 : ℂ) - 1)]
  have hc1 : ((p.1 : ℂ) - 1) = (p.1 : ℂ) - ((1 : ℝ) : ℂ) := by norm_num
  have hc2 : ((p.1 : ℂ) - 2) = (p.1 : ℂ) - ((2 : ℝ) : ℂ) := by norm_num
  rw [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at hz0
  rw [hc1, normSq_sub_nat] at hz1_ns; rw [hc2, normSq_sub_nat] at hz2
  rw [affineAct_fst, rhoCuspOne_mat_eq, sl2IntToReal_smul, ModularGroup.im_smul_eq_div_normSq]
  have hden : Complex.normSq
      (UpperHalfPlane.denom (toGL (sl2IntToReal (ModularGroup.S⁻¹ * ModularGroup.T⁻¹)))
        (p.1 : ℂ)) = (p.1.re - 1) ^ 2 + p.1.im ^ 2 := by
    rw [← rhoCuspOne_mat_eq]
    change Complex.normSq ((((rhoCuspOne k).mat 1 0 : ℝ) : ℂ) * (p.1 : ℂ) +
      (((rhoCuspOne k).mat 1 1 : ℝ) : ℂ)) = _
    rw [rhoCuspOne_mat_apply, rhoCuspOne_mat_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.add_im, Complex.mul_im, add_zero, UpperHalfPlane.coe_re,
      UpperHalfPlane.coe_im]; ring
  change 1 / 2 ≤ p.1.im / Complex.normSq
    (UpperHalfPlane.denom (toGL (sl2IntToReal (ModularGroup.S⁻¹ * ModularGroup.T⁻¹))) (p.1 : ℂ))
  rw [hden]
  let u : ℝ := p.1.re - 1; let y : ℝ := p.1.im; let r2 : ℝ := u ^ 2 + y ^ 2
  have hy : 0 < y := p.1.im_pos
  have hr2_pos : 0 < r2 := by positivity
  have hp1 : 0 ≤ r2 + 2 * u := by
    have : p.1.re * p.1.re + y * y = r2 + 2 * u + 1 := by dsimp [r2, u]; ring
    linarith
  have hp2 : 0 ≤ r2 - 2 * u := by
    have : (p.1.re - 2) ^ 2 + y ^ 2 = r2 - 2 * u + 1 := by dsimp [r2, u]; ring
    linarith
  have hy_sq : r2 ^ 2 ≤ 4 * y ^ 2 := by
    have : 4 * y ^ 2 = 4 * r2 - 4 * u ^ 2 := by dsimp [r2]; ring
    nlinarith [mul_nonneg hp1 hp2]
  rw [div_le_div_iff₀ (by norm_num) hr2_pos]; nlinarith

/-- Literal cusp-at-infinity region `{p ∈ fundDomainGamma k | 1 ≤ ‖p.1‖}` using `1 ≤ ‖z‖`. -/
def fundDomainInftyLiteral (k : ℕ) :
    Set (ℍ × ℝ × (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k))) :=
  {p ∈ fundDomainGamma k | 1 ≤ ‖(p.1 : ℂ)‖}

/-- Literal cusp-at-one region `{p ∈ fundDomainGamma k | ‖p.1‖ < 1}` using `‖z‖ < 1`. -/
def fundDomainOneLiteral (k : ℕ) :
    Set (ℍ × ℝ × (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k))) :=
  {p ∈ fundDomainGamma k | ‖(p.1 : ℂ)‖ < 1}

/-- The literal source set `fundDomainOneLiteral k` is empty because every point in
`fundDomainGamma k` satisfies `1 < ‖p.1‖`. -/
theorem fundDomainOneLiteral_eq_empty {k : ℕ} : fundDomainOneLiteral k = ∅ := by
  ext p
  simp only [fundDomainOneLiteral, Set.mem_ofPred_eq, mem_fundDomainGamma_iff,
    mem_fundDomainGammaTheta_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨⟨h1, _⟩, _⟩, h2⟩; linarith

/-- For every `ε > 0`, the point `(1 + iε, 0; (0, s))` near the cusp at `1` belongs to
`fundDomainInftyLiteral 1`, showing that `fundDomainInftyLiteral 1` contains points with
arbitrarily small imaginary part `ε < 1/2`. -/
theorem one_add_eps_I_mem_fundDomainInftyLiteral {ε : ℝ} (hε : 0 < ε) :
    ((⟨⟨1, ε⟩, hε⟩ : ℍ), (0 : ℝ), (0, halfVec 1)) ∈ fundDomainInftyLiteral 1 := by
  have h1 : 1 < ‖((⟨⟨1, ε⟩, hε⟩ : ℍ) : ℂ)‖ := by
    rw [one_lt_norm_iff_one_lt_normSq, Complex.normSq_apply]
    simp only [mul_one, lt_add_iff_pos_right, mul_self_pos, ne_eq]; exact hε.ne'
  have h2 : 1 < ‖((⟨⟨1, ε⟩, hε⟩ : ℍ) : ℂ) - 2‖ := by
    have hc2 : (((⟨⟨1, ε⟩, hε⟩ : ℍ) : ℂ) - 2) =
        ((⟨⟨1, ε⟩, hε⟩ : ℍ) : ℂ) - ((2 : ℝ) : ℂ) := by norm_num
    rw [one_lt_norm_iff_one_lt_normSq, hc2, normSq_sub_nat]
    change 1 < (1 - 2) ^ 2 + ε ^ 2; nlinarith
  exact ⟨⟨⟨h1, h2, by norm_num, by norm_num⟩, le_rfl, Real.pi_pos, fun _ ↦ by simp,
    fun _ ↦ by simp only [halfVec_apply]; norm_num⟩, h1.le⟩

/-! ### $\Gamma$-Orbits, $m_k(\alpha, \beta)$, Rational Classification, and Jordan's Totient -/

/-- The affine `GammaGroup k`-orbit of `ξ ∈ ℝ^k × ℝ^k`. -/
def orbitGamma {k : ℕ} (ξ : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) :
    Set (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) :=
  {ξ' | ∃ γ ∈ GammaGroup k, ξ' = γ.vec + sl2ActVec γ.mat ξ}

/-- Explicit characterization of `orbitGamma` via `ModularGroup.GammaTheta` and integer shifts. -/
theorem mem_orbitGamma_iff {k : ℕ}
    {ξ ξ' : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)} :
    ξ' ∈ orbitGamma ξ ↔
      ∃ M ∈ ModularGroup.GammaTheta, ∃ m n : Fin k → ℤ,
        ξ' = (intVec m, intVec n) + sl2ActVec (sl2IntToReal M) ξ := by
  simp only [orbitGamma, Set.mem_ofPred_eq]
  exact ⟨fun ⟨γ, hγ, h⟩ ↦ by
      obtain ⟨M, m, n, hM, rfl⟩ := (mem_GammaGroup_iff γ).mp hγ; exact ⟨M, hM, m, n, h⟩,
    fun ⟨M, hM, m, n, h⟩ ↦ ⟨⟨sl2IntToReal M, (intVec m, intVec n)⟩,
      (mem_GammaGroup_iff _).mpr ⟨M, m, n, hM, rfl⟩, h⟩⟩

/-- Every vector pair belongs to its own `GammaGroup k`-orbit. -/
theorem self_mem_orbitGamma {k : ℕ}
    (ξ : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) : ξ ∈ orbitGamma ξ :=
  ⟨1, one_mem _, by simp⟩

/-- `orbitGamma` is invariant along `GammaGroup k`-orbits. -/
theorem orbitGamma_eq_of_mem {k : ℕ}
    {ξ ξ' : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)}
    (hξ' : ξ' ∈ orbitGamma ξ) : orbitGamma ξ' = orbitGamma ξ := by
  obtain ⟨γ₀, hγ₀, rfl⟩ := hξ'; ext η; simp only [orbitGamma, Set.mem_ofPred_eq]
  exact ⟨fun ⟨γ, hγ, h⟩ ↦ ⟨γ * γ₀, mul_mem hγ hγ₀, by rw [h]; simp [sl2ActVec_add, sl2ActVec_mul,
    add_assoc]⟩, fun ⟨γ, hγ, h⟩ ↦ ⟨γ * γ₀⁻¹, mul_mem hγ (inv_mem hγ₀),
    by rw [h]; simp [sl2ActVec_add, sl2ActVec_neg, ← sl2ActVec_mul, add_assoc]⟩⟩

/-- The orbit-infimum distance functional
`m_k(α, β) = inf_{(ξ₁, ξ₂) ∈ Orb_Γ(α, β)} min(θ_k(ξ₂), θ_k(ξ₂ - ξ₁ + s))`. -/
noncomputable def mFun {k : ℕ} (α β : EuclideanSpace ℝ (Fin k)) : ℝ :=
  sInf ((fun ξ ↦ min (distToInt ξ.2) (distToInt (ξ.2 - ξ.1 + halfVec k))) '' orbitGamma (α, β))

theorem mFun_def {k : ℕ} (α β : EuclideanSpace ℝ (Fin k)) :
    mFun α β = sInf ((fun ξ ↦ min (distToInt ξ.2)
      (distToInt (ξ.2 - ξ.1 + halfVec k))) '' orbitGamma (α, β)) := rfl

private lemma bddBelow_mFun_image {k : ℕ} (α β : EuclideanSpace ℝ (Fin k)) :
    BddBelow ((fun ξ ↦ min (distToInt ξ.2)
      (distToInt (ξ.2 - ξ.1 + halfVec k))) '' orbitGamma (α, β)) :=
  ⟨0, by rintro _ ⟨ξ, _, rfl⟩; exact le_min (distToInt_nonneg _) (distToInt_nonneg _)⟩

/-- `mFun α β` is always nonnegative. -/
theorem mFun_nonneg {k : ℕ} (α β : EuclideanSpace ℝ (Fin k)) : 0 ≤ mFun α β := by
  refine le_csInf ⟨_, (α, β), self_mem_orbitGamma (α, β), rfl⟩ ?_
  rintro _ ⟨ξ, _, rfl⟩; exact le_min (distToInt_nonneg _) (distToInt_nonneg _)

/-- For every `ξ' ∈ orbitGamma (α, β)`, `mFun α β ≤ distToInt ξ'.2`. -/
theorem mFun_le_distToInt_snd {k : ℕ} {α β : EuclideanSpace ℝ (Fin k)}
    {ξ' : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)}
    (hξ' : ξ' ∈ orbitGamma (α, β)) : mFun α β ≤ distToInt ξ'.2 :=
  (csInf_le (bddBelow_mFun_image α β) ⟨ξ', hξ', rfl⟩).trans (min_le_left _ _)

/-- For every `ξ' ∈ orbitGamma (α, β)`, `mFun α β ≤ distToInt (ξ'.2 - ξ'.1 + halfVec k)`. -/
theorem mFun_le_distToInt_hat {k : ℕ} {α β : EuclideanSpace ℝ (Fin k)}
    {ξ' : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)}
    (hξ' : ξ' ∈ orbitGamma (α, β)) : mFun α β ≤ distToInt (ξ'.2 - ξ'.1 + halfVec k) :=
  (csInf_le (bddBelow_mFun_image α β) ⟨ξ', hξ', rfl⟩).trans (min_le_right _ _)

/-- One-dimensional specialization `m_1(α, β)` of `mFun` for `α, β ∈ ℝ`. -/
noncomputable def mFunOne (α β : ℝ) : ℝ := mFun (WithLp.toLp 2 ![α]) (WithLp.toLp 2 ![β])

theorem mFunOne_def (α β : ℝ) : mFunOne α β = mFun (WithLp.toLp 2 ![α]) (WithLp.toLp 2 ![β]) := rfl

private lemma distToInt_singleton_le {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    distToInt (WithLp.toLp 2 ![v i]) ≤ distToInt v := by
  rw [← sq_le_sq₀ (distToInt_nonneg _) (distToInt_nonneg _), distToInt_eq_round,
    distToInt_eq_round, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
  have h0 : ‖(intVec (roundVec (WithLp.toLp 2 ![v i])) - WithLp.toLp 2 ![v i]) 0‖ ^ 2 =
      ‖(intVec (roundVec v) - v) i‖ ^ 2 := by simp [roundVec_apply]
  exact h0 ▸ Finset.single_le_sum (f := fun j : Fin k ↦ ‖(intVec (roundVec v) - v) j‖ ^ 2)
    (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)

/-- Coordinate monotonicity of `mFun`: for every index `i : Fin k`, `m_1(α_i, β_i) ≤ m_k(α, β)`. -/
theorem mFun_ge_coord {k : ℕ} (α β : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    mFunOne (α i) (β i) ≤ mFun α β := by
  refine le_csInf ⟨_, (α, β), self_mem_orbitGamma (α, β), rfl⟩ ?_
  rintro _ ⟨ξ', hξ', rfl⟩
  obtain ⟨M, hM, m, n, rfl⟩ := mem_orbitGamma_iff.mp hξ'
  let ξ := (intVec m, intVec n) + sl2ActVec (sl2IntToReal M) (α, β)
  let ξ₁ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
    (WithLp.toLp 2 ![ξ.1 i], WithLp.toLp 2 ![ξ.2 i])
  have hmem₁ : ξ₁ ∈ orbitGamma (WithLp.toLp 2 ![α i], WithLp.toLp 2 ![β i]) :=
    mem_orbitGamma_iff.mpr ⟨M, hM, ![m i], ![n i], by ext j <;> rw [Fin.eq_zero j] <;> simp [ξ₁, ξ]⟩
  have hhat_eq : ξ₁.2 - ξ₁.1 + halfVec 1 = WithLp.toLp 2 ![(ξ.2 - ξ.1 + halfVec k) i] := by
    ext j; rw [Fin.eq_zero j]; simp [ξ₁]
  refine le_min ((mFun_le_distToInt_snd hmem₁).trans (distToInt_singleton_le ξ.2 i)) ?_
  rw [mFunOne_def]
  exact (mFun_le_distToInt_hat hmem₁).trans
    (hhat_eq ▸ distToInt_singleton_le (ξ.2 - ξ.1 + halfVec k) i)

/-- The `ModularGroup.GammaTheta`-orbit of `(α, β) mod ℤ²` on `AddCircle 1 × AddCircle 1`. -/
def orbitGammaThetaTorus (α β : ℝ) : Set (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) :=
  {p | ∃ M ∈ ModularGroup.GammaTheta,
    p = (M 0 0 • (α : AddCircle (1 : ℝ)) + M 0 1 • (β : AddCircle (1 : ℝ)),
      M 1 0 • (α : AddCircle (1 : ℝ)) + M 1 1 • (β : AddCircle (1 : ℝ)))}

@[simp] theorem mem_orbitGammaThetaTorus_iff {α β : ℝ} {p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ)} :
    p ∈ orbitGammaThetaTorus α β ↔ ∃ M ∈ ModularGroup.GammaTheta,
      p = (M 0 0 • (α : AddCircle (1 : ℝ)) + M 0 1 • (β : AddCircle (1 : ℝ)),
        M 1 0 • (α : AddCircle (1 : ℝ)) + M 1 1 • (β : AddCircle (1 : ℝ))) := Iff.rfl

/-- The horizontal torus cycle `L_U = {(ξ₁, ξ₂) ∈ 𝕋² | ξ₂ = 0}`. -/
def lineU : Set (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) := {p | p.2 = 0}

@[simp] theorem mem_lineU_iff {p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ)} :
    p ∈ lineU ↔ p.2 = 0 := Iff.rfl

/-- The diagonal half-shifted torus cycle `L_V = {(ξ₁, ξ₂) ∈ 𝕋² | ξ₂ - ξ₁ = 1/2 mod 1}`. -/
def lineV : Set (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) :=
  {p | p.2 - p.1 = ((1 / 2 : ℝ) : AddCircle (1 : ℝ))}

@[simp] theorem mem_lineV_iff {p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ)} :
    p ∈ lineV ↔ p.2 - p.1 = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := Iff.rfl

/-- Intersection `U^{(α, β)} = L_U ∩ Orb_{Γ_θ}(α, β)` on the two-torus. -/
def Uset (α β : ℝ) : Set (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) :=
  lineU ∩ orbitGammaThetaTorus α β

theorem Uset_def (α β : ℝ) : Uset α β = lineU ∩ orbitGammaThetaTorus α β := rfl

/-- Intersection `V^{(α, β)} = L_V ∩ Orb_{Γ_θ}(α, β)` on the two-torus. -/
def Vset (α β : ℝ) : Set (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) :=
  lineV ∩ orbitGammaThetaTorus α β

theorem Vset_def (α β : ℝ) : Vset α β = lineV ∩ orbitGammaThetaTorus α β := rfl

private lemma zsmul_coe_addCircle (c : ℤ) (x : ℝ) :
    c • (x : AddCircle (1 : ℝ)) = (((c : ℝ) * x : ℝ) : AddCircle (1 : ℝ)) := by
  rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]

private lemma mem_Uset_rat_iff {a b : ℤ} {q : ℕ} (hq : 0 < q) :
    Uset ((a : ℝ) / q) ((b : ℝ) / q) ≠ ∅ ↔
      ∃ M ∈ ModularGroup.GammaTheta, (q : ℤ) ∣ M 1 0 * a + M 1 1 * b := by
  rw [← Set.nonempty_iff_ne_empty]
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  constructor
  · rintro ⟨_, hpU, M, hM, rfl⟩
    rw [mem_lineU_iff] at hpU; dsimp only at hpU
    rw [zsmul_coe_addCircle, zsmul_coe_addCircle, ← QuotientAddGroup.mk_add,
      AddCircle.coe_eq_zero_iff] at hpU
    obtain ⟨n, hn⟩ := hpU
    have hnR : (M 1 0 : ℝ) * a + (M 1 1 : ℝ) * b = (q : ℝ) * n := by
      rw [zsmul_eq_mul, mul_one] at hn; field_simp [hqR] at hn; linarith
    exact ⟨M, hM, n, by exact_mod_cast hnR⟩
  · rintro ⟨M, hM, n, hn⟩
    refine ⟨_, ?_, M, hM, rfl⟩
    rw [mem_lineU_iff]; dsimp only
    rw [zsmul_coe_addCircle, zsmul_coe_addCircle, ← QuotientAddGroup.mk_add,
      AddCircle.coe_eq_zero_iff]
    have hnR : (M 1 0 : ℝ) * a + (M 1 1 : ℝ) * b = (q : ℝ) * n := by exact_mod_cast hn
    exact ⟨n, by rw [zsmul_eq_mul, mul_one]; field_simp [hqR]; linarith⟩

private lemma mem_Vset_rat_iff {a b : ℤ} {q : ℕ} (hq : 0 < q) :
    Vset ((a : ℝ) / q) ((b : ℝ) / q) ≠ ∅ ↔ ∃ M ∈ ModularGroup.GammaTheta,
      2 * (q : ℤ) ∣ 2 * ((M 1 0 - M 0 0) * a + (M 1 1 - M 0 1) * b) - (q : ℤ) := by
  rw [← Set.nonempty_iff_ne_empty]
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  constructor
  · rintro ⟨_, hpV, M, hM, rfl⟩
    rw [mem_lineV_iff, ← sub_eq_zero] at hpV; dsimp only at hpV
    rw [zsmul_coe_addCircle, zsmul_coe_addCircle, zsmul_coe_addCircle, zsmul_coe_addCircle,
      ← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_sub,
      ← QuotientAddGroup.mk_sub, AddCircle.coe_eq_zero_iff] at hpV
    obtain ⟨n, hn⟩ := hpV
    have hnR : 2 * (((M 1 0 : ℝ) - (M 0 0 : ℝ)) * a + ((M 1 1 : ℝ) - (M 0 1 : ℝ)) * b) - q =
        2 * (q : ℝ) * n := by rw [zsmul_eq_mul, mul_one] at hn; field_simp [hqR] at hn; linarith
    exact ⟨M, hM, n, by exact_mod_cast hnR⟩
  · rintro ⟨M, hM, n, hn⟩
    refine ⟨_, ?_, M, hM, rfl⟩
    rw [mem_lineV_iff, ← sub_eq_zero]; dsimp only
    rw [zsmul_coe_addCircle, zsmul_coe_addCircle, zsmul_coe_addCircle, zsmul_coe_addCircle,
      ← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_sub,
      ← QuotientAddGroup.mk_sub, AddCircle.coe_eq_zero_iff]
    have hnR : 2 * (((M 1 0 : ℝ) - (M 0 0 : ℝ)) * a + ((M 1 1 : ℝ) - (M 0 1 : ℝ)) * b) - q =
        2 * (q : ℝ) * n := by exact_mod_cast hn
    exact ⟨n, by rw [zsmul_eq_mul, mul_one]; field_simp [hqR]; linarith⟩

private lemma odd_bottom_and_even_diff_of_mem_GammaTheta {M : SL(2, ℤ)}
    (hM : M ∈ ModularGroup.GammaTheta) {a b : ℤ} (ha : Odd a) (hb : Odd b) :
    Odd (M 1 0 * a + M 1 1 * b) ∧ Even ((M 1 0 - M 0 0) * a + (M 1 1 - M 0 1) * b) := by
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    have hd := M.det_coe; rwa [Matrix.det_fin_two] at hd
  rcases ModularGroup.mem_GammaTheta_iff.mp hM with ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ | ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
  · have hBC : Odd (M 0 1 * M 1 0) := ⟨2 * (u * v) - 1, by rw [hu, hv] at hdet; linarith⟩
    have h11 : Even (M 1 1) := ⟨v, by linarith⟩
    exact ⟨((Int.odd_mul.mp hBC).2.mul ha).add_even (h11.mul_right b),
      (((Int.odd_mul.mp hBC).2.sub_even ⟨u, by linarith⟩).mul ha).add_odd
        ((h11.sub_odd (Int.odd_mul.mp hBC).1).mul hb)⟩
  · have hAD : Odd (M 0 0 * M 1 1) := ⟨2 * (u * v), by rw [hu, hv] at hdet; linarith⟩
    have h10 : Even (M 1 0) := ⟨v, by linarith⟩
    exact ⟨(h10.mul_right a).add_odd ((Int.odd_mul.mp hAD).2.mul hb),
      ((h10.sub_odd (Int.odd_mul.mp hAD).1).mul ha).add_odd
        (((Int.odd_mul.mp hAD).2.sub_even ⟨u, by linarith⟩).mul hb)⟩

private lemma exists_mem_GammaTheta_bottom_row {C D : ℤ} (hgcd : Int.gcd C D = 1)
    (hpar : 2 ∣ C ∨ 2 ∣ D) : ∃ M ∈ ModularGroup.GammaTheta, M 1 0 = C ∧ M 1 1 = D := by
  have hbez := Int.gcd_eq_gcd_ab C D; rw [hgcd, Nat.cast_one] at hbez
  let A₀ : ℤ := Int.gcdB C D; let B₀ : ℤ := -Int.gcdA C D
  have hdet₀ : A₀ * D - B₀ * C = 1 := by dsimp [A₀, B₀]; linarith
  rcases hpar with hC2 | hD2
  · obtain ⟨k, hk⟩ : Odd D := (Int.even_or_odd D).resolve_left fun ⟨k, hk⟩ ↦ by
      obtain ⟨j, hj⟩ := hC2
      have : 2 * (A₀ * k - B₀ * j) = 1 := by rw [hk, hj] at hdet₀; linarith
      omega
    let M : SL(2, ℤ) := ⟨Matrix.of fun i j : Fin 2 ↦
        match i, j with | 0, 0 => A₀ + B₀ * C | 0, 1 => B₀ + B₀ * D | 1, 0 => C | 1, 1 => D,
      by rw [Matrix.det_fin_two]; simp only [Matrix.of_apply]; linarith⟩
    exact ⟨M, ModularGroup.mem_GammaTheta_iff.mpr
      (.inr ⟨⟨B₀ * (k + 1), by dsimp [M]; rw [hk]; ring⟩, hC2⟩), rfl, rfl⟩
  · obtain ⟨k, hk⟩ : Odd C := (Int.even_or_odd C).resolve_left fun ⟨k, hk⟩ ↦ by
      obtain ⟨j, hj⟩ := hD2
      have : 2 * (A₀ * j - B₀ * k) = 1 := by rw [hk, hj] at hdet₀; linarith
      omega
    let M : SL(2, ℤ) := ⟨Matrix.of fun i j : Fin 2 ↦
        match i, j with | 0, 0 => A₀ + A₀ * C | 0, 1 => B₀ + A₀ * D | 1, 0 => C | 1, 1 => D,
      by rw [Matrix.det_fin_two]; simp only [Matrix.of_apply]; linarith⟩
    exact ⟨M, ModularGroup.mem_GammaTheta_iff.mpr
      (.inl ⟨⟨A₀ * (k + 1), by dsimp [M]; rw [hk]; ring⟩, hD2⟩), rfl, rfl⟩

/-- Rational orbit avoidance classification on `𝕋²`: for `a, b ∈ ℤ` and `q > 1` with
`gcd(|a|, |b|, q) = 1`, both `Uset (a/q) (b/q)` and `Vset (a/q) (b/q)` are empty if and only if
`a` and `b` are odd and `q = 2m` with `m` odd. -/
theorem Uset_Vset_empty_iff {a b : ℤ} {q : ℕ} (hq : 1 < q)
    (hgcd : Nat.gcd (Nat.gcd a.natAbs b.natAbs) q = 1) :
    Uset ((a : ℝ) / q) ((b : ℝ) / q) = ∅ ∧ Vset ((a : ℝ) / q) ((b : ℝ) / q) = ∅ ↔
      Odd a ∧ Odd b ∧ ∃ m : ℕ, Odd m ∧ q = 2 * m := by
  have hq_pos : 0 < q := by omega
  constructor
  · rintro ⟨hU, hV⟩
    have hnoU : ¬ ∃ M ∈ ModularGroup.GammaTheta, (q : ℤ) ∣ M 1 0 * a + M 1 1 * b :=
      fun h ↦ (mem_Uset_rat_iff hq_pos).mpr h hU
    have hnoV : ¬ ∃ M ∈ ModularGroup.GammaTheta,
        2 * (q : ℤ) ∣ 2 * ((M 1 0 - M 0 0) * a + (M 1 1 - M 0 1) * b) - (q : ℤ) :=
      fun h ↦ (mem_Vset_rat_iff hq_pos).mpr h hV
    set gNat : ℕ := Nat.gcd a.natAbs b.natAbs
    have hgNat_pos : 0 < gNat := by
      by_contra h0; have hg0 : gNat = 0 := by omega
      rw [hg0, Nat.gcd_zero_left] at hgcd; omega
    let g : ℤ := (gNat : ℤ); let a₁ : ℤ := a / g; let b₁ : ℤ := b / g
    have ha_eq : a = g * a₁ := (Int.mul_ediv_cancel' (Int.gcd_dvd_left a b)).symm
    have hb_eq : b = g * b₁ := (Int.mul_ediv_cancel' (Int.gcd_dvd_right a b)).symm
    have hgcd_ab₁ : Int.gcd a₁ b₁ = 1 := by
      have hmul : gNat * Int.gcd a₁ b₁ = gNat := by
        rw [← Int.natAbs_natCast gNat, ← Int.gcd_mul_left, ← ha_eq, ← hb_eq]; rfl
      exact Nat.eq_of_mul_eq_mul_left hgNat_pos (hmul.trans (mul_one gNat).symm)
    have hbez1 := Int.gcd_eq_gcd_ab a₁ b₁; rw [hgcd_ab₁, Nat.cast_one] at hbez1
    let x : ℤ := Int.gcdA a₁ b₁; let y : ℤ := Int.gcdB a₁ b₁
    have hxy : a₁ * x + b₁ * y = 1 := hbez1.symm
    have hCD₀ : Int.gcd (-b₁) a₁ = 1 := by simpa [Int.gcd_comm] using hgcd_ab₁
    have ha₁_odd : Odd a₁ := (Int.even_or_odd a₁).resolve_left fun ⟨k, hk⟩ ↦ by
      obtain ⟨M, hM, hMC, hMD⟩ := exists_mem_GammaTheta_bottom_row hCD₀ (.inr ⟨k, by linarith⟩)
      exact hnoU ⟨M, hM, 0, by rw [hMC, hMD, ha_eq, hb_eq]; ring⟩
    have hb₁_odd : Odd b₁ := (Int.even_or_odd b₁).resolve_left fun ⟨k, hk⟩ ↦ by
      obtain ⟨M, hM, hMC, hMD⟩ := exists_mem_GammaTheta_bottom_row hCD₀ (.inl ⟨-k, by linarith⟩)
      exact hnoU ⟨M, hM, 0, by rw [hMC, hMD, ha_eq, hb_eq]; ring⟩
    have hq_even : Even q := (Nat.even_or_odd q).resolve_right fun ⟨rq, hrq⟩ ↦ by
      let C : ℤ := -b₁ + a₁ * (q : ℤ)
      have hCD : Int.gcd C a₁ = 1 := by
        have hlin : C * (-y) + a₁ * (x + (q : ℤ) * y) = 1 := by dsimp [C]; linear_combination hxy
        have hdvd : ((Int.gcd C a₁ : ℕ) : ℤ) ∣ ((1 : ℕ) : ℤ) := by
          rw [Nat.cast_one, ← hlin]
          exact dvd_add (dvd_mul_of_dvd_left (Int.gcd_dvd_left C a₁) _)
            (dvd_mul_of_dvd_left (Int.gcd_dvd_right C a₁) _)
        exact Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.mp hdvd)
      have hqZ : Odd (q : ℤ) := ⟨(rq : ℤ), by push_cast [hrq]; ring⟩
      obtain ⟨k, hk⟩ := (ha₁_odd.mul hqZ).sub_odd hb₁_odd
      obtain ⟨M, hM, hMC, hMD⟩ :=
        exists_mem_GammaTheta_bottom_row hCD (.inl ⟨k, by dsimp [C]; linarith⟩)
      exact hnoU ⟨M, hM, g * a₁ ^ 2, by rw [hMC, hMD, ha_eq, hb_eq]; dsimp [C]; ring⟩
    obtain ⟨m, hm_eq⟩ := hq_even
    have hm_two : q = 2 * m := by omega
    have hg_odd : Odd g := (Int.even_or_odd g).resolve_left fun ⟨k, hk⟩ ↦ by
      have h2g : 2 ∣ gNat :=
        Int.natCast_dvd_natCast.mp ⟨k, by dsimp [g] at hk; push_cast; linarith⟩
      have h21 : 2 ∣ 1 := hgcd ▸ Nat.dvd_gcd h2g ⟨m, hm_two⟩; omega
    refine ⟨ha_eq ▸ hg_odd.mul ha₁_odd, hb_eq ▸ hg_odd.mul hb₁_odd, m, ?_, hm_two⟩
    refine (Nat.even_or_odd m).resolve_left fun ⟨k, hk⟩ ↦ ?_
    have hgcd_gq : Int.gcd g (2 * (m : ℤ)) = 1 := by
      change Nat.gcd g.natAbs (2 * (m : ℤ)).natAbs = 1
      have h1 : g.natAbs = gNat := Int.natAbs_natCast gNat
      have h2 : (2 * (m : ℤ)).natAbs = 2 * m := by omega
      rw [h1, h2, ← hm_two]; exact hgcd
    have hbez2 := Int.gcd_eq_gcd_ab g (2 * (m : ℤ)); rw [hgcd_gq, Nat.cast_one] at hbez2
    let r : ℤ := Int.gcdA g (2 * (m : ℤ)); let s : ℤ := Int.gcdB g (2 * (m : ℤ))
    let U : ℤ := r * (m : ℤ) * x - b₁; let V : ℤ := r * (m : ℤ) * y + a₁
    have hdetUV : x * V - y * U = 1 := by dsimp [U, V]; linear_combination hxy
    have hmZ : (m : ℤ) = 2 * (k : ℤ) := by push_cast [hk]; ring
    have hU_odd : Odd U := Even.sub_odd ⟨r * (k : ℤ) * x, by rw [hmZ]; ring⟩ hb₁_odd
    have hV_odd : Odd V := Even.add_odd ⟨r * (k : ℤ) * y, by rw [hmZ]; ring⟩ ha₁_odd
    let M : SL(2, ℤ) := ⟨Matrix.of fun i j : Fin 2 ↦
        match i, j with | 0, 0 => x | 0, 1 => y | 1, 0 => x + U | 1, 1 => y + V,
      by rw [Matrix.det_fin_two]; simp only [Matrix.of_apply]; linarith⟩
    have hM_mem : M ∈ ModularGroup.GammaTheta := by
      rw [ModularGroup.mem_GammaTheta_iff]
      rcases Int.even_or_odd x with ⟨u, hu⟩ | hx_odd <;>
        rcases Int.even_or_odd y with ⟨v, hv⟩ | hy_odd
      · exfalso; have : 2 * (u * V - v * U) = 1 := by rw [hu, hv] at hdetUV; linarith
        omega
      · obtain ⟨w, hw⟩ := hy_odd.add_odd hV_odd
        exact .inl ⟨⟨u, by simp [M]; linarith⟩, ⟨w, by simp [M]; linarith⟩⟩
      · obtain ⟨w, hw⟩ := hx_odd.add_odd hU_odd
        exact .inr ⟨⟨v, by simp [M]; linarith⟩, ⟨w, by simp [M]; linarith⟩⟩
      · exfalso; obtain ⟨w, hw⟩ := (hx_odd.mul hV_odd).sub_odd (hy_odd.mul hU_odd)
        have : 2 * w = 1 := by linarith
        omega
    refine hnoV ⟨M, hM_mem, -s * (m : ℤ), ?_⟩
    change 2 * ((x + U - x) * a + (y + V - y) * b) - (q : ℤ) = 2 * (q : ℤ) * (-s * (m : ℤ))
    have hqZ : (q : ℤ) = 2 * (m : ℤ) := by exact_mod_cast hm_two
    rw [hqZ, ha_eq, hb_eq]
    have hcomb : a₁ * U + b₁ * V = r * (m : ℤ) := by dsimp [U, V]; linear_combination r * m * hxy
    have hgr : g * r - 1 = -(2 * (m : ℤ) * s) := by dsimp [r, s]; linarith [hbez2]
    calc 2 * ((x + U - x) * (g * a₁) + (y + V - y) * (g * b₁)) - 2 * (m : ℤ)
        = 2 * (g * (a₁ * U + b₁ * V)) - 2 * (m : ℤ) := by ring
      _ = 2 * (m : ℤ) * (g * r - 1) := by rw [hcomb]; ring
      _ = 2 * (2 * (m : ℤ)) * (-s * (m : ℤ)) := by rw [hgr]; ring
  · rintro ⟨ha, hb, m, ⟨rm, hrm⟩, rfl⟩
    have hmZ_odd : Odd (m : ℤ) := ⟨(rm : ℤ), by push_cast [hrm]; ring⟩
    refine ⟨by_contra fun hne ↦ ?_, by_contra fun hne ↦ ?_⟩
    · obtain ⟨M, hM, k, hk⟩ := (mem_Uset_rat_iff hq_pos).mp hne
      obtain ⟨⟨u, hu⟩, _⟩ := odd_bottom_and_even_diff_of_mem_GammaTheta hM ha hb
      have : 2 * u + 1 = 2 * ((m : ℤ) * k) := by rw [← hu, hk]; push_cast; ring
      omega
    · obtain ⟨M, hM, k, hk⟩ := (mem_Vset_rat_iff hq_pos).mp hne
      obtain ⟨_, heven⟩ := odd_bottom_and_even_diff_of_mem_GammaTheta hM ha hb
      obtain ⟨u, hu⟩ := heven.sub_odd hmZ_odd
      have : 2 * (2 * u + 1) = 4 * ((m : ℤ) * k) := by
        calc 2 * (2 * u + 1)
            = 2 * (((M 1 0 - M 0 0) * a + (M 1 1 - M 0 1) * b) - (m : ℤ)) := by rw [← hu]
          _ = 2 * ((M 1 0 - M 0 0) * a + (M 1 1 - M 0 1) * b) - ((2 * m : ℕ) : ℤ) := by
              push_cast; ring
          _ = 2 * ((2 * m : ℕ) : ℤ) * k := hk
          _ = 4 * ((m : ℤ) * k) := by push_cast; ring
      omega

private lemma fract_coe_addCircle (x : ℝ) :
    ((Int.fract x : ℝ) : AddCircle (1 : ℝ)) = (x : AddCircle (1 : ℝ)) := by
  rw [eq_comm, QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  exact ⟨-⌊x⌋, by rw [zsmul_eq_mul, mul_one, Int.fract]; push_cast; ring⟩

/-- Fractional-part rational orbit avoidance classification on `𝕋²`: for `α, β ∈ ℝ` with
`{α} = a / q`, `{β} = b / q`, `q > 1`, and `gcd(|a|, |b|, q) = 1`, both `Uset α β` and `Vset α β`
are empty if and only if `a` and `b` are odd and `q = 2m` with `m` odd. -/
theorem Uset_Vset_empty_iff_of_fract {α β : ℝ} {a b : ℤ} {q : ℕ}
    (hα : Int.fract α = (a : ℝ) / q) (hβ : Int.fract β = (b : ℝ) / q) (hq : 1 < q)
    (hgcd : Nat.gcd (Nat.gcd a.natAbs b.natAbs) q = 1) :
    Uset α β = ∅ ∧ Vset α β = ∅ ↔ Odd a ∧ Odd b ∧ ∃ m : ℕ, Odd m ∧ q = 2 * m := by
  have horb : orbitGammaThetaTorus α β = orbitGammaThetaTorus ((a : ℝ) / q) ((b : ℝ) / q) := by
    simp only [orbitGammaThetaTorus, ← fract_coe_addCircle α, ← fract_coe_addCircle β, hα, hβ]
  simp only [Uset_def, Vset_def, horb]; exact Uset_Vset_empty_iff hq hgcd

private def conjRefl (M : SL(2, ℤ)) : SL(2, ℤ) :=
  ⟨Matrix.of fun i j : Fin 2 ↦
      match i, j with | 0, 0 => M 0 0 | 0, 1 => -M 0 1 | 1, 0 => -M 1 0 | 1, 1 => M 1 1,
    by have hd := M.det_coe; rw [Matrix.det_fin_two] at hd ⊢; simp only [Matrix.of_apply]; linarith⟩

@[simp] private lemma conjRefl_apply (M : SL(2, ℤ)) (i j : Fin 2) :
    conjRefl M i j =
      match i, j with | 0, 0 => M 0 0 | 0, 1 => -M 0 1 | 1, 0 => -M 1 0 | 1, 1 => M 1 1 := rfl

private lemma mFun_neg_both {k : ℕ} (α β : EuclideanSpace ℝ (Fin k)) :
    mFun (-α) (-β) = mFun α β := by
  have hmem : (-α, -β) ∈ orbitGamma (α, β) := mem_orbitGamma_iff.mpr
    ⟨-1, ModularGroup.neg_mem_GammaTheta_iff.mpr (one_mem _), 0, 0, by ext i <;> simp⟩
  simp only [mFun_def, orbitGamma_eq_of_mem hmem]

private lemma mFun_le_neg_right {k : ℕ} (α β : EuclideanSpace ℝ (Fin k)) :
    mFun α β ≤ mFun α (-β) := by
  refine le_csInf ⟨_, (α, -β), self_mem_orbitGamma (α, -β), rfl⟩ ?_
  rintro _ ⟨ξ', hξ', rfl⟩
  obtain ⟨M, hM, m, n, rfl⟩ := mem_orbitGamma_iff.mp hξ'
  let ξ := (intVec m, intVec n) + sl2ActVec (sl2IntToReal M) (α, -β)
  have hM₁_mem : conjRefl M ∈ ModularGroup.GammaTheta :=
    (ModularGroup.mem_GammaTheta_iff.mp hM).elim
      (fun ⟨ha, hd⟩ ↦ ModularGroup.mem_GammaTheta_iff.mpr (.inl ⟨ha, hd⟩))
      (fun ⟨hb, hc⟩ ↦ ModularGroup.mem_GammaTheta_iff.mpr (.inr ⟨dvd_neg.mpr hb, dvd_neg.mpr hc⟩))
  let η₁ := (intVec m, intVec (-n)) + sl2ActVec (sl2IntToReal (conjRefl M)) (α, β)
  have hη₁_mem : η₁ ∈ orbitGamma (α, β) :=
    mem_orbitGamma_iff.mpr ⟨conjRefl M, hM₁_mem, m, -n, rfl⟩
  have hη₁_snd : η₁.2 = -ξ.2 := by ext i; simp [η₁, ξ]; ring
  let M₂ : SL(2, ℤ) := ModularGroup.lowerShearTwo * conjRefl M
  have hM₂_mem : M₂ ∈ ModularGroup.GammaTheta :=
    mul_mem ModularGroup.lowerShearTwo_mem_GammaTheta hM₁_mem
  let v₂ : Fin k → ℤ := fun i ↦ 2 * m i - n i - 1
  let η₂ := (intVec m, intVec v₂) + sl2ActVec (sl2IntToReal M₂) (α, β)
  have hη₂_mem : η₂ ∈ orbitGamma (α, β) := mem_orbitGamma_iff.mpr ⟨M₂, hM₂_mem, m, v₂, rfl⟩
  have hη₂_hat : η₂.2 - η₂.1 + halfVec k = -(ξ.2 - ξ.1 + halfVec k) := by
    have hact : sl2ActVec (sl2IntToReal M₂) (α, β) = sl2ActVec
        (sl2IntToReal ModularGroup.lowerShearTwo)
        (sl2ActVec (sl2IntToReal (conjRefl M)) (α, β)) := by rw [← sl2ActVec_mul, ← map_mul]
    ext i
    simp only [η₂, v₂, ξ, hact, Prod.fst_add, Prod.snd_add, sl2ActVec_fst, sl2ActVec_snd,
      sl2IntToReal_apply, ModularGroup.coe_lowerShearTwo, conjRefl_apply, Int.cast_one,
      Int.cast_zero, Int.cast_ofNat, Int.cast_neg, PiLp.add_apply, PiLp.sub_apply,
      PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, intVec_apply, halfVec_apply]
    push_cast; ring
  exact le_min (by calc mFun α β ≤ distToInt η₁.2 := mFun_le_distToInt_snd hη₁_mem
                        _ = distToInt ξ.2 := by rw [hη₁_snd, distToInt_neg])
    (by calc mFun α β ≤ distToInt (η₂.2 - η₂.1 + halfVec k) := mFun_le_distToInt_hat hη₂_mem
             _ = distToInt (ξ.2 - ξ.1 + halfVec k) := by rw [hη₂_hat, distToInt_neg])

/-- Sign symmetries of `mFunOne`: negating either or both parameters leaves `m_1(α, β)`
unchanged. -/
theorem mFunOne_symm (α β : ℝ) :
    mFunOne α β = mFunOne α (-β) ∧
    mFunOne α β = mFunOne (-α) β ∧
    mFunOne α β = mFunOne (-α) (-β) := by
  have hneg_vec (x : ℝ) :
      WithLp.toLp 2 ![-x] = -(WithLp.toLp 2 ![x] : EuclideanSpace ℝ (Fin 1)) := by
    ext i; rw [Fin.eq_zero i]; simp
  have hboth (x y : ℝ) : mFunOne x y = mFunOne (-x) (-y) := by
    rw [mFunOne_def, mFunOne_def, hneg_vec, hneg_vec, mFun_neg_both]
  have h1 : mFunOne α β = mFunOne α (-β) := by
    rw [mFunOne_def, mFunOne_def, hneg_vec]
    exact le_antisymm (mFun_le_neg_right _ _)
      (by simpa [neg_neg] using mFun_le_neg_right (WithLp.toLp 2 ![α]) (-WithLp.toLp 2 ![β]))
  exact ⟨h1, by rw [h1, hboth α (-β), neg_neg], hboth α β⟩

/-- For odd integers `a`, `b`, and odd `m` with `gcd(|a|, |b|, m) = 1`, the rational pair
`(a / (2m), b / (2m))` satisfies `1 / (2m) ≤ m_1(a / (2m), b / (2m))`. -/
theorem mFunOne_ge_inv_two_m {a b : ℤ} {m : ℕ} (ha : Odd a) (hb : Odd b) (hm : Odd m)
    (hgcd : Nat.gcd (Nat.gcd a.natAbs b.natAbs) m = 1) :
    (1 : ℝ) / (2 * m) ≤ mFunOne ((a : ℝ) / (2 * m)) ((b : ℝ) / (2 * m)) := by
  let dNat : ℕ := Nat.gcd (Nat.gcd a.natAbs b.natAbs) m
  suffices hd : (dNat : ℝ) / (2 * m) ≤ mFunOne ((a : ℝ) / (2 * m)) ((b : ℝ) / (2 * m)) by
    simpa [dNat, hgcd] using hd
  have hmR_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.pos.ne'
  have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) := by have := hm.pos; positivity
  have hd_dvd_a : (dNat : ℤ) ∣ a :=
    Int.natCast_dvd.mpr ((Nat.gcd_dvd_left _ m).trans (Nat.gcd_dvd_left _ _))
  have hd_dvd_b : (dNat : ℤ) ∣ b :=
    Int.natCast_dvd.mpr ((Nat.gcd_dvd_left _ m).trans (Nat.gcd_dvd_right _ _))
  have hd_dvd_m : (dNat : ℤ) ∣ (m : ℤ) := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ m)
  have bound_coord (v : EuclideanSpace ℝ (Fin 1))
      (hnum : ∃ N : ℤ, Odd N ∧ (dNat : ℤ) ∣ N ∧ v 0 = (N : ℝ) / (2 * (m : ℝ))) :
      (dNat : ℝ) / (2 * m) ≤ distToInt v := by
    obtain ⟨N, ⟨u, hu⟩, hN_dvd, hv0⟩ := hnum
    rw [distToInt_eq_round]
    let r : ℤ := roundVec v 0
    have hnorm : ‖intVec (roundVec v) - v‖ = |(r : ℝ) - v 0| := by
      rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp [r, Real.sqrt_sq_eq_abs]
    rw [hnorm, hv0]
    let K : ℤ := 2 * (m : ℤ) * r - N
    have hK_ne : K ≠ 0 := fun h0 ↦ by
      have : 2 * ((m : ℤ) * r - u) = 1 := by
        calc 2 * ((m : ℤ) * r - u) = K + (N - 2 * u) := by dsimp [K]; ring
          _ = 1 := by rw [h0, hu]; ring
      omega
    obtain ⟨q, hq⟩ : (dNat : ℤ) ∣ K :=
      dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd_dvd_m 2) r) hN_dvd
    have hq_ne : q ≠ 0 := fun h0 ↦ hK_ne (by simp [hq, h0])
    have hK_abs : (dNat : ℤ) ≤ |K| := by
      rw [hq, abs_mul, abs_of_nonneg (Nat.cast_nonneg dNat)]
      exact le_mul_of_one_le_right (Nat.cast_nonneg dNat) (Int.one_le_abs hq_ne)
    have hquot : (r : ℝ) - (N : ℝ) / (2 * (m : ℝ)) = (K : ℝ) / (2 * (m : ℝ)) := by
      field_simp [hmR_ne]; push_cast [K]; ring
    rw [hquot, abs_div, abs_of_pos h2m_pos, div_le_div_iff_of_pos_right h2m_pos]
    exact_mod_cast hK_abs
  rw [mFunOne_def]
  refine le_csInf ⟨_, _, self_mem_orbitGamma _, rfl⟩ ?_
  rintro _ ⟨ξ', hξ', rfl⟩
  obtain ⟨M, hM, m₁, n₁, rfl⟩ := mem_orbitGamma_iff.mp hξ'
  obtain ⟨hodd_bot, heven_diff⟩ := odd_bottom_and_even_diff_of_mem_GammaTheta hM ha hb
  obtain ⟨rm, hrm⟩ := hm
  have hmZ_odd : Odd (m : ℤ) := ⟨(rm : ℤ), by push_cast [hrm]; ring⟩
  refine le_min (bound_coord _ ?_) (bound_coord _ ?_)
  · refine ⟨2 * (m : ℤ) * n₁ 0 + (M 1 0 * a + M 1 1 * b),
      Even.add_odd ⟨(m : ℤ) * n₁ 0, by ring⟩ hodd_bot,
      dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd_dvd_m 2) _)
        (dvd_add (dvd_mul_of_dvd_right hd_dvd_a _) (dvd_mul_of_dvd_right hd_dvd_b _)), ?_⟩
    simp only [Prod.snd_add, sl2ActVec_snd, sl2IntToReal_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, intVec_apply, Matrix.cons_val_zero]
    change (n₁ 0 : ℝ) + ((M 1 0 : ℝ) * ((a : ℝ) / (2 * (m : ℝ))) +
      (M 1 1 : ℝ) * ((b : ℝ) / (2 * (m : ℝ)))) = _
    field_simp [hmR_ne]; push_cast; ring
  · refine ⟨2 * (m : ℤ) * (n₁ 0 - m₁ 0) + ((M 1 0 - M 0 0) * a + (M 1 1 - M 0 1) * b) + (m : ℤ),
      (Even.add ⟨(m : ℤ) * (n₁ 0 - m₁ 0), by ring⟩ heven_diff).add_odd hmZ_odd,
      dvd_add (dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd_dvd_m 2) _)
        (dvd_add (dvd_mul_of_dvd_right hd_dvd_a _) (dvd_mul_of_dvd_right hd_dvd_b _)))
        hd_dvd_m, ?_⟩
    simp only [Prod.fst_add, Prod.snd_add, sl2ActVec_fst, sl2ActVec_snd, sl2IntToReal_apply,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, intVec_apply, halfVec_apply,
      Matrix.cons_val_zero]
    change (n₁ 0 : ℝ) + ((M 1 0 : ℝ) * ((a : ℝ) / (2 * (m : ℝ))) +
        (M 1 1 : ℝ) * ((b : ℝ) / (2 * (m : ℝ)))) -
      ((m₁ 0 : ℝ) + ((M 0 0 : ℝ) * ((a : ℝ) / (2 * (m : ℝ))) +
        (M 0 1 : ℝ) * ((b : ℝ) / (2 * (m : ℝ))))) + 1 / 2 = _
    field_simp [hmR_ne]; push_cast; ring

/-- For rational `(a / q, b / q)` with `q > 1` and `gcd(|a|, |b|, q) = 1`, the orbit infimum
`m_1(a / q, b / q)` is strictly positive if and only if both exceptional line intersections
`Uset (a / q) (b / q)` and `Vset (a / q) (b / q)` are empty. -/
theorem mFunOne_pos_iff_Uset_Vset_empty {a b : ℤ} {q : ℕ} (hq : 1 < q)
    (hgcd : Nat.gcd (Nat.gcd a.natAbs b.natAbs) q = 1) :
    0 < mFunOne ((a : ℝ) / q) ((b : ℝ) / q) ↔
      Uset ((a : ℝ) / q) ((b : ℝ) / q) = ∅ ∧ Vset ((a : ℝ) / q) ((b : ℝ) / q) = ∅ := by
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq0.ne'
  constructor
  · intro hm_pos
    constructor
    · by_contra hne
      obtain ⟨M, hM, n, hn⟩ := (mem_Uset_rat_iff hq0).mp hne
      let ξ' := (intVec 0, intVec 0) +
        sl2ActVec (sl2IntToReal M) (WithLp.toLp 2 ![(a : ℝ) / q], WithLp.toLp 2 ![(b : ℝ) / q])
      have hξ' : ξ' ∈ orbitGamma (WithLp.toLp 2 ![(a : ℝ) / q], WithLp.toLp 2 ![(b : ℝ) / q]) :=
        mem_orbitGamma_iff.mpr ⟨M, hM, 0, 0, rfl⟩
      have hξ'_snd : ξ'.2 = intVec (fun _ ↦ n) := by
        ext i; rw [Fin.eq_zero i]
        simp only [ξ', Prod.snd_add, sl2ActVec_snd, sl2IntToReal_apply, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul, intVec_apply, Pi.zero_apply, Int.cast_zero, zero_add,
          Matrix.cons_val_zero]
        have hnR : (M 1 0 : ℝ) * a + (M 1 1 : ℝ) * b = (q : ℝ) * n := by exact_mod_cast hn
        field_simp [hqR]; linarith
      have hle : mFunOne ((a : ℝ) / q) ((b : ℝ) / q) ≤ 0 := by
        calc mFunOne ((a : ℝ) / q) ((b : ℝ) / q)
            ≤ distToInt ξ'.2 := mFun_le_distToInt_snd hξ'
          _ ≤ 0 := by rw [hξ'_snd]; exact (distToInt_le _ (fun _ ↦ n)).trans (by simp)
      linarith
    · by_contra hne
      obtain ⟨M, hM, n, hn⟩ := (mem_Vset_rat_iff hq0).mp hne
      let ξ' := (intVec 0, intVec 0) +
        sl2ActVec (sl2IntToReal M) (WithLp.toLp 2 ![(a : ℝ) / q], WithLp.toLp 2 ![(b : ℝ) / q])
      have hξ' : ξ' ∈ orbitGamma (WithLp.toLp 2 ![(a : ℝ) / q], WithLp.toLp 2 ![(b : ℝ) / q]) :=
        mem_orbitGamma_iff.mpr ⟨M, hM, 0, 0, rfl⟩
      have hξ'_hat : ξ'.2 - ξ'.1 + halfVec 1 = intVec (fun _ ↦ n + 1) := by
        ext i; rw [Fin.eq_zero i]
        simp only [ξ', Prod.fst_add, Prod.snd_add, sl2ActVec_fst, sl2ActVec_snd,
          sl2IntToReal_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          intVec_apply, halfVec_apply, Pi.zero_apply, Int.cast_zero, zero_add, Matrix.cons_val_zero]
        have hnR : 2 * (((M 1 0 : ℝ) - (M 0 0 : ℝ)) * a + ((M 1 1 : ℝ) - (M 0 1 : ℝ)) * b) -
            (q : ℝ) = 2 * (q : ℝ) * n := by exact_mod_cast hn
        push_cast; field_simp [hqR]; linarith
      have hle : mFunOne ((a : ℝ) / q) ((b : ℝ) / q) ≤ 0 := by
        calc mFunOne ((a : ℝ) / q) ((b : ℝ) / q)
            ≤ distToInt (ξ'.2 - ξ'.1 + halfVec 1) := mFun_le_distToInt_hat hξ'
          _ ≤ 0 := by rw [hξ'_hat]; exact (distToInt_le _ (fun _ ↦ n + 1)).trans (by simp)
      linarith
  · intro hUV
    obtain ⟨ha, hb, m, hm, rfl⟩ := (Uset_Vset_empty_iff hq hgcd).mp hUV
    have hgcd_m : Nat.gcd (Nat.gcd a.natAbs b.natAbs) m = 1 :=
      Nat.eq_one_of_dvd_one (hgcd ▸ Nat.dvd_gcd (Nat.gcd_dvd_left _ m)
        ((Nat.gcd_dvd_right _ m).trans (dvd_mul_left m 2)))
    have hpos : (0 : ℝ) < (1 : ℝ) / (2 * (m : ℝ)) := by
      have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm.pos
      positivity
    have hge := mFunOne_ge_inv_two_m ha hb hm hgcd_m
    simpa [Nat.cast_mul, Nat.cast_ofNat] using lt_of_lt_of_le hpos hge

private lemma gcd_pair_mod_eq (x y m : ℕ) :
    Nat.gcd (Nat.gcd (x % m) (y % m)) m = Nat.gcd (Nat.gcd x y) m :=
  Nat.dvd_antisymm
    (Nat.dvd_gcd (Nat.dvd_gcd
      ((Nat.dvd_mod_iff (Nat.gcd_dvd_right _ m)).mp
        ((Nat.gcd_dvd_left _ m).trans (Nat.gcd_dvd_left _ _)))
      ((Nat.dvd_mod_iff (Nat.gcd_dvd_right _ m)).mp
        ((Nat.gcd_dvd_left _ m).trans (Nat.gcd_dvd_right _ _)))) (Nat.gcd_dvd_right _ _))
    (Nat.dvd_gcd (Nat.dvd_gcd
      ((Nat.dvd_mod_iff (Nat.gcd_dvd_right _ m)).mpr
        ((Nat.gcd_dvd_left _ m).trans (Nat.gcd_dvd_left _ _)))
      ((Nat.dvd_mod_iff (Nat.gcd_dvd_right _ m)).mpr
        ((Nat.gcd_dvd_left _ m).trans (Nat.gcd_dvd_right _ _)))) (Nat.gcd_dvd_right _ _))

/-- For odd `m`, the number of pairs `(a, b) ∈ (ℤ / 2mℤ)²` with `a`, `b` odd and
`gcd(a, b, m) = 1` equals Jordan's second totient `J_2(m)`. -/
theorem card_goodRationalPairs_eq_jordanTotient {m : ℕ} [NeZero m] (hm : Odd m) :
    (Finset.univ.filter (fun p : ZMod (2 * m) × ZMod (2 * m) ↦
      Odd p.1.val ∧ Odd p.2.val ∧ Nat.gcd (Nat.gcd p.1.val p.2.val) m = 1)).card =
    ArithmeticFunction.jordanTotient 2 m := by
  classical
  rw [ArithmeticFunction.jordanTotient_apply_neZero]
  have htuple (x : Fin 2 → ZMod m) :
      ArithmeticFunction.jordanTupleGcd x = Nat.gcd (Nat.gcd (x 0).val (x 1).val) m := by
    rw [ArithmeticFunction.jordanTupleGcd_eq_finset_gcd]
    refine Nat.dvd_antisymm ?_ (Nat.dvd_gcd (Finset.dvd_gcd fun i _ ↦ ?_) (Nat.gcd_dvd_right _ _))
    · rw [Nat.dvd_gcd_iff, Nat.dvd_gcd_iff]
      exact ⟨⟨(Nat.gcd_dvd_left _ _).trans (Finset.gcd_dvd (Finset.mem_univ 0)),
        (Nat.gcd_dvd_left _ _).trans (Finset.gcd_dvd (Finset.mem_univ 1))⟩, Nat.gcd_dvd_right _ _⟩
    · fin_cases i
      · exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
      · exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  refine Finset.card_bij
    (fun (p : ZMod (2 * m) × ZMod (2 * m)) _ ↦ ![(p.1.val : ZMod m), (p.2.val : ZMod m)])
    ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [ArithmeticFunction.mem_jordanTotientFinset_iff, htuple]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      ZMod.val_natCast, gcd_pair_mod_eq]; exact hp.2.2
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    have mod_two_mul {k : ℕ} (hk : k < 2 * m) : k = k % m ∨ k = k % m + m :=
      (lt_or_ge k m).imp (fun hlt ↦ (Nat.mod_eq_of_lt hlt).symm) fun hge ↦ by
        have : k % m = k - m := by rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
        omega
    have inj_comp {u v : ZMod (2 * m)} (hu : Odd u.val) (hv : Odd v.val)
        (hmod : (u.val : ZMod m) = (v.val : ZMod m)) : u = v := by
      have hm_eq : u.val % m = v.val % m := by
        rw [← ZMod.val_natCast (n := m) u.val, ← ZMod.val_natCast (n := m) v.val, hmod]
      have hval : u.val = v.val := by
        obtain ⟨r, hr⟩ := hm; obtain ⟨a, ha⟩ := hu; obtain ⟨b, hb⟩ := hv
        rcases mod_two_mul (ZMod.val_lt u) with hu' | hu' <;>
          rcases mod_two_mul (ZMod.val_lt v) with hv' | hv' <;> omega
      rw [← ZMod.natCast_zmod_val u, ← ZMod.natCast_zmod_val v, hval]
    have h0 := congrFun heq 0; have h1 := congrFun heq 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
    exact Prod.ext (inj_comp hp₁.1 hp₂.1 h0) (inj_comp hp₁.2.1 hp₂.2.1 h1)
  · intro x hx
    rw [ArithmeticFunction.mem_jordanTotientFinset_iff, htuple] at hx
    let lift (z : ZMod m) : ZMod (2 * m) :=
      ((if Odd z.val then z.val else z.val + m : ℕ) : ZMod (2 * m))
    have lift_spec (z : ZMod m) : Odd (lift z).val ∧ ((lift z).val : ZMod m) = z := by
      have hz_lt : z.val < m := ZMod.val_lt z
      by_cases hz_odd : Odd z.val
      · have hval : (lift z).val = z.val := by
          simp only [lift, hz_odd, ↓reduceIte]; exact ZMod.val_natCast_of_lt (by omega)
        exact ⟨hval ▸ hz_odd, by rw [hval, ZMod.natCast_zmod_val]⟩
      · have hz_ev : Even z.val := Nat.not_odd_iff_even.mp hz_odd
        have hval : (lift z).val = z.val + m := by
          simp only [lift, hz_odd, ↓reduceIte]; exact ZMod.val_natCast_of_lt (by omega)
        exact ⟨hval ▸ hz_ev.add_odd hm,
          by rw [hval, Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_zmod_val]⟩
    refine ⟨(lift (x 0), lift (x 1)), ?_, by ext i; fin_cases i <;> exact (lift_spec _).2⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h0 : (lift (x 0)).val % m = (x 0).val := by
      rw [← ZMod.val_natCast (n := m) (lift (x 0)).val, (lift_spec (x 0)).2]
    have h1 : (lift (x 1)).val % m = (x 1).val := by
      rw [← ZMod.val_natCast (n := m) (lift (x 1)).val, (lift_spec (x 1)).2]
    exact ⟨(lift_spec (x 0)).1, (lift_spec (x 1)).1, by rwa [← gcd_pair_mod_eq, h0, h1]⟩

private lemma prod_geom_odd_primes_le_oddZeta_two (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ Odd p) (E : ℕ) :
    (∏ p ∈ S, ∑ e ∈ Finset.range (E + 1), ((1 / (p : ℝ) ^ 2) ^ e)) ≤ Real.pi ^ 2 / 8 := by
  classical
  have hexists : ∃ F : Finset ℕ, (∀ n ∈ F, Odd n ∧ 0 < n ∧ ∀ q, q.Prime → q ∣ n → q ∈ S) ∧
      (∏ p ∈ S, ∑ e ∈ Finset.range (E + 1), ((1 / (p : ℝ) ^ 2) ^ e)) =
        ∑ n ∈ F, (1 : ℝ) / (n : ℝ) ^ 2 := by
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨{1}, fun n hn ↦ ?_, by simp⟩
      rw [Finset.mem_singleton] at hn; subst hn
      exact ⟨odd_one, zero_lt_one, fun q hq hqn ↦ absurd hqn hq.not_dvd_one⟩
    | @insert p T hpT ih =>
      obtain ⟨hp, hp_odd⟩ := hS p (Finset.mem_insert_self p T)
      obtain ⟨F, hF, hprod⟩ := ih (fun q hq ↦ hS q (Finset.mem_insert_of_mem hq))
      let g : ℕ × ℕ → ℕ := fun en ↦ p ^ en.1 * en.2
      have hinj : Set.InjOn g ((Finset.range (E + 1) ×ˢ F : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
        rintro ⟨e₁, n₁⟩ h₁ ⟨e₂, n₂⟩ h₂ heq
        rw [Finset.mem_coe, Finset.mem_product] at h₁ h₂
        obtain ⟨_, hn₁_pos, hn₁_pr⟩ := hF n₁ h₁.2; obtain ⟨_, hn₂_pos, hn₂_pr⟩ := hF n₂ h₂.2
        have hnp₁ : ¬ p ∣ n₁ := fun hd ↦ hpT (hn₁_pr p hp hd)
        have hnp₂ : ¬ p ∣ n₂ := fun hd ↦ hpT (hn₂_pr p hp hd)
        have hfac := congrArg (fun m ↦ m.factorization p) heq
        simp only [g, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hn₁_pos.ne',
          Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hn₂_pos.ne',
          Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, hp.factorization_self,
          smul_eq_mul, mul_one, Nat.factorization_eq_zero_of_not_dvd hnp₁,
          Nat.factorization_eq_zero_of_not_dvd hnp₂, add_zero] at hfac
        subst hfac; exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos e₁) heq)
      refine ⟨(Finset.range (E + 1) ×ˢ F).image g, fun m hm ↦ ?_, ?_⟩
      · obtain ⟨⟨e, n⟩, hen, rfl⟩ := Finset.mem_image.mp hm
        obtain ⟨hn_odd, hn_pos, hn_pr⟩ := hF n (Finset.mem_product.mp hen).2
        refine ⟨(hp_odd.pow).mul hn_odd, mul_pos (pow_pos hp.pos e) hn_pos, fun q hq hqm ↦ ?_⟩
        rcases hq.dvd_mul.mp hqm with hqp | hqn
        · exact ((Nat.Prime.dvd_iff_eq hp hq.ne_one).mp (hq.dvd_of_dvd_pow hqp)) ▸
            Finset.mem_insert_self p T
        · exact Finset.mem_insert_of_mem (hn_pr q hq hqn)
      · rw [Finset.prod_insert hpT, hprod, Finset.sum_image hinj, Finset.sum_mul_sum,
          ← Finset.sum_product']
        exact Finset.sum_congr rfl fun ⟨e, n⟩ _ ↦ by simp only [g, Nat.cast_mul, Nat.cast_pow]; ring
  obtain ⟨F, hF, hprod⟩ := hexists; rw [hprod]
  have htsum : (∑' k : ℕ, (1 : ℝ) / (2 * (k : ℝ) + 1) ^ 2) = Real.pi ^ 2 / 8 := by
    rw [Harmonic.tsum_one_div_two_mul_add_one_pow_eq_oddZeta (by norm_num),
      Harmonic.oddZeta_two, Harmonic.riemannZeta_two_re]; ring
  have hsum : Summable (fun k : ℕ ↦ (1 : ℝ) / (2 * (k : ℝ) + 1) ^ 2) :=
    (Harmonic.hasSum_one_div_two_mul_add_one_pow_oddZeta (by norm_num)).summable
  let half : ℕ → ℕ := fun n ↦ n / 2
  have hinj_half : Set.InjOn half (F : Set ℕ) := fun a ha b hb heq ↦ by
    obtain ⟨⟨u, rfl⟩, _⟩ := hF a ha; obtain ⟨⟨v, rfl⟩, _⟩ := hF b hb
    dsimp only [half] at heq; omega
  have himg : (∑ k ∈ F.image half, (1 : ℝ) / (2 * (k : ℝ) + 1) ^ 2) =
      ∑ n ∈ F, (1 : ℝ) / (n : ℝ) ^ 2 := by
    rw [Finset.sum_image hinj_half]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    obtain ⟨⟨u, rfl⟩, _⟩ := hF n hn
    have hdiv : half (2 * u + 1) = u := by dsimp [half]; omega
    rw [hdiv]; push_cast; ring
  rw [← himg, ← htsum]; exact hsum.sum_le_tsum (F.image half) fun k _ ↦ by positivity

/-- Explicit two-sided bounds on Jordan's second totient for odd `m`:
`8 m² / π² ≤ J_2(m) ≤ m²`. -/
theorem jordanTotient_two_bounds {m : ℕ} (hm : Odd m) :
    (8 * (m : ℝ) ^ 2) / Real.pi ^ 2 ≤ (ArithmeticFunction.jordanTotient 2 m : ℝ) ∧
    (ArithmeticFunction.jordanTotient 2 m : ℝ) ≤ (m : ℝ) ^ 2 := by
  have hm_pos : 0 < m := hm.pos
  let _ : NeZero m := ⟨hm_pos.ne'⟩
  have hupper : (ArithmeticFunction.jordanTotient 2 m : ℝ) ≤ (m : ℝ) ^ 2 := by
    have hnat : ArithmeticFunction.jordanTotient 2 m ≤ m ^ 2 := by
      rw [ArithmeticFunction.jordanTotient_apply_neZero]
      exact (Finset.card_le_univ _).trans_eq (by simp [Fintype.card_pi])
    exact_mod_cast hnat
  refine ⟨?_, hupper⟩
  have hprod_eq : (ArithmeticFunction.jordanTotient 2 m : ℝ) =
      (m : ℝ) ^ 2 * ∏ p ∈ m.primeFactors, (1 - 1 / (p : ℝ) ^ 2) := by
    have hm_fac : m ^ 2 = ∏ p ∈ m.primeFactors, (p ^ (m.factorization p)) ^ 2 := by
      have hpow := (ArithmeticFunction.isMultiplicative_pow (k := 2)).multiplicative_factorization
        (ArithmeticFunction.pow 2) hm_pos.ne'
      rw [Finsupp.prod] at hpow
      simp only [ArithmeticFunction.pow_apply, show ¬ (2 = 0 ∧ m = 0) by omega, ↓reduceIte] at hpow
      exact hpow.trans (Finset.prod_congr rfl fun p _ ↦ by simp)
    have hJ_fac : ArithmeticFunction.jordanTotient 2 m =
        ∏ p ∈ m.primeFactors, ArithmeticFunction.jordanTotient 2 (p ^ (m.factorization p)) := by
      simpa [Finsupp.prod] using
        (ArithmeticFunction.isMultiplicative_jordanTotient 2).multiplicative_factorization
          (ArithmeticFunction.jordanTotient 2) hm_pos.ne'
    have hm_cast : ((m : ℝ) ^ 2) = ((m ^ 2 : ℕ) : ℝ) := by push_cast; rfl
    rw [hJ_fac, hm_cast, hm_fac]; push_cast; rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hr_ne : m.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
    rw [ArithmeticFunction.jordanTotient_apply_prime_pow hp_pr hr_ne]
    have hp1 : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp_pr.pos
    have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pr.ne_zero
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp1, Nat.cast_pow, Nat.cast_one]
    obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero hr_ne
    rw [hs, Nat.succ_sub_one]
    have hexp : ((p : ℝ) ^ (s + 1)) ^ 2 = (p : ℝ) ^ (2 * s) * (p : ℝ) ^ 2 := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    rw [hexp]; field_simp [hpR]
  have hS_odd : ∀ p ∈ m.primeFactors, p.Prime ∧ Odd p := fun p hp ↦ by
    have hp_pr := Nat.prime_of_mem_primeFactors hp
    refine ⟨hp_pr, hp_pr.odd_of_ne_two fun h2 ↦ ?_⟩
    have hp_dvd := Nat.dvd_of_mem_primeFactors hp; rw [h2] at hp_dvd; obtain ⟨k, rfl⟩ := hm; omega
  have htend : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ Odd p) → Filter.Tendsto
      (fun E : ℕ ↦ ∏ p ∈ S, ∑ e ∈ Finset.range (E + 1), ((1 / (p : ℝ) ^ 2) ^ e))
      Filter.atTop (nhds (∏ p ∈ S, (1 - 1 / (p : ℝ) ^ 2)⁻¹)) := by
    intro S; classical
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | @insert p T hpT ih =>
      intro hST; simp only [Finset.prod_insert hpT]
      obtain ⟨hp_pr, _⟩ := hST p (Finset.mem_insert_self p T)
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pr.pos
      have hlt1 : 1 / (p : ℝ) ^ 2 < 1 := by
        rw [div_lt_one (by positivity)]
        have : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp_pr.one_lt; nlinarith
      exact (((hasSum_geometric_of_lt_one (by positivity) hlt1).tendsto_sum_nat).comp
        (Filter.tendsto_add_atTop_nat 1)).mul (ih fun q hq ↦ hST q (Finset.mem_insert_of_mem hq))
  have hinv_le : (∏ p ∈ m.primeFactors, (1 - 1 / (p : ℝ) ^ 2)⁻¹) ≤ Real.pi ^ 2 / 8 :=
    le_of_tendsto (htend m.primeFactors hS_odd) (Filter.Eventually.of_forall fun E ↦
      prod_geom_odd_primes_le_oddZeta_two m.primeFactors hS_odd E)
  have hprod_pos : 0 < ∏ p ∈ m.primeFactors, (1 - 1 / (p : ℝ) ^ 2) :=
    Finset.prod_pos fun p hp ↦ by
      obtain ⟨hp_pr, _⟩ := hS_odd p hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pr.pos
      have : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp_pr.one_lt
      rw [sub_pos, div_lt_one (by positivity)]; nlinarith
  rw [Finset.prod_inv_distrib] at hinv_le
  rw [div_le_iff₀ (sq_pos_of_pos Real.pi_pos), hprod_eq]
  have hkey : 1 ≤ (∏ p ∈ m.primeFactors, (1 - 1 / (p : ℝ) ^ 2)) * (Real.pi ^ 2 / 8) := by
    have := mul_le_mul_of_nonneg_left hinv_le hprod_pos.le
    rwa [mul_inv_cancel₀ hprod_pos.ne'] at this
  nlinarith [sq_nonneg (m : ℝ)]

end Papers.arxiv_2306_11119
