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

public import PaperLib.Analysis.IntegralEquation.HilbertSchmidt
public import Papers.arxiv_2312_15775.BoundaryDensity

import PaperLib.Analysis.IntegralEquation.Compact

/-!
# Finite-Interval Momentum Operators and the Unperturbed Green's Kernel

Formalization of maximal and boundary-coupled first-order momentum operators on $L^2((0, 1);
\mathbb{C})$ with two nonlocal potentials $v_1, v_2 \in L^2((0, 1); \mathbb{C})$, Green's
integration-by-parts formula, domain density and formal symmetry, and the eigenvalues,
eigenfunctions, Green's kernel $g(x, y; z)$, and compact Hilbert–Schmidt resolvent operator of
the unperturbed quasi-periodic operator $A_\alpha = A(0, 0, \alpha)$ from Section 5 of
`arXiv:2312.15775v1`.

## Main declarations

* `Papers.«arxiv-2312.15775».unitPsi1`, `Papers.«arxiv-2312.15775».unitPsi2`,
  `Papers.«arxiv-2312.15775».unitMaxOp`, `Papers.«arxiv-2312.15775».greenFormula_unitMaxOp`.
* `Papers.«arxiv-2312.15775».unitNonlocalOp`, `Papers.«arxiv-2312.15775».unitAlphaOp`,
  `Papers.«arxiv-2312.15775».dense_unitNonlocalOp_domain`,
  `Papers.«arxiv-2312.15775».isFormalAdjoint_unitNonlocalOp`,
  `Papers.«arxiv-2312.15775».unitNonlocalOp_boundary_rewriting`.
* `Papers.«arxiv-2312.15775».unitAlphaEigval`, `Papers.«arxiv-2312.15775».unitAlphaEigfun`,
  `Papers.«arxiv-2312.15775».unitAlphaBeta`, `Papers.«arxiv-2312.15775».unitAlphaGreen`,
  `Papers.«arxiv-2312.15775».unitAlphaGreenKernel`,
  `Papers.«arxiv-2312.15775».unitAlphaResolventCLM`,
  `Papers.«arxiv-2312.15775».isCompactOperator_unitAlphaResolventCLM`,
  `Papers.«arxiv-2312.15775».adjoint_unitAlphaResolventCLM`.

## Source correspondence

* Formalizes `paper_DN_en_05.tex` (`arXiv:2312.15775v1`, Section 5,
  lines 912–1028): `(21.1)`, Lemma `5.1` `(21.2)`, Definition `df5.2` `(21.3)`, Lemma `5.2`,
  Remark `rem5.1`, Theorem `2th1` `(21.4)`–`(21.10)` (kernel/eigenfunction part), and Remark
  `(21.11)`–`(21.12)`.
-/

public section

namespace Papers.arxiv_2312_15775

noncomputable section

open Complex Filter MeasureTheory Set intervalIntegral
open scoped ENNReal InnerProductSpace Interval Topology LinearPMap

private lemma exp_mul_exp_neg (a b : ℂ) : Complex.exp (a * b) * Complex.exp (-a * b) = 1 := by
  rw [← Complex.exp_add]; ring_nf; simp

private lemma star_exp_I_mul (α : ℝ) :
    star (Complex.exp (I * α)) = Complex.exp (-I * α) := by
  rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]

private lemma hasDerivAt_cexp_const_mul (c : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (c * s)) (c * Complex.exp (c * t)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ c * (s : ℂ)) c t := by
    simpa only [Complex.ofReal_one, mul_one] using (hasDerivAt_id' t).ofReal_comp.const_mul c
  simpa only [mul_comm _ c] using hlin.cexp

/-! ### Maximal operator `unitMaxOp` and Green's formula -/

section MaximalOperator

/-- Left nonlocal boundary functional `ψ ↦ ψ(0) - (i / 2) ⟨ψ, v₁⟩_{L²}` on `H¹(0, 1)`. -/
def unitPsi1 (v₁ : L2Unit) : h1UnitSubmodule →ₗ[ℂ] ℂ where
  toFun ψ := unitTrace0 ψ - (I / 2) * ⟪v₁, (ψ : L2Unit)⟫_ℂ
  map_add' ψ₁ ψ₂ := by simp only [map_add, Submodule.coe_add, inner_add_right]; ring
  map_smul' c ψ := by
    simp only [map_smul, smul_eq_mul, Submodule.coe_smul, inner_smul_right, RingHom.id_apply]; ring

/-- Definitional unfolding of `unitPsi1`. -/
theorem unitPsi1_def (v₁ : L2Unit) (ψ : h1UnitSubmodule) :
    unitPsi1 v₁ ψ = unitTrace0 ψ - (I / 2) * ⟪v₁, (ψ : L2Unit)⟫_ℂ := by rfl

@[simp, grind =] theorem unitPsi1_zero (ψ : h1UnitSubmodule) :
    unitPsi1 0 ψ = unitTrace0 ψ := by simp [unitPsi1_def]

/-- Right nonlocal boundary functional `ψ ↦ ψ(1) + (i / 2) ⟨ψ, v₂⟩_{L²}` on `H¹(0, 1)`. -/
def unitPsi2 (v₂ : L2Unit) : h1UnitSubmodule →ₗ[ℂ] ℂ where
  toFun ψ := unitTrace1 ψ + (I / 2) * ⟪v₂, (ψ : L2Unit)⟫_ℂ
  map_add' ψ₁ ψ₂ := by simp only [map_add, Submodule.coe_add, inner_add_right]; ring
  map_smul' c ψ := by
    simp only [map_smul, smul_eq_mul, Submodule.coe_smul, inner_smul_right, RingHom.id_apply]; ring

/-- Definitional unfolding of `unitPsi2`. -/
theorem unitPsi2_def (v₂ : L2Unit) (ψ : h1UnitSubmodule) :
    unitPsi2 v₂ ψ = unitTrace1 ψ + (I / 2) * ⟪v₂, (ψ : L2Unit)⟫_ℂ := by rfl

@[simp, grind =] theorem unitPsi2_zero (ψ : h1UnitSubmodule) :
    unitPsi2 0 ψ = unitTrace1 ψ := by simp [unitPsi2_def]

/-- Maximal finite-interval momentum operator `A(v₁, v₂)` on `H¹(0, 1)` with two nonlocal
potentials `v₁, v₂ ∈ L²((0, 1); ℂ)`. -/
def unitMaxOp (v₁ v₂ : L2Unit) : h1UnitSubmodule →ₗ[ℂ] L2Unit where
  toFun ψ := I • unitWeakDeriv ψ + unitPsi1 v₁ ψ • v₁ + unitPsi2 v₂ ψ • v₂
  map_add' ψ₁ ψ₂ := by simp only [map_add, smul_add, add_smul]; abel
  map_smul' c ψ := by
    simp only [map_smul, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]; ring_nf

/-- Definitional unfolding of `unitMaxOp`. -/
theorem unitMaxOp_def (v₁ v₂ : L2Unit) (ψ : h1UnitSubmodule) :
    unitMaxOp v₁ v₂ ψ =
      I • unitWeakDeriv ψ +
        (unitTrace0 ψ - (I / 2) * ⟪v₁, (ψ : L2Unit)⟫_ℂ) • v₁ +
        (unitTrace1 ψ + (I / 2) * ⟪v₂, (ψ : L2Unit)⟫_ℂ) • v₂ := by rfl

/-- Evaluation of `unitMaxOp` in terms of `unitPsi1` and `unitPsi2`. -/
theorem unitMaxOp_eq_unitPsi (v₁ v₂ : L2Unit) (ψ : h1UnitSubmodule) :
    unitMaxOp v₁ v₂ ψ =
      I • unitWeakDeriv ψ + unitPsi1 v₁ ψ • v₁ + unitPsi2 v₂ ψ • v₂ := by rfl

@[simp, grind =] theorem unitMaxOp_zero (ψ : h1UnitSubmodule) :
    unitMaxOp 0 0 ψ = I • unitWeakDeriv ψ := by simp [unitMaxOp_def]

/-- **Green's formula for `unitMaxOp`**: sesquilinear integration-by-parts identity with nonlocal
boundary potentials `v₁, v₂ ∈ L²((0, 1); ℂ)`. -/
theorem greenFormula_unitMaxOp (v₁ v₂ : L2Unit) (ψ φ : h1UnitSubmodule) :
    ⟪(φ : L2Unit), unitMaxOp v₁ v₂ ψ⟫_ℂ - ⟪unitMaxOp v₁ v₂ φ, (ψ : L2Unit)⟫_ℂ =
      I * ((unitTrace1 ψ + I * ⟪v₂, (ψ : L2Unit)⟫_ℂ) *
          star (unitTrace1 φ + I * ⟪v₂, (φ : L2Unit)⟫_ℂ) -
        (unitTrace0 ψ - I * ⟪v₁, (ψ : L2Unit)⟫_ℂ) *
          star (unitTrace0 φ - I * ⟪v₁, (φ : L2Unit)⟫_ℂ)) := by
  rw [unitMaxOp_def, unitMaxOp_def]
  have h1 : ⟪(φ : L2Unit), v₁⟫_ℂ = star ⟪v₁, (φ : L2Unit)⟫_ℂ := (inner_conj_symm _ _).symm
  have h2 : ⟪(φ : L2Unit), v₂⟫_ℂ = star ⟪v₂, (φ : L2Unit)⟫_ℂ := (inner_conj_symm _ _).symm
  have hdiff :
      ⟪(φ : L2Unit), I • unitWeakDeriv ψ + (unitTrace0 ψ - I / 2 * ⟪v₁, ↑ψ⟫_ℂ) • v₁ +
          (unitTrace1 ψ + I / 2 * ⟪v₂, ↑ψ⟫_ℂ) • v₂⟫_ℂ -
        ⟪I • unitWeakDeriv φ + (unitTrace0 φ - I / 2 * ⟪v₁, ↑φ⟫_ℂ) • v₁ +
          (unitTrace1 φ + I / 2 * ⟪v₂, ↑φ⟫_ℂ) • v₂, (ψ : L2Unit)⟫_ℂ =
        (⟪(φ : L2Unit), I • unitWeakDeriv ψ⟫_ℂ - ⟪I • unitWeakDeriv φ, (ψ : L2Unit)⟫_ℂ) +
          ((unitTrace0 ψ - I / 2 * ⟪v₁, ↑ψ⟫_ℂ) * star ⟪v₁, (φ : L2Unit)⟫_ℂ -
            star (unitTrace0 φ - I / 2 * ⟪v₁, ↑φ⟫_ℂ) * ⟪v₁, (ψ : L2Unit)⟫_ℂ) +
          ((unitTrace1 ψ + I / 2 * ⟪v₂, ↑ψ⟫_ℂ) * star ⟪v₂, (φ : L2Unit)⟫_ℂ -
            star (unitTrace1 φ + I / 2 * ⟪v₂, ↑φ⟫_ℂ) * ⟪v₂, (ψ : L2Unit)⟫_ℂ) := by
    simp only [inner_add_right, inner_add_left, inner_smul_right, inner_smul_left, h1, h2,
      ← Complex.star_def]
    ring
  rw [hdiff, greenFormulaUnit ψ φ]
  simp only [Complex.star_def, map_add, map_sub, map_mul, map_div₀, Complex.conj_I, map_ofNat]
  apply Complex.ext <;> simp <;> ring

end MaximalOperator

/-! ### Boundary-coupled operator `unitNonlocalOp` and `unitAlphaOp` -/

section NonlocalOperator

/-- Boundary-coupled momentum operator `A(v₁, v₂, α)` on `L²((0, 1); ℂ)` restricting
`unitMaxOp v₁ v₂` to functions satisfying
`ψ(1) + i ⟨ψ, v₂⟩_{L²} = e^{iα} (ψ(0) - i ⟨ψ, v₁⟩_{L²})`. -/
def unitNonlocalOp (v₁ v₂ : L2Unit) (α : ℝ) : L2Unit →ₗ.[ℂ] L2Unit where
  domain :=
    { carrier := {ψ : L2Unit | ∃ h : ψ ∈ h1UnitSubmodule,
        unitTrace1 ⟨ψ, h⟩ + I * ⟪v₂, ψ⟫_ℂ =
          Complex.exp (I * α) * (unitTrace0 ⟨ψ, h⟩ - I * ⟪v₁, ψ⟫_ℂ)}
      zero_mem' := ⟨h1UnitSubmodule.zero_mem, by
        change unitTrace1 0 + I * ⟪v₂, 0⟫_ℂ =
          Complex.exp (I * α) * (unitTrace0 0 - I * ⟪v₁, 0⟫_ℂ)
        simp⟩
      add_mem' := by
        rintro ψ₁ ψ₂ ⟨h₁, he₁⟩ ⟨h₂, he₂⟩
        refine ⟨h1UnitSubmodule.add_mem h₁ h₂, ?_⟩
        rw [show (⟨ψ₁ + ψ₂, h1UnitSubmodule.add_mem h₁ h₂⟩ : h1UnitSubmodule) =
            ⟨ψ₁, h₁⟩ + ⟨ψ₂, h₂⟩ from rfl, unitTrace1.map_add, unitTrace0.map_add,
          inner_add_right, inner_add_right]
        linear_combination he₁ + he₂
      smul_mem' := by
        rintro c ψ ⟨h, he⟩
        refine ⟨h1UnitSubmodule.smul_mem c h, ?_⟩
        rw [show (⟨c • ψ, h1UnitSubmodule.smul_mem c h⟩ : h1UnitSubmodule) =
            c • ⟨ψ, h⟩ from rfl, unitTrace1.map_smul, unitTrace0.map_smul,
          smul_eq_mul, smul_eq_mul, inner_smul_right, inner_smul_right]
        linear_combination c * he }
  toFun :=
    { toFun := fun ψ ↦ unitMaxOp v₁ v₂ ⟨(ψ : L2Unit), ψ.2.1⟩
      map_add' := fun ψ₁ ψ₂ ↦
        (congrArg (unitMaxOp v₁ v₂) (Subtype.ext (Submodule.coe_add ψ₁ ψ₂))).trans
          (map_add _ _ _)
      map_smul' := fun c ψ ↦ by
        dsimp only [RingHom.id_apply]
        exact (congrArg (unitMaxOp v₁ v₂) (Subtype.ext (Submodule.coe_smul c ψ))).trans
          (map_smul _ _ _) }

/-- Membership characterization for `(unitNonlocalOp v₁ v₂ α).domain`. -/
@[simp, grind =] theorem mem_unitNonlocalOp_domain_iff {v₁ v₂ : L2Unit} {α : ℝ} {ψ : L2Unit} :
    ψ ∈ (unitNonlocalOp v₁ v₂ α).domain ↔
      ∃ h : ψ ∈ h1UnitSubmodule,
        unitTrace1 ⟨ψ, h⟩ + I * ⟪v₂, ψ⟫_ℂ =
          Complex.exp (I * α) * (unitTrace0 ⟨ψ, h⟩ - I * ⟪v₁, ψ⟫_ℂ) := by
  rw [unitNonlocalOp]; rfl

/-- Every element of `(unitNonlocalOp v₁ v₂ α).domain` belongs to `H¹(0, 1)`. -/
theorem unitNonlocalOp_domain_le_h1 (v₁ v₂ : L2Unit) (α : ℝ) :
    (unitNonlocalOp v₁ v₂ α).domain ≤ h1UnitSubmodule := fun _ h ↦
  (mem_unitNonlocalOp_domain_iff.1 h).1

/-- Evaluation of `unitNonlocalOp v₁ v₂ α` via `unitMaxOp`. -/
theorem unitNonlocalOp_apply {v₁ v₂ : L2Unit} {α : ℝ}
    (ψ : (unitNonlocalOp v₁ v₂ α).domain) (hψ : (ψ : L2Unit) ∈ h1UnitSubmodule) :
    unitNonlocalOp v₁ v₂ α ψ = unitMaxOp v₁ v₂ ⟨(ψ : L2Unit), hψ⟩ := by
  unfold unitNonlocalOp; rfl

/-- Evaluation of `unitNonlocalOp v₁ v₂ α` on a function `ψ ∈ H¹(0, 1)`. -/
theorem unitNonlocalOp_apply_coe {v₁ v₂ : L2Unit} {α : ℝ} {ψ : h1UnitSubmodule}
    (hψ : (ψ : L2Unit) ∈ (unitNonlocalOp v₁ v₂ α).domain) :
    unitNonlocalOp v₁ v₂ α ⟨(ψ : L2Unit), hψ⟩ = unitMaxOp v₁ v₂ ψ := by
  unfold unitNonlocalOp; rfl

/-- Unperturbed quasi-periodic momentum operator `A_α = A(0, 0, α)` on `L²((0, 1); ℂ)`. -/
def unitAlphaOp (α : ℝ) : L2Unit →ₗ.[ℂ] L2Unit := unitNonlocalOp 0 0 α

/-- Definitional unfolding of `unitAlphaOp`. -/
theorem unitAlphaOp_def (α : ℝ) : unitAlphaOp α = unitNonlocalOp 0 0 α := by rfl

/-- Membership characterization for `(unitAlphaOp α).domain`. -/
@[simp, grind =] theorem mem_unitAlphaOp_domain_iff {α : ℝ} {ψ : L2Unit} :
    ψ ∈ (unitAlphaOp α).domain ↔
      ∃ h : ψ ∈ h1UnitSubmodule, unitTrace1 ⟨ψ, h⟩ = Complex.exp (I * α) * unitTrace0 ⟨ψ, h⟩ := by
  simp [unitAlphaOp_def]

/-- Evaluation of `unitAlphaOp α` via `unitWeakDeriv`. -/
theorem unitAlphaOp_apply {α : ℝ} (ψ : (unitAlphaOp α).domain)
    (hψ : (ψ : L2Unit) ∈ h1UnitSubmodule) :
    unitAlphaOp α ψ = I • unitWeakDeriv ⟨(ψ : L2Unit), hψ⟩ := by
  have h := unitNonlocalOp_apply (v₁ := 0) (v₂ := 0) (α := α)
    ⟨(ψ : L2Unit), by rw [← unitAlphaOp_def]; exact ψ.2⟩ hψ
  rw [unitMaxOp_zero] at h
  exact h

/-- Evaluation of `unitAlphaOp α` on `ψ ∈ H¹(0, 1)`. -/
theorem unitAlphaOp_apply_coe {α : ℝ} {ψ : h1UnitSubmodule}
    (hψ : (ψ : L2Unit) ∈ (unitAlphaOp α).domain) :
    unitAlphaOp α ⟨(ψ : L2Unit), hψ⟩ = I • unitWeakDeriv ψ :=
  unitAlphaOp_apply ⟨(ψ : L2Unit), hψ⟩ ψ.2

/-- The domain of `unitNonlocalOp v₁ v₂ α` is dense in `L²((0, 1); ℂ)`. -/
theorem dense_unitNonlocalOp_domain (v₁ v₂ : L2Unit) (α : ℝ) :
    Dense ((unitNonlocalOp v₁ v₂ α).domain : Set L2Unit) := by
  refine (dense_h1UnitSubmodule_ker_two_trace (I • innerSL ℂ v₁) (-(I • innerSL ℂ v₂))).mono ?_
  rintro ψ ⟨hψ, h0, h1⟩
  refine mem_unitNonlocalOp_domain_iff.2 ⟨hψ, ?_⟩
  have h0' : unitTrace0 ⟨ψ, hψ⟩ - I * ⟪v₁, ψ⟫_ℂ = 0 := sub_eq_zero.2 (by simpa using h0)
  have h1' : unitTrace1 ⟨ψ, hψ⟩ + I * ⟪v₂, ψ⟫_ℂ = 0 := add_eq_zero_iff_eq_neg.2 (by simpa using h1)
  rw [h0', h1', mul_zero]

/-- The operator `unitNonlocalOp v₁ v₂ α` is symmetric (formally self-adjoint). -/
theorem isFormalAdjoint_unitNonlocalOp (v₁ v₂ : L2Unit) (α : ℝ) :
    (unitNonlocalOp v₁ v₂ α).IsFormalAdjoint (unitNonlocalOp v₁ v₂ α) := by
  intro ψ φ
  obtain ⟨hψ1, hbcψ⟩ := (mem_unitNonlocalOp_domain_iff).1 ψ.2
  obtain ⟨hφ1, hbcφ⟩ := (mem_unitNonlocalOp_domain_iff).1 φ.2
  let ψH : h1UnitSubmodule := ⟨(ψ : L2Unit), hψ1⟩
  let φH : h1UnitSubmodule := ⟨(φ : L2Unit), hφ1⟩
  have hgr := greenFormula_unitMaxOp v₁ v₂ φH ψH
  rw [← unitNonlocalOp_apply ψ hψ1, ← unitNonlocalOp_apply φ hφ1, hbcψ, hbcφ] at hgr
  have hunit : Complex.exp (I * α) * star (Complex.exp (I * α)) = 1 := by
    rw [star_exp_I_mul, exp_mul_exp_neg]
  have hzero : Complex.exp (I * α) * (unitTrace0 φH - I * ⟪v₁, (φ : L2Unit)⟫_ℂ) *
        star (Complex.exp (I * α) * (unitTrace0 ψH - I * ⟪v₁, (ψ : L2Unit)⟫_ℂ)) -
      (unitTrace0 φH - I * ⟪v₁, (φ : L2Unit)⟫_ℂ) *
        star (unitTrace0 ψH - I * ⟪v₁, (ψ : L2Unit)⟫_ℂ) = 0 := by
    rw [star_mul, mul_comm (star (unitTrace0 ψH - I * ⟪v₁, (ψ : L2Unit)⟫_ℂ))
      (star (Complex.exp (I * α)))]
    calc Complex.exp (I * α) * (unitTrace0 φH - I * ⟪v₁, (φ : L2Unit)⟫_ℂ) *
            (star (Complex.exp (I * α)) * star (unitTrace0 ψH - I * ⟪v₁, (ψ : L2Unit)⟫_ℂ)) -
          (unitTrace0 φH - I * ⟪v₁, (φ : L2Unit)⟫_ℂ) *
            star (unitTrace0 ψH - I * ⟪v₁, (ψ : L2Unit)⟫_ℂ)
        = (Complex.exp (I * α) * star (Complex.exp (I * α)) - 1) *
            ((unitTrace0 φH - I * ⟪v₁, (φ : L2Unit)⟫_ℂ) *
              star (unitTrace0 ψH - I * ⟪v₁, (ψ : L2Unit)⟫_ℂ)) := by ring
      _ = 0 := by rw [hunit, sub_self, zero_mul]
  rw [hzero, mul_zero, sub_eq_zero] at hgr
  exact hgr.symm

/-- Rewriting of the nonlocal boundary condition in terms of the jump `ψ(1) - e^{iα} ψ(0)` and
the boundary functionals `unitPsi1`, `unitPsi2`. -/
theorem unitNonlocalOp_boundary_rewriting {v₁ v₂ : L2Unit} {α : ℝ}
    {ψ : h1UnitSubmodule} (hψ : (ψ : L2Unit) ∈ (unitNonlocalOp v₁ v₂ α).domain) :
    unitTrace1 ψ - Complex.exp (I * α) * unitTrace0 ψ =
        -I * (⟪v₂, (ψ : L2Unit)⟫_ℂ + Complex.exp (I * α) * ⟪v₁, (ψ : L2Unit)⟫_ℂ) ∧
      -I * (⟪v₂, (ψ : L2Unit)⟫_ℂ + Complex.exp (I * α) * ⟪v₁, (ψ : L2Unit)⟫_ℂ) =
        2 * (unitPsi2 v₂ ψ - Complex.exp (I * α) * unitPsi1 v₁ ψ) := by
  obtain ⟨_, hbc⟩ := (mem_unitNonlocalOp_domain_iff).1 hψ
  have hbc' : unitTrace1 ψ + I * ⟪v₂, (ψ : L2Unit)⟫_ℂ =
      Complex.exp (I * α) * (unitTrace0 ψ - I * ⟪v₁, (ψ : L2Unit)⟫_ℂ) := hbc
  constructor
  · linear_combination hbc'
  · rw [unitPsi1_def, unitPsi2_def]; linear_combination -2 * hbc'

/-- Equivalence between the canonical boundary condition and its boundary-functional form. -/
theorem unitNonlocal_boundary_iff_unitPsi (v₁ v₂ : L2Unit) (α : ℝ) (ψ : h1UnitSubmodule) :
    unitTrace1 ψ + I * ⟪v₂, (ψ : L2Unit)⟫_ℂ =
        Complex.exp (I * α) * (unitTrace0 ψ - I * ⟪v₁, (ψ : L2Unit)⟫_ℂ) ↔
      unitTrace1 ψ - Complex.exp (I * α) * unitTrace0 ψ =
        2 * (unitPsi2 v₂ ψ - Complex.exp (I * α) * unitPsi1 v₁ ψ) := by
  rw [unitPsi1_def, unitPsi2_def]
  constructor <;> intro h <;> linear_combination -h

end NonlocalOperator

/-! ### Eigenvalues, eigenfunctions, and Green's kernel of `unitAlphaOp` -/

section AlphaKernel

/-- Eigenvalue `λ_n = -α + 2π n` (`n : ℤ`) of `unitAlphaOp α`. -/
@[expose] def unitAlphaEigval (α : ℝ) (n : ℤ) : ℝ := -α + 2 * Real.pi * n

/-- Definitional unfolding of `unitAlphaEigval`. -/
theorem unitAlphaEigval_def (α : ℝ) (n : ℤ) :
    unitAlphaEigval α n = -α + 2 * Real.pi * n := by rfl

/-- Distinct integer indices give distinct eigenvalues `unitAlphaEigval α n`. -/
theorem unitAlphaEigval_injective (α : ℝ) : Function.Injective (unitAlphaEigval α) := by
  intro m n hmn
  dsimp [unitAlphaEigval] at hmn
  exact Int.cast_injective (mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero)
    (by linarith : 2 * Real.pi * (m : ℝ) = 2 * Real.pi * (n : ℝ)))

private def unitAlphaEigfunFun (α : ℝ) (n : ℤ) (x : ℝ) : ℂ :=
  Complex.exp (-I * (unitAlphaEigval α n : ℂ) * x)

private lemma continuous_unitAlphaEigfunFun (α : ℝ) (n : ℤ) :
    Continuous (unitAlphaEigfunFun α n) := by
  unfold unitAlphaEigfunFun; fun_prop

/-- Normalized eigenfunction `x ↦ exp (-i λ_n x)` in `L²((0, 1); ℂ)` of `unitAlphaOp α`. -/
def unitAlphaEigfun (α : ℝ) (n : ℤ) : L2Unit :=
  (unitMemLp_of_continuousOn (continuous_unitAlphaEigfunFun α n).continuousOn).toLp
    (unitAlphaEigfunFun α n)

/-- `unitAlphaEigfun α n` agrees a.e. on `(0, 1)` with `x ↦ exp (-i λ_n x)`. -/
theorem coeFn_unitAlphaEigfun (α : ℝ) (n : ℤ) :
    (unitAlphaEigfun α n : ℝ → ℂ) =ᵐ[unitMeasure]
      fun x ↦ Complex.exp (-I * (unitAlphaEigval α n : ℂ) * x) :=
  (unitMemLp_of_continuousOn (continuous_unitAlphaEigfunFun α n).continuousOn).coeFn_toLp

/-- Every eigenfunction `unitAlphaEigfun α n` has unit `L²` norm. -/
theorem norm_unitAlphaEigfun (α : ℝ) (n : ℤ) : ‖unitAlphaEigfun α n‖ = 1 := by
  have hinner : ⟪unitAlphaEigfun α n, unitAlphaEigfun α n⟫_ℂ = 1 := by
    rw [← unitIntegral_mul_star_eq_inner, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo]
    have hae : (fun x : ℝ ↦ (unitAlphaEigfun α n : ℝ → ℂ) x *
          star ((unitAlphaEigfun α n : ℝ → ℂ) x)) =ᵐ[unitMeasure] fun _ ↦ (1 : ℂ) := by
      filter_upwards [coeFn_unitAlphaEigfun α n] with x hx
      rw [hx, Complex.star_def, Complex.mul_conj', Complex.norm_exp,
        show (-I * (unitAlphaEigval α n : ℂ) * x).re = 0 by simp]
      simp
    rw [integral_congr_ae hae, MeasureTheory.integral_const]
    simp [Measure.real, Real.volume_Ioo]
  have hsq : ‖unitAlphaEigfun α n‖ ^ 2 = 1 := Complex.ofReal_injective <| by
    simpa [inner_self_eq_norm_sq_to_K] using hinner
  nlinarith [norm_nonneg (unitAlphaEigfun α n)]

/-- Every eigenfunction `unitAlphaEigfun α n` is nonzero. -/
theorem unitAlphaEigfun_ne_zero (α : ℝ) (n : ℤ) : unitAlphaEigfun α n ≠ 0 := by
  intro h0
  have hn := norm_unitAlphaEigfun α n
  rw [h0, norm_zero] at hn
  norm_num at hn

private lemma hasDerivAt_unitAlphaEigfunFun (α : ℝ) (n : ℤ) (t : ℝ) :
    HasDerivAt (unitAlphaEigfunFun α n)
      ((-I * (unitAlphaEigval α n : ℂ)) * unitAlphaEigfunFun α n t) t :=
  hasDerivAt_cexp_const_mul (-I * (unitAlphaEigval α n : ℂ)) t

/-- Every eigenfunction `unitAlphaEigfun α n` belongs to `H¹(0, 1)`. -/
theorem unitAlphaEigfun_mem_h1UnitSubmodule (α : ℝ) (n : ℤ) :
    unitAlphaEigfun α n ∈ h1UnitSubmodule :=
  isInH1Unit_of_hasDerivAt_off_countable (continuous_unitAlphaEigfunFun α n).continuousOn
    countable_empty (fun t _ ↦ hasDerivAt_unitAlphaEigfunFun α n t)
    (unitMemLp_of_continuousOn
      (continuous_const.mul (continuous_unitAlphaEigfunFun α n)).continuousOn)

/-- Every eigenfunction `unitAlphaEigfun α n` belongs to `(unitAlphaOp α).domain`. -/
theorem unitAlphaEigfun_mem_domain (α : ℝ) (n : ℤ) :
    unitAlphaEigfun α n ∈ (unitAlphaOp α).domain := by
  rw [mem_unitAlphaOp_domain_iff]
  refine ⟨unitAlphaEigfun_mem_h1UnitSubmodule α n, ?_⟩
  rw [unitTrace0_eq_of_continuousOn_ae_eq _ (continuous_unitAlphaEigfunFun α n).continuousOn
      (coeFn_unitAlphaEigfun α n),
    unitTrace1_eq_of_continuousOn_ae_eq _ (continuous_unitAlphaEigfunFun α n).continuousOn
      (coeFn_unitAlphaEigfun α n)]
  simp only [unitAlphaEigfunFun, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
    Complex.ofReal_one, unitAlphaEigval_def]
  have hexp : -I * ((-α + 2 * Real.pi * (n : ℝ) : ℝ) : ℂ) =
      I * (α : ℂ) + ((-n : ℤ) : ℂ) * (2 * Real.pi * I) := by push_cast; ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Eigenvalue equation `A_α ψ_n = λ_n ψ_n` for `unitAlphaEigfun α n`. -/
theorem unitAlphaOp_unitAlphaEigfun (α : ℝ) (n : ℤ) :
    unitAlphaOp α ⟨unitAlphaEigfun α n, unitAlphaEigfun_mem_domain α n⟩ =
      (unitAlphaEigval α n : ℂ) • unitAlphaEigfun α n := by
  have hψ := unitAlphaEigfun_mem_h1UnitSubmodule α n
  rw [unitAlphaOp_apply _ hψ]
  have hmem_d : MemLp (fun t ↦ (-I * (unitAlphaEigval α n : ℂ)) * unitAlphaEigfunFun α n t) 2
      unitMeasure :=
    unitMemLp_of_continuousOn
      (continuous_const.mul (continuous_unitAlphaEigfunFun α n)).continuousOn
  have hw := unitWeakDeriv_of_hasDerivAt_off_countable
    (continuous_unitAlphaEigfunFun α n).continuousOn countable_empty
    (fun t _ ↦ hasDerivAt_unitAlphaEigfunFun α n t) hmem_d
  have hcast : (⟨(unitAlphaEigfun α n : L2Unit), hψ⟩ : h1UnitSubmodule) =
      ⟨(unitMemLp_of_continuousOn (continuous_unitAlphaEigfunFun α n).continuousOn).toLp
          (unitAlphaEigfunFun α n),
        isInH1Unit_of_hasDerivAt_off_countable (continuous_unitAlphaEigfunFun α n).continuousOn
          countable_empty (fun t _ ↦ hasDerivAt_unitAlphaEigfunFun α n t) hmem_d⟩ :=
    Subtype.ext rfl
  rw [hcast, hw]
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_smul I (hmem_d.toLp _), hmem_d.coeFn_toLp,
    Lp.coeFn_smul (unitAlphaEigval α n : ℂ) (unitAlphaEigfun α n),
    coeFn_unitAlphaEigfun α n] with x h1 h2 h3 h4
  rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3, Pi.smul_apply, smul_eq_mul, h4]
  dsimp only [unitAlphaEigfunFun]
  calc I * (-I * (unitAlphaEigval α n : ℂ) *
          Complex.exp (-I * (unitAlphaEigval α n : ℂ) * x))
      = -(I * I) * ((unitAlphaEigval α n : ℂ) *
          Complex.exp (-I * (unitAlphaEigval α n : ℂ) * x)) := by ring
    _ = (unitAlphaEigval α n : ℂ) *
          Complex.exp (-I * (unitAlphaEigval α n : ℂ) * x) := by rw [Complex.I_mul_I]; ring

/-- Every `λ_n = -α + 2π n` belongs to the point spectrum of `unitAlphaOp α`. -/
theorem unitAlphaEigval_mem_pointSpectrum (α : ℝ) (n : ℤ) :
    (unitAlphaEigval α n : ℂ) ∈ (unitAlphaOp α).pointSpectrum :=
  ⟨⟨unitAlphaEigfun α n, unitAlphaEigfun_mem_domain α n⟩,
    unitAlphaEigfun_ne_zero α n, unitAlphaOp_unitAlphaEigfun α n⟩

/-- Characteristic equation `e^{-iz} = e^{iα} ↔ ∃ n : ℤ, z = -α + 2π n`. -/
theorem exp_neg_I_mul_eq_exp_I_mul_iff (z : ℂ) (α : ℝ) :
    Complex.exp (-I * z) = Complex.exp (I * α) ↔
      ∃ n : ℤ, z = (unitAlphaEigval α n : ℂ) := by
  rw [Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨-n, ?_⟩
    have hmul := congrArg (I * ·) hn
    rw [show I * (-I * z) = z by linear_combination -z * Complex.I_mul_I] at hmul
    rw [hmul, unitAlphaEigval_def]
    push_cast
    calc I * (I * (α : ℂ) + (n : ℂ) * (2 * Real.pi * I))
        = (I * I) * (α : ℂ) + (I * I) * (2 * Real.pi * (n : ℂ)) := by ring
      _ = -(α : ℂ) + 2 * Real.pi * (-(n : ℂ)) := by rw [Complex.I_mul_I]; ring
  · rintro ⟨n, rfl⟩
    refine ⟨-n, ?_⟩
    rw [unitAlphaEigval_def]; push_cast; ring

/-- Characteristic equation `e^{-iz} - e^{iα} = 0 ↔ ∃ n : ℤ, z = -α + 2π n`. -/
theorem exp_neg_I_mul_sub_exp_I_mul_eq_zero_iff (z : ℂ) (α : ℝ) :
    Complex.exp (-I * z) - Complex.exp (I * α) = 0 ↔
      ∃ n : ℤ, z = (unitAlphaEigval α n : ℂ) := by
  rw [sub_eq_zero, exp_neg_I_mul_eq_exp_I_mul_iff]

/-- Every nonreal scalar `z` avoids the boundary-condition poles `e^{-iz} = e^{iα}`. -/
theorem exp_neg_I_mul_sub_exp_I_mul_ne_zero_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) (α : ℝ) :
    Complex.exp (-I * z) - Complex.exp (I * α) ≠ 0 := by
  rw [ne_eq, exp_neg_I_mul_sub_exp_I_mul_eq_zero_iff]
  rintro ⟨n, rfl⟩
  simp at hz

/-- Away from `λ_n = -α + 2π n`, `e^{-iz} - e^{iα} ≠ 0`. -/
theorem exp_sub_exp_ne_zero_of_forall_ne {z : ℂ} {α : ℝ}
    (hz : ∀ n : ℤ, z ≠ (unitAlphaEigval α n : ℂ)) :
    Complex.exp (-I * z) - Complex.exp (I * α) ≠ 0 := by
  rw [ne_eq, exp_neg_I_mul_sub_exp_I_mul_eq_zero_iff]; exact not_exists.2 hz

/-- Green-kernel boundary coefficient `β(z, α) = i e^{-iz} / (e^{-iz} - e^{iα})`. -/
def unitAlphaBeta (z : ℂ) (α : ℝ) : ℂ :=
  I * Complex.exp (-I * z) / (Complex.exp (-I * z) - Complex.exp (I * α))

/-- Definitional unfolding of `unitAlphaBeta`. -/
theorem unitAlphaBeta_def (z : ℂ) (α : ℝ) :
    unitAlphaBeta z α =
      I * Complex.exp (-I * z) / (Complex.exp (-I * z) - Complex.exp (I * α)) := by rfl

/-- Explicit resolvent Green's kernel `g(x, y; z)` for `unitAlphaOp α`. -/
def unitAlphaGreen (z : ℂ) (α : ℝ) (x y : ℝ) : ℂ :=
  Complex.exp (-I * z * (x - y)) * (-I * (if y < x then (1 : ℂ) else 0) + unitAlphaBeta z α)

/-- Definitional unfolding of `unitAlphaGreen`. -/
theorem unitAlphaGreen_def (z : ℂ) (α : ℝ) (x y : ℝ) :
    unitAlphaGreen z α x y =
      Complex.exp (-I * z * (x - y)) *
        (-I * (if y < x then (1 : ℂ) else 0) + unitAlphaBeta z α) := by rfl

/-- Left endpoint identity `g(0, y; z) = β(z, α) e^{izy}` for `y ≥ 0`. -/
theorem unitAlphaGreen_zero_eq (z : ℂ) (α : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    unitAlphaGreen z α 0 y = unitAlphaBeta z α * Complex.exp (I * z * y) := by
  rw [unitAlphaGreen_def, show -I * z * ((0 : ℝ) - (y : ℝ)) = I * z * (y : ℂ) by simp]
  simp [not_lt.2 hy, mul_comm]

private lemma neg_I_add_unitAlphaBeta {z : ℂ} {α : ℝ}
    (hz : Complex.exp (-I * z) - Complex.exp (I * α) ≠ 0) :
    -I + unitAlphaBeta z α =
      Complex.exp (I * α) * Complex.exp (I * z) * unitAlphaBeta z α := by
  have hdiv : unitAlphaBeta z α * (Complex.exp (-I * z) - Complex.exp (I * α)) =
      I * Complex.exp (-I * z) := by rw [unitAlphaBeta_def, div_mul_cancel₀ _ hz]
  refine mul_right_cancel₀ hz ?_
  rw [add_mul, mul_assoc (Complex.exp (I * α) * Complex.exp (I * z)), hdiv]
  linear_combination -(I * Complex.exp (I * α)) * exp_mul_exp_neg I z

/-- Right endpoint identity `g(1, y; z) = e^{iα} β(z, α) e^{izy}` for `y < 1` away from the
poles of `β`. -/
theorem unitAlphaGreen_one_eq {z : ℂ} {α : ℝ}
    (hz : Complex.exp (-I * z) - Complex.exp (I * α) ≠ 0) {y : ℝ} (hy : y < 1) :
    unitAlphaGreen z α 1 y =
      Complex.exp (I * α) * unitAlphaBeta z α * Complex.exp (I * z * y) := by
  rw [unitAlphaGreen_def]
  simp only [hy, ↓reduceIte, mul_one, neg_I_add_unitAlphaBeta hz]
  have hexp : Complex.exp (-I * z * ((1 : ℝ) - (y : ℝ))) * Complex.exp (I * z) =
      Complex.exp (I * z * (y : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; simp; ring
  calc Complex.exp (-I * z * ((1 : ℝ) - (y : ℝ))) *
        (Complex.exp (I * α) * Complex.exp (I * z) * unitAlphaBeta z α)
      = Complex.exp (I * α) * unitAlphaBeta z α *
          (Complex.exp (-I * z * ((1 : ℝ) - (y : ℝ))) * Complex.exp (I * z)) := by ring
    _ = Complex.exp (I * α) * unitAlphaBeta z α * Complex.exp (I * z * (y : ℂ)) := by rw [hexp]

/-- Boundary relation `g(1, y; z) = e^{iα} g(0, y; z) = e^{iα} β(z, α) e^{izy}` for `y ∈ [0, 1)`
away from the poles of `β` (`(21.11)`). -/
theorem unitAlphaGreen_one_eq_mul_zero {z : ℂ} {α : ℝ}
    (hz : Complex.exp (-I * z) - Complex.exp (I * α) ≠ 0)
    {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    unitAlphaGreen z α 1 y = Complex.exp (I * α) * unitAlphaGreen z α 0 y ∧
      Complex.exp (I * α) * unitAlphaGreen z α 0 y =
        Complex.exp (I * α) * unitAlphaBeta z α * Complex.exp (I * z * y) := by
  rw [unitAlphaGreen_one_eq hz hy1, unitAlphaGreen_zero_eq z α hy0]
  exact ⟨by ring, by ring⟩

private lemma star_unitAlphaBeta {z : ℂ} {α : ℝ}
    (hz : Complex.exp (-I * z) - Complex.exp (I * α) ≠ 0) :
    star (unitAlphaBeta z α) = unitAlphaBeta (star z) α - I := by
  have hneg : Complex.exp (I * star z) * Complex.exp (-I * star z) = 1 :=
    exp_mul_exp_neg I (star z)
  have hal : Complex.exp (I * (α : ℂ)) * Complex.exp (-I * (α : ℂ)) = 1 :=
    exp_mul_exp_neg I (α : ℂ)
  have hz1 : Complex.exp (I * z) * Complex.exp (-I * z) = 1 := exp_mul_exp_neg I z
  have hden_star : Complex.exp (-I * star z) - Complex.exp (I * α) ≠ 0 := by
    intro h0
    have hcs := congrArg star h0
    have hs1 : star (Complex.exp (-I * star z)) = Complex.exp (I * z) := by
      rw [Complex.star_def, ← Complex.exp_conj]; simp [Complex.conj_I]
    rw [star_sub, star_zero, hs1, star_exp_I_mul] at hcs
    have hmul : Complex.exp (-I * z) - Complex.exp (I * α) = 0 := by
      calc Complex.exp (-I * z) - Complex.exp (I * α)
          = Complex.exp (-I * z) * (Complex.exp (I * (α : ℂ)) * Complex.exp (-I * (α : ℂ))) -
              (Complex.exp (I * z) * Complex.exp (-I * z)) * Complex.exp (I * α) := by
            rw [hal, hz1, mul_one, one_mul]
        _ = -(Complex.exp (-I * z) * Complex.exp (I * α)) *
              (Complex.exp (I * z) - Complex.exp (-I * (α : ℂ))) := by ring
        _ = 0 := by rw [hcs, mul_zero]
    exact hz hmul
  have hden_ne : Complex.exp (I * star z) - Complex.exp (-I * (α : ℂ)) ≠ 0 := by
    intro h0
    have heq : Complex.exp (I * α) - Complex.exp (-I * star z) = 0 := by
      calc Complex.exp (I * α) - Complex.exp (-I * star z)
          = (Complex.exp (I * star z) * Complex.exp (-I * star z)) * Complex.exp (I * α) -
              Complex.exp (-I * star z) *
                (Complex.exp (I * (α : ℂ)) * Complex.exp (-I * (α : ℂ))) := by
            rw [hneg, hal, one_mul, mul_one]
        _ = Complex.exp (-I * star z) * Complex.exp (I * α) *
              (Complex.exp (I * star z) - Complex.exp (-I * (α : ℂ))) := by ring
        _ = 0 := by rw [h0, mul_zero]
    exact hden_star (neg_eq_zero.1 (by linear_combination heq))
  have hstep : unitAlphaBeta (star z) α - I =
      I * Complex.exp (I * α) / (Complex.exp (-I * star z) - Complex.exp (I * α)) := by
    refine mul_right_cancel₀ hden_star ?_
    rw [sub_mul, unitAlphaBeta_def, div_mul_cancel₀ _ hden_star, div_mul_cancel₀ _ hden_star]
    ring
  have hstar_val : star (unitAlphaBeta z α) = (-I * Complex.exp (I * star z)) /
      (Complex.exp (I * star z) - Complex.exp (-I * (α : ℂ))) := by
    rw [unitAlphaBeta_def]
    simp only [Complex.star_def, map_div₀, map_mul, map_sub, Complex.conj_I, ← Complex.exp_conj,
      Complex.conj_ofReal, map_neg, neg_neg, neg_mul]
  rw [hstar_val, hstep, div_eq_div_iff hden_ne hden_star]
  calc (-I * Complex.exp (I * star z)) * (Complex.exp (-I * star z) - Complex.exp (I * α))
      = -I * (Complex.exp (I * star z) * Complex.exp (-I * star z)) +
          I * Complex.exp (I * star z) * Complex.exp (I * α) := by ring
    _ = -I * (Complex.exp (I * (α : ℂ)) * Complex.exp (-I * (α : ℂ))) +
          I * Complex.exp (I * star z) * Complex.exp (I * α) := by rw [hneg, hal]
    _ = I * Complex.exp (I * α) * (Complex.exp (I * star z) - Complex.exp (-I * (α : ℂ))) := by
        ring

/-- Kernel adjoint symmetry `star (g(y, x; z)) = g(x, y; star z)` for `x ≠ y` away from the
poles of `β` (`(21.12)`). -/
theorem star_unitAlphaGreen_swap {z : ℂ} {α : ℝ}
    (hz : Complex.exp (-I * z) - Complex.exp (I * α) ≠ 0) {x y : ℝ} (hxy : x ≠ y) :
    star (unitAlphaGreen z α y x) = unitAlphaGreen (star z) α x y := by
  rw [unitAlphaGreen_def, unitAlphaGreen_def, star_mul, mul_comm, star_add, star_mul]
  have hexp_star : star (Complex.exp (-I * z * ((y : ℝ) - (x : ℝ)))) =
      Complex.exp (-I * star z * ((x : ℝ) - (y : ℝ))) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp only [map_mul, map_neg, map_sub, Complex.conj_I, Complex.conj_ofReal]; ring
  rw [hexp_star, show star (-I) = I by simp [Complex.conj_I], star_unitAlphaBeta hz]
  congr 1
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · simp [hlt, not_lt.2 hlt.le]
  · simp [hgt, not_lt.2 hgt.le]; ring

private lemma norm_unitAlphaGreen_le (z : ℂ) (α : ℝ) {x y : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) :
    ‖unitAlphaGreen z α x y‖ ≤ Real.exp |z.im| * (1 + ‖unitAlphaBeta z α‖) := by
  rw [unitAlphaGreen_def, norm_mul]
  have hre : (-I * z * ((x : ℂ) - (y : ℂ))).re = z.im * (x - y) := by
    rw [← Complex.ofReal_sub]; simp [Complex.mul_re]
  have habs : |x - y| ≤ 1 := abs_le.2 ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  have hexp : ‖Complex.exp (-I * z * ((x : ℂ) - (y : ℂ)))‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp, hre]
    exact Real.exp_le_exp.2 ((le_abs_self _).trans <| by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) habs)
  have hfac : ‖-I * (if y < x then (1 : ℂ) else 0) + unitAlphaBeta z α‖ ≤
      1 + ‖unitAlphaBeta z α‖ :=
    (norm_add_le _ _).trans (add_le_add (by
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul]; split_ifs <;> simp) le_rfl)
  exact mul_le_mul hexp hfac (norm_nonneg _) (Real.exp_pos _).le

/-- The resolvent Green kernel `(x, y) ↦ g(x, y; z)` belongs to `L²((0, 1) × (0, 1))`. -/
theorem memLp_unitAlphaGreen (z : ℂ) (α : ℝ) :
    MemLp (fun p : ℝ × ℝ ↦ unitAlphaGreen z α p.1 p.2) 2 (unitMeasure.prod unitMeasure) := by
  have hm_exp : Measurable
      (fun p : ℝ × ℝ ↦ Complex.exp (-I * z * ((p.1 : ℂ) - (p.2 : ℂ)))) := by fun_prop
  have hm_ite : Measurable (fun p : ℝ × ℝ ↦ if p.2 < p.1 then (1 : ℂ) else 0) :=
    Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
      measurable_const measurable_const
  have hm : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ unitAlphaGreen z α p.1 p.2)
      (unitMeasure.prod unitMeasure) :=
    (hm_exp.mul ((measurable_const.mul hm_ite).add measurable_const)).aestronglyMeasurable
  have hfin : IsFiniteMeasure (unitMeasure.prod unitMeasure) := by
    have hunit : IsFiniteMeasure unitMeasure := ⟨by simp⟩; infer_instance
  refine MemLp.of_bound hm (Real.exp |z.im| * (1 + ‖unitAlphaBeta z α‖)) ?_
  rw [Measure.prod_restrict (Ioo (0 : ℝ) 1) (Ioo (0 : ℝ) 1)]
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
  exact norm_unitAlphaGreen_le z α hp.1 hp.2

/-- The resolvent Green kernel `unitAlphaGreen z α` as an element of
`L²(unitMeasure × unitMeasure)`. -/
def unitAlphaGreenKernel (z : ℂ) (α : ℝ) : Lp ℂ 2 (unitMeasure.prod unitMeasure) :=
  (memLp_unitAlphaGreen z α).toLp (fun p : ℝ × ℝ ↦ unitAlphaGreen z α p.1 p.2)

/-- Definitional unfolding of `unitAlphaGreenKernel`. -/
theorem unitAlphaGreenKernel_def (z : ℂ) (α : ℝ) :
    unitAlphaGreenKernel z α =
      (memLp_unitAlphaGreen z α).toLp (fun p : ℝ × ℝ ↦ unitAlphaGreen z α p.1 p.2) := by rfl

/-- Hilbert–Schmidt integral operator `h ↦ ∫₀¹ g(x, y; z) h(y) dy` on `L²((0, 1); ℂ)`. -/
def unitAlphaResolventCLM (z : ℂ) (α : ℝ) : L2Unit →L[ℂ] L2Unit :=
  have : IsFiniteMeasure unitMeasure := ⟨by simp⟩
  MeasureTheory.hilbertSchmidtIntegralCLM (unitAlphaGreenKernel z α)

/-- Definitional unfolding of `unitAlphaResolventCLM`. -/
theorem unitAlphaResolventCLM_def (z : ℂ) (α : ℝ) :
    unitAlphaResolventCLM z α =
      have : IsFiniteMeasure unitMeasure := ⟨by simp⟩
      MeasureTheory.hilbertSchmidtIntegralCLM (unitAlphaGreenKernel z α) := by rfl

/-- Pointwise a.e. integral representation of `unitAlphaResolventCLM z α`. -/
theorem coeFn_unitAlphaResolventCLM (z : ℂ) (α : ℝ) (h : L2Unit) :
    (unitAlphaResolventCLM z α h : ℝ → ℂ) =ᵐ[unitMeasure]
      fun x ↦ ∫ y in (0 : ℝ)..1, unitAlphaGreen z α x y * (h : ℝ → ℂ) y := by
  have hfin : IsFiniteMeasure unitMeasure := ⟨by simp⟩
  rw [unitAlphaResolventCLM_def]
  filter_upwards [MeasureTheory.coeFn_hilbertSchmidtIntegralCLM (unitAlphaGreenKernel z α) h,
    Measure.ae_ae_of_ae_prod (memLp_unitAlphaGreen z α).coeFn_toLp] with x hx hkx
  rw [hx, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae (hkx.mono fun y hy ↦ ?_)
  change unitAlphaGreenKernel z α (x, y) * (h : ℝ → ℂ) y = unitAlphaGreen z α x y * (h : ℝ → ℂ) y
  rw [unitAlphaGreenKernel_def, hy]

/-- `unitAlphaResolventCLM z α` is a compact operator on `L²((0, 1); ℂ)`. -/
theorem isCompactOperator_unitAlphaResolventCLM (z : ℂ) (α : ℝ) :
    IsCompactOperator (unitAlphaResolventCLM z α) := by
  have hfin : IsFiniteMeasure unitMeasure := ⟨by simp⟩
  rw [unitAlphaResolventCLM_def]
  exact MeasureTheory.isCompactOperator_hilbertSchmidtIntegralCLM (unitAlphaGreenKernel z α)

/-- Adjoint identity `(unitAlphaResolventCLM z α)† = unitAlphaResolventCLM (star z) α` away from
the poles `unitAlphaEigval α n`. -/
theorem adjoint_unitAlphaResolventCLM {z : ℂ} {α : ℝ}
    (hz : ∀ n : ℤ, z ≠ (unitAlphaEigval α n : ℂ)) :
    (unitAlphaResolventCLM z α).adjoint = unitAlphaResolventCLM (star z) α := by
  have hfin : IsFiniteMeasure unitMeasure := ⟨by simp⟩
  have hden := exp_sub_exp_ne_zero_of_forall_ne hz
  rw [unitAlphaResolventCLM_def, unitAlphaResolventCLM_def,
    MeasureTheory.adjoint_hilbertSchmidtIntegralCLM]
  congr 1
  refine MeasureTheory.adjointKernelL2_eq_iff.2 ?_
  have hdiag : ∀ᵐ q : ℝ × ℝ ∂(unitMeasure.prod unitMeasure), q.1 ≠ q.2 := by
    rw [ae_iff]
    rw [Measure.prod_apply (by simpa only [not_ne_iff] using
      (isClosed_eq continuous_fst continuous_snd).measurableSet)]
    simp
  have hswap := (Measure.measurePreserving_swap (μ := unitMeasure)
    (ν := unitMeasure)).quasiMeasurePreserving.ae_eq_comp
    ((memLp_unitAlphaGreen z α).coeFn_toLp)
  filter_upwards [hswap, (memLp_unitAlphaGreen (star z) α).coeFn_toLp, hdiag]
    with q hq1 hq2 hne
  change star (unitAlphaGreenKernel z α q.swap) = unitAlphaGreenKernel (star z) α q
  have hq1' : unitAlphaGreenKernel z α q.swap = unitAlphaGreen z α q.2 q.1 := by
    rw [unitAlphaGreenKernel_def]; exact hq1
  have hq2' : unitAlphaGreenKernel (star z) α q = unitAlphaGreen (star z) α q.1 q.2 := by
    rw [unitAlphaGreenKernel_def]; exact hq2
  rw [hq1', hq2', star_unitAlphaGreen_swap hden hne]

end AlphaKernel

end

end Papers.arxiv_2312_15775
