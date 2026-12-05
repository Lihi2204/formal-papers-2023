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

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2312_15775.PointMomentum
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Constructions

/-!
# Whole-Line Momentum Operators with Nonlocal Potentials and Rank-Two Reduction

Formalization of Section 3 (`paper_DN_en_05.tex` lines 207–395 and 660–679) of
`arXiv:2312.15775v1`:
* Definition `def2.1` (`nonlocalMaxMomentum`, `nonlocalMomentum`),
* Lemma `thm2.2` (Green's formula, density of `nonlocalMinDomain` and
  `(nonlocalMomentum v₁ v₂ α).domain`, formal symmetry),
* Theorem `thm2.3` (`nonlocalMomentum_domain_eq`, `nonlocalMomentum_domain_eq_iff`, rank-`≤ 2`
  bounded self-adjoint difference `nonlocalDiffOp`, and rank-`≤ 4` difference for equal-domain
  pairs),
* Remark `rem2.1` (single-potential operator `singleMomentum v α`, boundary condition `(2.17)`, and
  action `(2.16)`),
* Remark `3.1` (general Hilbert-space rank-two Krein resolvent perturbation formula for
  $V \psi = \langle \psi, v_2 \rangle v_1 + \langle \psi, v_1 \rangle v_2$, together with an
  explicit counterexample on $\mathbb{C}^2$ refuting the printed RHS vector without $R_z$).

## Main declarations

* `Papers.«arxiv-2312.15775».nonlocalMaxMomentum`, `Papers.«arxiv-2312.15775».nonlocalMomentum`,
  `Papers.«arxiv-2312.15775».greenFormula_nonlocalMaxMomentum`,
  `Papers.«arxiv-2312.15775».dense_nonlocalMomentum_domain`,
  `Papers.«arxiv-2312.15775».isFormalAdjoint_nonlocalMomentum`.
* `Papers.«arxiv-2312.15775».nonlocalMomentum_domain_eq`,
  `Papers.«arxiv-2312.15775».nonlocalMomentum_domain_eq_iff`,
  `Papers.«arxiv-2312.15775».nonlocalDiffOp`,
  `Papers.«arxiv-2312.15775».isSelfAdjoint_nonlocalDiffOp`,
  `Papers.«arxiv-2312.15775».finrank_range_nonlocalDiffOp_le_two`,
  `Papers.«arxiv-2312.15775».nonlocalMomentum_eq_vadd`,
  `Papers.«arxiv-2312.15775».finrank_range_nonlocalPairDiffOp_le_four`.
* `Papers.«arxiv-2312.15775».singleMomentum`,
  `Papers.«arxiv-2312.15775».singleMomentum_eq_nonlocalMomentum_zero`,
  `Papers.«arxiv-2312.15775».mem_singleMomentum_domain_iff`,
  `Papers.«arxiv-2312.15775».singleMomentum_apply`.
* `Papers.«arxiv-2312.15775».rankTwoSymmPerturb`, `Papers.«arxiv-2312.15775».rankTwoGamma`,
  `Papers.«arxiv-2312.15775».subInv_rankTwoSymmPerturb_vadd`,
  `Papers.«arxiv-2312.15775».printedRankTwoFormula_counterexample`.

## Source correspondence

* Formalizes `paper_DN_en_05.tex` (`arXiv:2312.15775v1`, Section 3:
  Definition `def2.1` `(2.29)`–`(2.210)`, Lemma `thm2.2` `(2.211)`–`(sys)`, Theorem `thm2.3`
  `(2.12)`–`(2.14)`, Remark `rem2.1` `(2.16)`–`(2.17)`, and Remark `3.1` lines 660–679).

## Formalization notes

* **Erratum E3 (Remark 3.1, `paper_DN_en_05.tex`, lines 674–678)**: For a self-adjoint operator $A$
  and $V \psi = \langle \psi, v_2 \rangle v_1 + \langle \psi, v_1 \rangle v_2$, the paper prints
  $[(A + V - zI)^{-1}] h = R_z h - (R_z v_1, R_z v_2) \Gamma^{-1}(z) (\langle h, v_1 \rangle,
  \langle h, v_2 \rangle)^T$ with $\Gamma_{11} = \langle R_z v_1, v_1 \rangle$,
  $\Gamma_{12} = 1 + \langle R_z v_1, v_2 \rangle$,
  $\Gamma_{21} = 1 + \langle R_z v_2, v_1 \rangle$, and
  $\Gamma_{22} = \langle R_z v_2, v_2 \rangle$. Setting $u = (A + V - zI)^{-1} h$ gives
  $u = R_z h - c_1 R_z v_1 - c_2 R_z v_2$ with
  $c_1 = \langle u, v_2 \rangle$ and $c_2 = \langle u, v_1 \rangle$, so the RHS column vector must
  evaluate $R_z h$ (namely $(\langle R_z h, v_1 \rangle, \langle R_z h, v_2 \rangle)^T$ with
  transposed off-diagonals $\Gamma_{12} = 1 + \langle R_z v_2, v_1 \rangle$ and
  $\Gamma_{21} = 1 + \langle R_z v_1, v_2 \rangle$). Even for $A = 0$, $v_1 = v_2 = e_0 \in
  \mathbb{C}^2$, $z = i$, the printed formula lacks the $R_z = -z^{-1} I$ factor in
  $\langle R_z h, v_j \rangle$ and fails (`printedRankTwoFormula_counterexample`).
-/

public section

namespace Papers.arxiv_2312_15775

noncomputable section

open Complex Filter MeasureTheory Set
open scoped InnerProductSpace LinearPMap Matrix

private lemma exp_mul_exp_neg (a b : ℂ) : Complex.exp (a * b) * Complex.exp (-a * b) = 1 := by
  rw [← Complex.exp_add]; ring_nf; simp

private lemma star_exp_I_mul (α : ℝ) :
    star (Complex.exp (I * α)) = Complex.exp (-I * α) := by
  rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]

/-! ### Definition 2.1 and Lemma 2.2: whole-line nonlocal momentum operators -/

section NonlocalOperators

/-- Left nonlocal boundary functional `ψ ↦ ψ(-0) + (i / 2) ⟨ψ, v₁⟩_{L²}` on `H¹(ℝ \ {0})`
(`paper_DN_en_05.tex` `(2.29)`). -/
def realPsiMinus (v₁ : L2Real) : h1SplitSubmodule →ₗ[ℂ] ℂ where
  toFun ψ := splitTraceMinus ψ + (I / 2) * ⟪v₁, (ψ : L2Real)⟫_ℂ
  map_add' ψ₁ ψ₂ := by simp only [map_add, Submodule.coe_add, inner_add_right]; ring
  map_smul' c ψ := by
    simp only [map_smul, smul_eq_mul, Submodule.coe_smul, inner_smul_right, RingHom.id_apply]; ring

/-- Definitional unfolding of `realPsiMinus`. -/
theorem realPsiMinus_def (v₁ : L2Real) (ψ : h1SplitSubmodule) :
    realPsiMinus v₁ ψ = splitTraceMinus ψ + (I / 2) * ⟪v₁, (ψ : L2Real)⟫_ℂ := by rfl

/-- Right nonlocal boundary functional `ψ ↦ ψ(+0) - (i / 2) ⟨ψ, v₂⟩_{L²}` on `H¹(ℝ \ {0})`
(`paper_DN_en_05.tex` `(2.29)`). -/
def realPsiPlus (v₂ : L2Real) : h1SplitSubmodule →ₗ[ℂ] ℂ where
  toFun ψ := splitTracePlus ψ - (I / 2) * ⟪v₂, (ψ : L2Real)⟫_ℂ
  map_add' ψ₁ ψ₂ := by simp only [map_add, Submodule.coe_add, inner_add_right]; ring
  map_smul' c ψ := by
    simp only [map_smul, smul_eq_mul, Submodule.coe_smul, inner_smul_right, RingHom.id_apply]; ring

/-- Definitional unfolding of `realPsiPlus`. -/
theorem realPsiPlus_def (v₂ : L2Real) (ψ : h1SplitSubmodule) :
    realPsiPlus v₂ ψ = splitTracePlus ψ - (I / 2) * ⟪v₂, (ψ : L2Real)⟫_ℂ := by rfl

/-- Maximal whole-line momentum operator `A_max(v₁, v₂)` on `H¹(ℝ \ {0})` with two nonlocal
potentials `v₁, v₂ ∈ L²(ℝ; ℂ)` (`paper_DN_en_05.tex` Definition `def2.1`, `(2.29)`). -/
def nonlocalMaxMomentum (v₁ v₂ : L2Real) : h1SplitSubmodule →ₗ[ℂ] L2Real where
  toFun ψ := I • splitWeakDeriv ψ + realPsiMinus v₁ ψ • v₁ + realPsiPlus v₂ ψ • v₂
  map_add' ψ₁ ψ₂ := by simp only [map_add, smul_add, add_smul]; abel
  map_smul' c ψ := by
    simp only [map_smul, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]; ring_nf

/-- Definitional unfolding of `nonlocalMaxMomentum`. -/
theorem nonlocalMaxMomentum_def (v₁ v₂ : L2Real) (ψ : h1SplitSubmodule) :
    nonlocalMaxMomentum v₁ v₂ ψ =
      I • splitWeakDeriv ψ +
        (splitTraceMinus ψ + (I / 2) * ⟪v₁, (ψ : L2Real)⟫_ℂ) • v₁ +
        (splitTracePlus ψ - (I / 2) * ⟪v₂, (ψ : L2Real)⟫_ℂ) • v₂ := by rfl

@[simp, grind =] theorem nonlocalMaxMomentum_zero (ψ : h1SplitSubmodule) :
    nonlocalMaxMomentum 0 0 ψ = I • splitWeakDeriv ψ := by
  simp [nonlocalMaxMomentum_def]

/-- **Green's formula for `nonlocalMaxMomentum`** (`paper_DN_en_05.tex` `(2.211)`):
`⟨A_max ψ, φ⟩_{L²} - ⟨ψ, A_max φ⟩_{L²} = i { [ψ(-0) + i⟨ψ, v₁⟩] conj[φ(-0) + i⟨φ, v₁⟩] -
[ψ(+0) - i⟨ψ, v₂⟩] conj[φ(+0) - i⟨φ, v₂⟩] }`. -/
theorem greenFormula_nonlocalMaxMomentum (v₁ v₂ : L2Real) (ψ φ : h1SplitSubmodule) :
    ⟪(φ : L2Real), nonlocalMaxMomentum v₁ v₂ ψ⟫_ℂ -
        ⟪nonlocalMaxMomentum v₁ v₂ φ, (ψ : L2Real)⟫_ℂ =
      I * ((splitTraceMinus ψ + I * ⟪v₁, (ψ : L2Real)⟫_ℂ) *
            star (splitTraceMinus φ + I * ⟪v₁, (φ : L2Real)⟫_ℂ) -
          (splitTracePlus ψ - I * ⟪v₂, (ψ : L2Real)⟫_ℂ) *
            star (splitTracePlus φ - I * ⟪v₂, (φ : L2Real)⟫_ℂ)) := by
  rw [nonlocalMaxMomentum_def, nonlocalMaxMomentum_def]
  have h1 : ⟪(φ : L2Real), v₁⟫_ℂ = star ⟪v₁, (φ : L2Real)⟫_ℂ := (inner_conj_symm _ _).symm
  have h2 : ⟪(φ : L2Real), v₂⟫_ℂ = star ⟪v₂, (φ : L2Real)⟫_ℂ := (inner_conj_symm _ _).symm
  have hdiff :
      ⟪(φ : L2Real), I • splitWeakDeriv ψ + (splitTraceMinus ψ + I / 2 * ⟪v₁, ↑ψ⟫_ℂ) • v₁ +
          (splitTracePlus ψ - I / 2 * ⟪v₂, ↑ψ⟫_ℂ) • v₂⟫_ℂ -
        ⟪I • splitWeakDeriv φ + (splitTraceMinus φ + I / 2 * ⟪v₁, ↑φ⟫_ℂ) • v₁ +
          (splitTracePlus φ - I / 2 * ⟪v₂, ↑φ⟫_ℂ) • v₂, (ψ : L2Real)⟫_ℂ =
        (⟪(φ : L2Real), I • splitWeakDeriv ψ⟫_ℂ - ⟪I • splitWeakDeriv φ, (ψ : L2Real)⟫_ℂ) +
          ((splitTraceMinus ψ + I / 2 * ⟪v₁, ↑ψ⟫_ℂ) * star ⟪v₁, (φ : L2Real)⟫_ℂ -
            star (splitTraceMinus φ + I / 2 * ⟪v₁, ↑φ⟫_ℂ) * ⟪v₁, (ψ : L2Real)⟫_ℂ) +
          ((splitTracePlus ψ - I / 2 * ⟪v₂, ↑ψ⟫_ℂ) * star ⟪v₂, (φ : L2Real)⟫_ℂ -
            star (splitTracePlus φ - I / 2 * ⟪v₂, ↑φ⟫_ℂ) * ⟪v₂, (ψ : L2Real)⟫_ℂ) := by
    simp only [inner_add_right, inner_add_left, inner_smul_right, inner_smul_left, h1, h2,
      ← Complex.star_def]
    ring
  rw [hdiff, greenFormulaSplit ψ φ]
  simp only [Complex.star_def, map_add, map_sub, map_mul, map_div₀, Complex.conj_I, map_ofNat]
  apply Complex.ext <;> simp <;> ring

/-- Boundary-coupled whole-line momentum operator `A(v₁, v₂, α)` (`paper_DN_en_05.tex` Definition
`def2.1`, `(2.210)`), restricting `nonlocalMaxMomentum v₁ v₂` to
`{ψ ∈ H¹(ℝ \ {0}) | ψ(+0) - i ⟨ψ, v₂⟩_{L²} = e^{iα} (ψ(-0) + i ⟨ψ, v₁⟩_{L²})}`. -/
def nonlocalMomentum (v₁ v₂ : L2Real) (α : ℝ) : L2Real →ₗ.[ℂ] L2Real where
  domain :=
    { carrier := {ψ : L2Real | ∃ h : ψ ∈ h1SplitSubmodule,
        splitTracePlus ⟨ψ, h⟩ - I * ⟪v₂, ψ⟫_ℂ =
          Complex.exp (I * α) * (splitTraceMinus ⟨ψ, h⟩ + I * ⟪v₁, ψ⟫_ℂ)}
      zero_mem' := ⟨h1SplitSubmodule.zero_mem, by
        change splitTracePlus 0 - I * ⟪v₂, 0⟫_ℂ =
          Complex.exp (I * α) * (splitTraceMinus 0 + I * ⟪v₁, 0⟫_ℂ)
        simp⟩
      add_mem' := by
        rintro ψ₁ ψ₂ ⟨h₁, he₁⟩ ⟨h₂, he₂⟩
        refine ⟨h1SplitSubmodule.add_mem h₁ h₂, ?_⟩
        rw [show (⟨ψ₁ + ψ₂, h1SplitSubmodule.add_mem h₁ h₂⟩ : h1SplitSubmodule) =
            ⟨ψ₁, h₁⟩ + ⟨ψ₂, h₂⟩ from rfl, splitTracePlus.map_add, splitTraceMinus.map_add,
          inner_add_right, inner_add_right]
        linear_combination he₁ + he₂
      smul_mem' := by
        rintro c ψ ⟨h, he⟩
        refine ⟨h1SplitSubmodule.smul_mem c h, ?_⟩
        rw [show (⟨c • ψ, h1SplitSubmodule.smul_mem c h⟩ : h1SplitSubmodule) =
            c • ⟨ψ, h⟩ from rfl, splitTracePlus.map_smul, splitTraceMinus.map_smul,
          smul_eq_mul, smul_eq_mul, inner_smul_right, inner_smul_right]
        linear_combination c * he }
  toFun :=
    { toFun := fun ψ ↦ nonlocalMaxMomentum v₁ v₂ ⟨(ψ : L2Real), ψ.2.1⟩
      map_add' := fun ψ₁ ψ₂ ↦
        (congrArg (nonlocalMaxMomentum v₁ v₂) (Subtype.ext (Submodule.coe_add ψ₁ ψ₂))).trans
          (map_add _ _ _)
      map_smul' := fun c ψ ↦ by
        dsimp only [RingHom.id_apply]
        exact (congrArg (nonlocalMaxMomentum v₁ v₂) (Subtype.ext (Submodule.coe_smul c ψ))).trans
          (map_smul _ _ _) }

/-- Membership characterization for `(nonlocalMomentum v₁ v₂ α).domain`. -/
@[simp, grind =] theorem mem_nonlocalMomentum_domain_iff {v₁ v₂ : L2Real} {α : ℝ} {ψ : L2Real} :
    ψ ∈ (nonlocalMomentum v₁ v₂ α).domain ↔
      ∃ h : ψ ∈ h1SplitSubmodule,
        splitTracePlus ⟨ψ, h⟩ - I * ⟪v₂, ψ⟫_ℂ =
          Complex.exp (I * α) * (splitTraceMinus ⟨ψ, h⟩ + I * ⟪v₁, ψ⟫_ℂ) := by
  rw [nonlocalMomentum]; rfl

/-- Every element of `(nonlocalMomentum v₁ v₂ α).domain` belongs to `H¹(ℝ \ {0})`. -/
theorem nonlocalMomentum_domain_le_h1Split (v₁ v₂ : L2Real) (α : ℝ) :
    (nonlocalMomentum v₁ v₂ α).domain ≤ h1SplitSubmodule := fun _ h ↦
  (mem_nonlocalMomentum_domain_iff.1 h).1

/-- Evaluation of `nonlocalMomentum v₁ v₂ α` via `nonlocalMaxMomentum`. -/
theorem nonlocalMomentum_apply {v₁ v₂ : L2Real} {α : ℝ}
    (ψ : (nonlocalMomentum v₁ v₂ α).domain) (hψ : (ψ : L2Real) ∈ h1SplitSubmodule) :
    nonlocalMomentum v₁ v₂ α ψ = nonlocalMaxMomentum v₁ v₂ ⟨(ψ : L2Real), hψ⟩ := by
  unfold nonlocalMomentum; rfl

/-- At `v₁ = v₂ = 0`, `nonlocalMomentum 0 0 α` coincides with `pointMomentum α`. -/
theorem nonlocalMomentum_zero_eq_pointMomentum (α : ℝ) :
    nonlocalMomentum 0 0 α = pointMomentum α := by
  refine LinearPMap.ext (by ext ψ; simp) fun ψ hψ1 hψ2 ↦ ?_
  have h1 := (mem_nonlocalMomentum_domain_iff.1 hψ1).1
  rw [nonlocalMomentum_apply ⟨ψ, hψ1⟩ h1, nonlocalMaxMomentum_zero]
  exact (pointMomentum_apply_h1 α ⟨ψ, hψ2⟩ h1).symm

/-- Minimal coupled domain `A_min` (`paper_DN_en_05.tex` `(dom)` line 247):
`{ψ ∈ H¹(ℝ \ {0}) | ψ(-0) + i ⟨ψ, v₁⟩ = 0 ∧ ψ(+0) - i ⟨ψ, v₂⟩ = 0}`. -/
def nonlocalMinDomain (v₁ v₂ : L2Real) : Set L2Real :=
  {ψ : L2Real | ∃ h : ψ ∈ h1SplitSubmodule,
    splitTraceMinus ⟨ψ, h⟩ + I * ⟪v₁, ψ⟫_ℂ = 0 ∧
      splitTracePlus ⟨ψ, h⟩ - I * ⟪v₂, ψ⟫_ℂ = 0}

/-- `nonlocalMinDomain v₁ v₂` is contained in `(nonlocalMomentum v₁ v₂ α).domain` for every `α`. -/
theorem nonlocalMinDomain_subset_domain (v₁ v₂ : L2Real) (α : ℝ) :
    nonlocalMinDomain v₁ v₂ ⊆ ((nonlocalMomentum v₁ v₂ α).domain : Set L2Real) := by
  rintro ψ ⟨hψ, hm, hp⟩
  exact mem_nonlocalMomentum_domain_iff.2 ⟨hψ, by rw [hp, hm, mul_zero]⟩

/-- **Density of `nonlocalMinDomain v₁ v₂`** in `L²(ℝ; ℂ)` (`paper_DN_en_05.tex` Lemma `thm2.2`). -/
theorem dense_nonlocalMinDomain (v₁ v₂ : L2Real) : Dense (nonlocalMinDomain v₁ v₂) := by
  refine (dense_h1SplitSubmodule_ker_two_trace (-(I • innerSL ℂ v₁)) (I • innerSL ℂ v₂)).mono ?_
  rintro ψ ⟨hψ, hm, hp⟩
  exact ⟨hψ, add_eq_zero_iff_eq_neg.2 (by simpa using hm), sub_eq_zero.2 (by simpa using hp)⟩

/-- **Lemma `thm2.2` (domain density)**: `(nonlocalMomentum v₁ v₂ α).domain` is dense in
`L²(ℝ; ℂ)`. -/
theorem dense_nonlocalMomentum_domain (v₁ v₂ : L2Real) (α : ℝ) :
    Dense ((nonlocalMomentum v₁ v₂ α).domain : Set L2Real) :=
  (dense_nonlocalMinDomain v₁ v₂).mono (nonlocalMinDomain_subset_domain v₁ v₂ α)

/-- **Lemma `thm2.2` (symmetry)**: `nonlocalMomentum v₁ v₂ α` is formally symmetric in
`L²(ℝ; ℂ)`. -/
theorem isFormalAdjoint_nonlocalMomentum (v₁ v₂ : L2Real) (α : ℝ) :
    (nonlocalMomentum v₁ v₂ α).IsFormalAdjoint (nonlocalMomentum v₁ v₂ α) := by
  intro ψ φ
  obtain ⟨hψ1, hbcψ⟩ := mem_nonlocalMomentum_domain_iff.1 ψ.2
  obtain ⟨hφ1, hbcφ⟩ := mem_nonlocalMomentum_domain_iff.1 φ.2
  let ψH : h1SplitSubmodule := ⟨(ψ : L2Real), hψ1⟩
  let φH : h1SplitSubmodule := ⟨(φ : L2Real), hφ1⟩
  have hgr := greenFormula_nonlocalMaxMomentum v₁ v₂ φH ψH
  rw [← nonlocalMomentum_apply ψ hψ1, ← nonlocalMomentum_apply φ hφ1, hbcψ, hbcφ] at hgr
  have hunit : Complex.exp (I * α) * star (Complex.exp (I * α)) = 1 := by
    rw [star_exp_I_mul, exp_mul_exp_neg]
  have hzero : (splitTraceMinus φH + I * ⟪v₁, (φ : L2Real)⟫_ℂ) *
        star (splitTraceMinus ψH + I * ⟪v₁, (ψ : L2Real)⟫_ℂ) -
      Complex.exp (I * α) * (splitTraceMinus φH + I * ⟪v₁, (φ : L2Real)⟫_ℂ) *
        star (Complex.exp (I * α) * (splitTraceMinus ψH + I * ⟪v₁, (ψ : L2Real)⟫_ℂ)) = 0 := by
    rw [star_mul]
    calc (splitTraceMinus φH + I * ⟪v₁, (φ : L2Real)⟫_ℂ) *
            star (splitTraceMinus ψH + I * ⟪v₁, (ψ : L2Real)⟫_ℂ) -
          Complex.exp (I * α) * (splitTraceMinus φH + I * ⟪v₁, (φ : L2Real)⟫_ℂ) *
            (star (splitTraceMinus ψH + I * ⟪v₁, (ψ : L2Real)⟫_ℂ) * star (Complex.exp (I * α)))
        = (1 - Complex.exp (I * α) * star (Complex.exp (I * α))) *
            ((splitTraceMinus φH + I * ⟪v₁, (φ : L2Real)⟫_ℂ) *
              star (splitTraceMinus ψH + I * ⟪v₁, (ψ : L2Real)⟫_ℂ)) := by ring
      _ = 0 := by rw [hunit, sub_self, zero_mul]
  rw [hzero, mul_zero, sub_eq_zero] at hgr
  exact hgr.symm

end NonlocalOperators

/-! ### Theorem 2.3 and Remark 2.1: domain equality and bounded finite-rank reductions -/

section DomainAndSingleReduction

private lemma nonlocalMomentum_boundary_rewrite {v₁ v₂ : L2Real} {α : ℝ} {ψ : h1SplitSubmodule} :
    splitTracePlus ψ - I * ⟪v₂, (ψ : L2Real)⟫_ℂ =
        Complex.exp (I * α) * (splitTraceMinus ψ + I * ⟪v₁, (ψ : L2Real)⟫_ℂ) ↔
      splitTracePlus ψ - Complex.exp (I * α) * splitTraceMinus ψ =
        I * (Complex.exp (I * α) * ⟪v₁, (ψ : L2Real)⟫_ℂ + ⟪v₂, (ψ : L2Real)⟫_ℂ) := by
  constructor <;> intro h <;> linear_combination h

/-- Domain reduction `dom(A(v₁, v₂, α)) = dom(A(v₁ + e^{iα} v₂, 0, α))`
(`paper_DN_en_05.tex` `(2.12)`). -/
theorem nonlocalMomentum_domain_eq (v₁ v₂ : L2Real) (α : ℝ) :
    (nonlocalMomentum v₁ v₂ α).domain =
      (nonlocalMomentum (v₁ + Complex.exp (I * α) • v₂) 0 α).domain := by
  ext ψ
  simp only [mem_nonlocalMomentum_domain_iff]
  refine exists_congr fun h ↦ ?_
  have hinner : Complex.exp (I * α) * ⟪v₁ + Complex.exp (I * α) • v₂, ψ⟫_ℂ =
      Complex.exp (I * α) * ⟪v₁, ψ⟫_ℂ + ⟪v₂, ψ⟫_ℂ := by
    rw [inner_add_left, inner_smul_left, ← Complex.star_def, star_exp_I_mul]
    linear_combination ⟪v₂, ψ⟫_ℂ * exp_mul_exp_neg I α
  simp only [inner_zero_left, mul_zero, sub_zero, mul_add]
  rw [← mul_assoc (Complex.exp (I * α)) I ⟪v₁ + Complex.exp (I * α) • v₂, ψ⟫_ℂ,
    mul_comm (Complex.exp (I * α)) I, mul_assoc I, hinner]
  constructor <;> intro heq <;> linear_combination heq

/-- **Theorem `thm2.3` (domain equality criterion, `(2.12)`)**:
`dom(A(v₁, v₂, α)) = dom(A(w₁, w₂, α))` if and only if
`v₁ + e^{iα} v₂ = w₁ + e^{iα} w₂`. -/
theorem nonlocalMomentum_domain_eq_iff (v₁ v₂ w₁ w₂ : L2Real) (α : ℝ) :
    (nonlocalMomentum v₁ v₂ α).domain = (nonlocalMomentum w₁ w₂ α).domain ↔
      v₁ + Complex.exp (I * α) • v₂ = w₁ + Complex.exp (I * α) • w₂ := by
  rw [nonlocalMomentum_domain_eq v₁ v₂ α, nonlocalMomentum_domain_eq w₁ w₂ α]
  set v : L2Real := v₁ + Complex.exp (I * α) • v₂
  set w : L2Real := w₁ + Complex.exp (I * α) • w₂
  constructor
  · intro hdom
    let u : L2Real := v - w
    have hortho : ∀ ψ ∈ (nonlocalMomentum v 0 α).domain, ⟪ψ, u⟫_ℂ = 0 := by
      intro ψ hψ
      obtain ⟨h1, hv⟩ := mem_nonlocalMomentum_domain_iff.1 hψ
      obtain ⟨h2, hw⟩ := mem_nonlocalMomentum_domain_iff.1 (hdom ▸ hψ)
      have hv' : splitTracePlus ⟨ψ, h2⟩ =
          Complex.exp (I * α) * (splitTraceMinus ⟨ψ, h2⟩ + I * ⟪v, ψ⟫_ℂ) := by simpa using hv
      have hw' : splitTracePlus ⟨ψ, h2⟩ =
          Complex.exp (I * α) * (splitTraceMinus ⟨ψ, h2⟩ + I * ⟪w, ψ⟫_ℂ) := by simpa using hw
      have hdiff : Complex.exp (I * α) * I * ⟪u, ψ⟫_ℂ = 0 := by
        rw [inner_sub_left]; linear_combination hw' - hv'
      exact inner_eq_zero_symm.1 ((mul_eq_zero.1 hdiff).resolve_left
        (mul_ne_zero (Complex.exp_ne_zero _) I_ne_zero))
    have hu_mem : u ∈ ((nonlocalMomentum v 0 α).domain)ᗮ :=
      (Submodule.mem_orthogonal _ u).2 hortho
    have hbot : ((nonlocalMomentum v 0 α).domain)ᗮ = ⊥ :=
      Submodule.topologicalClosure_eq_top_iff.1
        (Submodule.dense_iff_topologicalClosure_eq_top.1 (dense_nonlocalMomentum_domain v 0 α))
    rw [hbot, Submodule.mem_bot] at hu_mem
    exact sub_eq_zero.1 hu_mem
  · intro heq; rw [heq]

/-- Bounded rank-two difference operator `K(v₁, v₂, α)` (`paper_DN_en_05.tex` `(2.14)`):
`K(v₁, v₂, α) ψ = (i / 2) e^{iα} ⟨ψ, v₁⟩_{L²} v₂ - (i / 2) e^{-iα} ⟨ψ, v₂⟩_{L²} v₁`. -/
def nonlocalDiffOp (v₁ v₂ : L2Real) (α : ℝ) : L2Real →L[ℂ] L2Real :=
  ((I / 2 * Complex.exp (I * α)) • (innerSL ℂ v₁).smulRight v₂) -
    ((I / 2 * Complex.exp (-I * α)) • (innerSL ℂ v₂).smulRight v₁)

/-- Definitional unfolding of `nonlocalDiffOp`. -/
theorem nonlocalDiffOp_def (v₁ v₂ : L2Real) (α : ℝ) :
    nonlocalDiffOp v₁ v₂ α =
      ((I / 2 * Complex.exp (I * α)) • (innerSL ℂ v₁).smulRight v₂) -
        ((I / 2 * Complex.exp (-I * α)) • (innerSL ℂ v₂).smulRight v₁) := by rfl

@[simp, grind =] theorem nonlocalDiffOp_apply (v₁ v₂ : L2Real) (α : ℝ) (ψ : L2Real) :
    nonlocalDiffOp v₁ v₂ α ψ =
      (I / 2 * Complex.exp (I * α) * ⟪v₁, ψ⟫_ℂ) • v₂ -
        (I / 2 * Complex.exp (-I * α) * ⟪v₂, ψ⟫_ℂ) • v₁ := by
  rw [nonlocalDiffOp_def]
  simp only [sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    smul_smul]

/-- `nonlocalDiffOp v₁ v₂ α` is a bounded self-adjoint operator on `L²(ℝ; ℂ)`. -/
theorem isSelfAdjoint_nonlocalDiffOp (v₁ v₂ : L2Real) (α : ℝ) :
    IsSelfAdjoint (nonlocalDiffOp v₁ v₂ α) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro φ ψ
  change ⟪nonlocalDiffOp v₁ v₂ α φ, ψ⟫_ℂ = ⟪φ, nonlocalDiffOp v₁ v₂ α ψ⟫_ℂ
  simp only [nonlocalDiffOp_apply, inner_sub_left, inner_sub_right, inner_smul_left,
    inner_smul_right, inner_conj_symm φ v₁, inner_conj_symm φ v₂, map_mul, map_div₀, map_ofNat,
    Complex.conj_I, map_neg, ← Complex.exp_conj, Complex.conj_ofReal, neg_neg, neg_mul]
  ring

/-- `nonlocalDiffOp v₁ v₂ α` has finite-dimensional range (`HasFiniteRange`). -/
theorem hasFiniteRange_nonlocalDiffOp (v₁ v₂ : L2Real) (α : ℝ) :
    LinearMap.HasFiniteRange (nonlocalDiffOp v₁ v₂ α : L2Real →ₗ[ℂ] L2Real) := by
  classical
  let F : Finset L2Real := {v₁, v₂}
  let S : Submodule ℂ L2Real := Submodule.span ℂ (F : Set L2Real)
  have _ : Module.Finite ℂ S := FiniteDimensional.span_of_finite ℂ F.finite_toSet
  have hle : LinearMap.range (nonlocalDiffOp v₁ v₂ α : L2Real →ₗ[ℂ] L2Real) ≤ S := by
    rintro _ ⟨ψ, rfl⟩
    change nonlocalDiffOp v₁ v₂ α ψ ∈ S
    rw [nonlocalDiffOp_apply]
    exact S.sub_mem (S.smul_mem _ (Submodule.subset_span (by simp [F])))
      (S.smul_mem _ (Submodule.subset_span (by simp [F])))
  have _ : Module.Finite ℂ (LinearMap.range (nonlocalDiffOp v₁ v₂ α : L2Real →ₗ[ℂ] L2Real)) :=
    Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  have hfg : (⊤ : Submodule ℂ
      (LinearMap.range (nonlocalDiffOp v₁ v₂ α : L2Real →ₗ[ℂ] L2Real))).FG :=
    Module.Finite.fg_top
  exact LinearMap.hasFiniteRange_iff_range.2 ((Submodule.fg_top _).1 hfg)

/-- **Theorem `thm2.3` (rank bound `≤ 2`)**: the range of `nonlocalDiffOp v₁ v₂ α` has dimension
at most `2`. -/
theorem finrank_range_nonlocalDiffOp_le_two (v₁ v₂ : L2Real) (α : ℝ) :
    Module.finrank ℂ (LinearMap.range (nonlocalDiffOp v₁ v₂ α : L2Real →ₗ[ℂ] L2Real)) ≤ 2 := by
  classical
  let F : Finset L2Real := {v₁, v₂}
  let S : Submodule ℂ L2Real := Submodule.span ℂ (F : Set L2Real)
  have _ : Module.Finite ℂ S := FiniteDimensional.span_of_finite ℂ F.finite_toSet
  have hle : LinearMap.range (nonlocalDiffOp v₁ v₂ α : L2Real →ₗ[ℂ] L2Real) ≤ S := by
    rintro _ ⟨ψ, rfl⟩
    change nonlocalDiffOp v₁ v₂ α ψ ∈ S
    rw [nonlocalDiffOp_apply]
    exact S.sub_mem (S.smul_mem _ (Submodule.subset_span (by simp [F])))
      (S.smul_mem _ (Submodule.subset_span (by simp [F])))
  have hfinS : Module.finrank ℂ S ≤ 2 :=
    (finrank_span_le_card (F : Set L2Real)).trans (by simpa [F] using Finset.card_le_two)
  exact (Submodule.finrank_mono hle).trans hfinS

/-- Pointwise identity `[A(v₁, v₂, α) - A(v₁ + e^{iα} v₂, 0, α)] ψ = nonlocalDiffOp v₁ v₂ α ψ`
on `(nonlocalMomentum v₁ v₂ α).domain` (`paper_DN_en_05.tex` `(2.13)`–`(2.14)`). -/
theorem nonlocalMomentum_sub_nonlocalMomentum_zero (v₁ v₂ : L2Real) (α : ℝ)
    (ψ : (nonlocalMomentum v₁ v₂ α).domain) :
    nonlocalMomentum v₁ v₂ α ψ -
      nonlocalMomentum (v₁ + Complex.exp (I * α) • v₂) 0 α
        ⟨(ψ : L2Real), by rw [← nonlocalMomentum_domain_eq]; exact ψ.2⟩ =
      nonlocalDiffOp v₁ v₂ α (ψ : L2Real) := by
  obtain ⟨hψ1, hbc⟩ := mem_nonlocalMomentum_domain_iff.1 ψ.2
  let ψH : h1SplitSubmodule := ⟨(ψ : L2Real), hψ1⟩
  have h1 : nonlocalMomentum v₁ v₂ α ψ = nonlocalMaxMomentum v₁ v₂ ψH :=
    nonlocalMomentum_apply ψ hψ1
  have hdom' : (ψ : L2Real) ∈
      (nonlocalMomentum (v₁ + Complex.exp (I * α) • v₂) 0 α).domain := by
    rw [← nonlocalMomentum_domain_eq v₁ v₂ α]; exact ψ.2
  have h2 : nonlocalMomentum (v₁ + Complex.exp (I * α) • v₂) 0 α ⟨(ψ : L2Real), hdom'⟩ =
      nonlocalMaxMomentum (v₁ + Complex.exp (I * α) • v₂) 0 ψH :=
    nonlocalMomentum_apply ⟨(ψ : L2Real), hdom'⟩ hψ1
  rw [h1, h2, nonlocalMaxMomentum_def, nonlocalMaxMomentum_def, nonlocalDiffOp_apply]
  have hinner : ⟪v₁ + Complex.exp (I * α) • v₂, (ψ : L2Real)⟫_ℂ =
      ⟪v₁, (ψ : L2Real)⟫_ℂ + Complex.exp (-I * α) * ⟪v₂, (ψ : L2Real)⟫_ℂ := by
    rw [inner_add_left, inner_smul_left, ← Complex.star_def, star_exp_I_mul]
  have hcoe1 : (splitTraceMinus ψH + I / 2 * ⟪v₁, (ψ : L2Real)⟫_ℂ) -
        (splitTraceMinus ψH + I / 2 * ⟪v₁ + Complex.exp (I * α) • v₂, (ψ : L2Real)⟫_ℂ) =
      -(I / 2 * Complex.exp (-I * α) * ⟪v₂, (ψ : L2Real)⟫_ℂ) := by
    rw [hinner]; ring
  have hcoe2 : (splitTracePlus ψH - I / 2 * ⟪v₂, (ψ : L2Real)⟫_ℂ) -
        Complex.exp (I * α) *
          (splitTraceMinus ψH + I / 2 * ⟪v₁ + Complex.exp (I * α) • v₂, (ψ : L2Real)⟫_ℂ) =
      I / 2 * Complex.exp (I * α) * ⟪v₁, (ψ : L2Real)⟫_ℂ := by
    rw [hinner]
    linear_combination hbc - (I / 2 * ⟪v₂, (ψ : L2Real)⟫_ℂ) * exp_mul_exp_neg I α
  have hcollect :
      (I • splitWeakDeriv ψH + (splitTraceMinus ψH + I / 2 * ⟪v₁, (ψ : L2Real)⟫_ℂ) • v₁ +
          (splitTracePlus ψH - I / 2 * ⟪v₂, (ψ : L2Real)⟫_ℂ) • v₂) -
        (I • splitWeakDeriv ψH +
          (splitTraceMinus ψH + I / 2 * ⟪v₁ + Complex.exp (I * α) • v₂, (ψ : L2Real)⟫_ℂ) •
            (v₁ + Complex.exp (I * α) • v₂) +
          (splitTracePlus ψH - I / 2 * ⟪0, (ψ : L2Real)⟫_ℂ) • 0) =
        ((splitTraceMinus ψH + I / 2 * ⟪v₁, (ψ : L2Real)⟫_ℂ) -
          (splitTraceMinus ψH + I / 2 * ⟪v₁ + Complex.exp (I * α) • v₂, (ψ : L2Real)⟫_ℂ)) • v₁ +
        ((splitTracePlus ψH - I / 2 * ⟪v₂, (ψ : L2Real)⟫_ℂ) -
          Complex.exp (I * α) *
            (splitTraceMinus ψH + I / 2 * ⟪v₁ + Complex.exp (I * α) • v₂, (ψ : L2Real)⟫_ℂ)) •
          v₂ := by
    simp only [inner_zero_left, mul_zero, sub_zero, smul_zero]
    module
  rw [hcollect, hcoe1, hcoe2]
  module

/-- **Theorem `thm2.3` (operator decomposition, `(2.13)`)**:
`A(v₁, v₂, α) = nonlocalDiffOp v₁ v₂ α +ᵥ A(v₁ + e^{iα} v₂, 0, α)`. -/
theorem nonlocalMomentum_eq_vadd (v₁ v₂ : L2Real) (α : ℝ) :
    nonlocalMomentum v₁ v₂ α =
      (nonlocalDiffOp v₁ v₂ α : L2Real →ₗ[ℂ] L2Real) +ᵥ
        nonlocalMomentum (v₁ + Complex.exp (I * α) • v₂) 0 α := by
  refine LinearPMap.ext ((nonlocalMomentum_domain_eq v₁ v₂ α).trans
    (LinearPMap.vadd_domain _ _).symm) fun ψ hx _ ↦ ?_
  rw [LinearPMap.vadd_apply]
  exact eq_add_of_sub_eq (nonlocalMomentum_sub_nonlocalMomentum_zero v₁ v₂ α ⟨(ψ : L2Real), hx⟩)

/-- Bounded difference operator `K(v₁, v₂, α) - K(w₁, w₂, α)` between two equal-domain nonlocal
operators (`paper_DN_en_05.tex` Theorem `thm2.3` line 327). -/
def nonlocalPairDiffOp (v₁ v₂ w₁ w₂ : L2Real) (α : ℝ) : L2Real →L[ℂ] L2Real :=
  nonlocalDiffOp v₁ v₂ α - nonlocalDiffOp w₁ w₂ α

/-- `nonlocalPairDiffOp v₁ v₂ w₁ w₂ α` is bounded self-adjoint, has rank at most `4`, and shifts
`A(w₁, w₂, α)` to `A(v₁, v₂, α)` whenever `v₁ + e^{iα} v₂ = w₁ + e^{iα} w₂`. -/
theorem finrank_range_nonlocalPairDiffOp_le_four (v₁ v₂ w₁ w₂ : L2Real) (α : ℝ) :
    IsSelfAdjoint (nonlocalPairDiffOp v₁ v₂ w₁ w₂ α) ∧
      Module.finrank ℂ
        (LinearMap.range (nonlocalPairDiffOp v₁ v₂ w₁ w₂ α : L2Real →ₗ[ℂ] L2Real)) ≤ 4 ∧
      (v₁ + Complex.exp (I * α) • v₂ = w₁ + Complex.exp (I * α) • w₂ →
        nonlocalMomentum v₁ v₂ α =
          (nonlocalPairDiffOp v₁ v₂ w₁ w₂ α : L2Real →ₗ[ℂ] L2Real) +ᵥ
            nonlocalMomentum w₁ w₂ α) := by
  refine ⟨(isSelfAdjoint_nonlocalDiffOp v₁ v₂ α).sub (isSelfAdjoint_nonlocalDiffOp w₁ w₂ α),
    ?_, fun heq ↦ ?_⟩
  · classical
    let F : Finset L2Real := {v₁, v₂, w₁, w₂}
    let S : Submodule ℂ L2Real := Submodule.span ℂ (F : Set L2Real)
    have _ : Module.Finite ℂ S := FiniteDimensional.span_of_finite ℂ F.finite_toSet
    have hle : LinearMap.range (nonlocalPairDiffOp v₁ v₂ w₁ w₂ α : L2Real →ₗ[ℂ] L2Real) ≤ S := by
      rintro _ ⟨ψ, rfl⟩
      change (nonlocalDiffOp v₁ v₂ α - nonlocalDiffOp w₁ w₂ α) ψ ∈ S
      rw [sub_apply, nonlocalDiffOp_apply, nonlocalDiffOp_apply]
      exact S.sub_mem
        (S.sub_mem (S.smul_mem _ (Submodule.subset_span (by simp [F])))
          (S.smul_mem _ (Submodule.subset_span (by simp [F]))))
        (S.sub_mem (S.smul_mem _ (Submodule.subset_span (by simp [F])))
          (S.smul_mem _ (Submodule.subset_span (by simp [F]))))
    have hcard : F.card ≤ 4 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
        (Nat.succ_le_succ Finset.card_le_two)))
    exact (Submodule.finrank_mono hle).trans ((finrank_span_le_card (F : Set L2Real)).trans
      (by simpa [F] using hcard))
  · rw [nonlocalMomentum_eq_vadd v₁ v₂ α, nonlocalMomentum_eq_vadd w₁ w₂ α, heq]
    refine LinearPMap.ext (by ext x; simp) fun x hx₁ hx₂ ↦ ?_
    simp [nonlocalPairDiffOp, LinearPMap.vadd_apply, sub_eq_add_neg, add_assoc]

/-- Symmetrized single-potential whole-line operator
`A(v, α) = A((1 / 2) v, (1 / 2) e^{-iα} v, α)` (`paper_DN_en_05.tex` Remark `rem2.1`, `(2.16)`). -/
def singleMomentum (v : L2Real) (α : ℝ) : L2Real →ₗ.[ℂ] L2Real :=
  nonlocalMomentum ((1 / 2 : ℂ) • v) (((1 / 2 : ℂ) * Complex.exp (-I * α)) • v) α

/-- Definitional unfolding of `singleMomentum`. -/
theorem singleMomentum_def (v : L2Real) (α : ℝ) :
    singleMomentum v α =
      nonlocalMomentum ((1 / 2 : ℂ) • v) (((1 / 2 : ℂ) * Complex.exp (-I * α)) • v) α := by rfl

/-- **Remark `rem2.1`**: `singleMomentum v α` coincides with `nonlocalMomentum v 0 α`. -/
theorem singleMomentum_eq_nonlocalMomentum_zero (v : L2Real) (α : ℝ) :
    singleMomentum v α = nonlocalMomentum v 0 α := by
  have hexp := exp_mul_exp_neg I α
  have hv : (1 / 2 : ℂ) • v + Complex.exp (I * α) • (((1 / 2 : ℂ) * Complex.exp (-I * α)) • v) =
      v := by
    rw [smul_smul, ← add_smul]
    calc ((1 / 2 : ℂ) + Complex.exp (I * α) * ((1 / 2 : ℂ) * Complex.exp (-I * α))) • v
        = ((1 / 2 : ℂ) + (1 / 2 : ℂ) * (Complex.exp (I * α) * Complex.exp (-I * α))) • v := by
          congr 1; ring
      _ = v := by rw [hexp]; norm_num
  have hdiff :
      nonlocalDiffOp ((1 / 2 : ℂ) • v) (((1 / 2 : ℂ) * Complex.exp (-I * α)) • v) α = 0 := by
    ext1 ψ
    rw [nonlocalDiffOp_apply, zero_apply]
    simp only [inner_smul_left, ← Complex.star_def, map_mul, star_div₀, star_one, star_ofNat]
    have hstar : star (Complex.exp (-I * α)) = Complex.exp (I * α) := by
      rw [Complex.star_def, ← Complex.exp_conj]; simp [Complex.conj_I]
    rw [hstar, smul_smul, smul_smul, ← sub_smul]
    have hcoef : I / 2 * Complex.exp (I * α) * ((1 / 2 : ℂ) * ⟪v, ψ⟫_ℂ) *
          ((1 / 2 : ℂ) * Complex.exp (-I * α)) -
        I / 2 * Complex.exp (-I * α) * (1 / 2 * Complex.exp (I * α) * ⟪v, ψ⟫_ℂ) *
          (1 / 2) = 0 := by
      linear_combination (I / 8 * ⟪v, ψ⟫_ℂ - I / 8 * ⟪v, ψ⟫_ℂ) * hexp
    rw [hcoef, zero_smul]
  rw [singleMomentum_def, nonlocalMomentum_eq_vadd, hv, hdiff]
  refine LinearPMap.ext (LinearPMap.vadd_domain _ _) fun x _ _ ↦ ?_
  rw [LinearPMap.vadd_apply]
  simp only [ContinuousLinearMap.toLinearMap_zero, LinearMap.zero_apply, zero_add]

/-- At `v = 0`, `singleMomentum 0 α` coincides with `pointMomentum α`. -/
theorem singleMomentum_zero_eq_pointMomentum (α : ℝ) :
    singleMomentum 0 α = pointMomentum α := by
  rw [singleMomentum_eq_nonlocalMomentum_zero, nonlocalMomentum_zero_eq_pointMomentum]

/-- Operator decomposition
`A(v₁, v₂, α) = nonlocalDiffOp v₁ v₂ α +ᵥ singleMomentum (v₁ + e^{iα} v₂) α`
reducing any two-potential operator to `singleMomentum` plus a bounded rank-`≤ 2` self-adjoint
perturbation (`paper_DN_en_05.tex` Remark `rem2.1`). -/
theorem nonlocalMomentum_eq_vadd_singleMomentum (v₁ v₂ : L2Real) (α : ℝ) :
    nonlocalMomentum v₁ v₂ α =
      (nonlocalDiffOp v₁ v₂ α : L2Real →ₗ[ℂ] L2Real) +ᵥ
        singleMomentum (v₁ + Complex.exp (I * α) • v₂) α := by
  rw [singleMomentum_eq_nonlocalMomentum_zero, nonlocalMomentum_eq_vadd]

private lemma single_bc_iff (e1 e2 tm tp v : ℂ) (he : e1 * e2 = 1) :
    I * tm - I * e2 * tp = v ↔ tp = e1 * (tm + I * v) := by
  constructor
  · intro h
    calc tp = -(I * I) * (e1 * e2) * tp := by rw [he, Complex.I_mul_I]; ring
      _ = I * e1 * (-I * e2 * tp) := by ring
      _ = I * e1 * (v - I * tm) := by rw [← h]; ring
      _ = e1 * (tm + I * v) := by
            calc I * e1 * (v - I * tm) = -(I * I) * e1 * tm + I * e1 * v := by ring
              _ = e1 * (tm + I * v) := by rw [Complex.I_mul_I]; ring
  · intro h
    rw [h]
    calc I * tm - I * e2 * (e1 * (tm + I * v))
        = I * tm - I * (e1 * e2) * tm - (I * I) * (e1 * e2) * v := by ring
      _ = v := by rw [he, Complex.I_mul_I]; ring

/-- Explicit boundary condition `(2.17)`:
`ψ ∈ dom(A(v, α)) ↔ ∃ h : ψ ∈ H¹(ℝ \ {0}), i ψ(-0) - i e^{-iα} ψ(+0) = ⟨ψ, v⟩_{L²}`. -/
theorem mem_singleMomentum_domain_iff (v : L2Real) (α : ℝ) (ψ : L2Real) :
    ψ ∈ (singleMomentum v α).domain ↔
      ∃ h : ψ ∈ h1SplitSubmodule,
        I * splitTraceMinus ⟨ψ, h⟩ - I * Complex.exp (-I * α) * splitTracePlus ⟨ψ, h⟩ =
          ⟪v, ψ⟫_ℂ := by
  rw [singleMomentum_eq_nonlocalMomentum_zero, mem_nonlocalMomentum_domain_iff]
  refine exists_congr fun h ↦ ?_
  rw [inner_zero_left, mul_zero, sub_zero]
  exact (single_bc_iff (Complex.exp (I * α)) (Complex.exp (-I * α))
    (splitTraceMinus ⟨ψ, h⟩) (splitTracePlus ⟨ψ, h⟩) ⟪v, ψ⟫_ℂ (exp_mul_exp_neg I α)).symm

/-- Explicit operator action `(2.16)`:
`A(v, α) ψ = i ψ' + ((1 / 2) ψ(-0) + (1 / 2) e^{-iα} ψ(+0)) v`. -/
theorem singleMomentum_apply (v : L2Real) (α : ℝ) (ψ : (singleMomentum v α).domain)
    (hψ : (ψ : L2Real) ∈ h1SplitSubmodule) :
    singleMomentum v α ψ =
      I • splitWeakDeriv ⟨(ψ : L2Real), hψ⟩ +
        ((1 / 2 : ℂ) * splitTraceMinus ⟨(ψ : L2Real), hψ⟩ +
          (1 / 2 : ℂ) * Complex.exp (-I * α) * splitTracePlus ⟨(ψ : L2Real), hψ⟩) • v := by
  obtain ⟨hψ0, hbc⟩ := (mem_singleMomentum_domain_iff v α (ψ : L2Real)).1 ψ.2
  have hbc' : I * splitTraceMinus ⟨(ψ : L2Real), hψ⟩ -
      I * Complex.exp (-I * α) * splitTracePlus ⟨(ψ : L2Real), hψ⟩ = ⟪v, (ψ : L2Real)⟫_ℂ := hbc
  have heq := singleMomentum_eq_nonlocalMomentum_zero v α
  have hdom : (ψ : L2Real) ∈ (nonlocalMomentum v 0 α).domain := by rw [← heq]; exact ψ.2
  have hval : singleMomentum v α ψ = nonlocalMomentum v 0 α ⟨(ψ : L2Real), hdom⟩ :=
    (LinearPMap.ext_iff.1 heq).2 (x := (ψ : L2Real)) (hf := ψ.2) (hg := hdom)
  rw [hval, nonlocalMomentum_apply ⟨(ψ : L2Real), hdom⟩ hψ, nonlocalMaxMomentum_def]
  simp only [inner_zero_left, mul_zero, sub_zero, smul_zero, add_zero]
  congr 2
  rw [← hbc']
  calc splitTraceMinus ⟨(ψ : L2Real), hψ⟩ +
        I / 2 * (I * splitTraceMinus ⟨(ψ : L2Real), hψ⟩ -
          I * Complex.exp (-I * α) * splitTracePlus ⟨(ψ : L2Real), hψ⟩)
      = (1 + (I * I) / 2) * splitTraceMinus ⟨(ψ : L2Real), hψ⟩ -
          (I * I) / 2 * Complex.exp (-I * α) * splitTracePlus ⟨(ψ : L2Real), hψ⟩ := by ring
    _ = 1 / 2 * splitTraceMinus ⟨(ψ : L2Real), hψ⟩ +
          1 / 2 * Complex.exp (-I * α) * splitTracePlus ⟨(ψ : L2Real), hψ⟩ := by
        rw [Complex.I_mul_I]; ring

/-- Domain density of `singleMomentum v α`. -/
theorem dense_singleMomentum_domain (v : L2Real) (α : ℝ) :
    Dense ((singleMomentum v α).domain : Set L2Real) := by
  rw [singleMomentum_def]; exact dense_nonlocalMomentum_domain _ _ α

/-- Formal symmetry of `singleMomentum v α`. -/
theorem isFormalAdjoint_singleMomentum (v : L2Real) (α : ℝ) :
    (singleMomentum v α).IsFormalAdjoint (singleMomentum v α) := by
  rw [singleMomentum_def]; exact isFormalAdjoint_nonlocalMomentum _ _ α

end DomainAndSingleReduction

/-! ### Remark 3.1: abstract Hilbert-space rank-two resolvent perturbation and Erratum E3 -/

section AbstractRankTwoPerturbation

/-- Symmetric rank-at-most-two bounded operator
`V ψ = ⟨ψ, v₂⟩ v₁ + ⟨ψ, v₁⟩ v₂ = ⟪v₂, ψ⟫_ℂ • v₁ + ⟪v₁, ψ⟫_ℂ • v₂` on a complex Hilbert space
`H` (`paper_DN_en_05.tex` Remark `3.1` line 669). -/
def rankTwoSymmPerturb {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v₁ v₂ : H) : H →L[ℂ] H :=
  (innerSL ℂ v₂).smulRight v₁ + (innerSL ℂ v₁).smulRight v₂

@[simp, grind =] theorem rankTwoSymmPerturb_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (v₁ v₂ ψ : H) :
    rankTwoSymmPerturb v₁ v₂ ψ = ⟪v₂, ψ⟫_ℂ • v₁ + ⟪v₁, ψ⟫_ℂ • v₂ := by
  simp [rankTwoSymmPerturb]

/-- `rankTwoSymmPerturb v₁ v₂` is bounded self-adjoint on `H`. -/
theorem isSelfAdjoint_rankTwoSymmPerturb {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (v₁ v₂ : H) :
    IsSelfAdjoint (rankTwoSymmPerturb v₁ v₂) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro φ ψ
  change ⟪rankTwoSymmPerturb v₁ v₂ φ, ψ⟫_ℂ = ⟪φ, rankTwoSymmPerturb v₁ v₂ ψ⟫_ℂ
  simp only [rankTwoSymmPerturb_apply, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, inner_conj_symm φ v₁, inner_conj_symm φ v₂]
  ring

/-- Repaired `2 × 2` numeric Krein matrix `Γ(z)` for `((rankTwoSymmPerturb v₁ v₂) +ᵥ A - z I)⁻¹`:
`Γ_{00} = ⟨R_z v₁, v₁⟩ = ⟪v₁, R_z v₁⟫_ℂ`, `Γ_{01} = 1 + ⟨R_z v₂, v₁⟩ = 1 + ⟪v₁, R_z v₂⟫_ℂ`,
`Γ_{10} = 1 + ⟨R_z v₁, v₂⟩ = 1 + ⟪v₂, R_z v₁⟫_ℂ`, `Γ_{11} = ⟨R_z v₂, v₂⟩ = ⟪v₂, R_z v₂⟫_ℂ`
(see Erratum E3). -/
def rankTwoGamma {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (R : H →L[ℂ] H) (v₁ v₂ : H) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![⟪v₁, R v₁⟫_ℂ, 1 + ⟪v₁, R v₂⟫_ℂ;
     1 + ⟪v₂, R v₁⟫_ℂ, ⟪v₂, R v₂⟫_ℂ]

/-- **Remark 3.1 (repaired Krein rank-two resolvent formula)**: for any self-adjoint operator `A`
on a complex Hilbert space `H`, `v₁, v₂ ∈ H`, and nonreal `z`, the perturbed operator
`V +ᵥ A` (`V = rankTwoSymmPerturb v₁ v₂`) is self-adjoint,
`det (rankTwoGamma (A.subInv z) v₁ v₂) ≠ 0`, and
`((V +ᵥ A).subInv z) h = R_z h - c₀ • R_z v₁ - c₁ • R_z v₂`
where `(c₀, c₁)^T = (rankTwoGamma R_z v₁ v₂)⁻¹ (⟨R_z h, v₁⟩, ⟨R_z h, v₂⟩)^T`. -/
theorem subInv_rankTwoSymmPerturb_vadd {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (v₁ v₂ : H) {z : ℂ} (hz : z.im ≠ 0) :
    let V := rankTwoSymmPerturb v₁ v₂
    let B := (V : H →ₗ[ℂ] H) +ᵥ A
    let R := A.subInv z
    let Γ := rankTwoGamma R v₁ v₂
    IsSelfAdjoint B ∧
      Γ.det ≠ 0 ∧
      ∀ h : H,
        let c : Fin 2 → ℂ := Γ⁻¹ *ᵥ ![⟪v₁, R h⟫_ℂ, ⟪v₂, R h⟫_ℂ]
        B.subInv z h = R h - c 0 • R v₁ - c 1 • R v₂ := by
  intro V B R Γ
  have hB : IsSelfAdjoint B :=
    LinearPMap.isSelfAdjoint_perturb_bounded hA (isSelfAdjoint_rankTwoSymmPerturb v₁ v₂)
  have hzA : z ∈ A.resolventSet := hA.mem_resolventSet_of_im_ne_zero hz
  have hzB : z ∈ B.resolventSet := hB.mem_resolventSet_of_im_ne_zero hz
  have hR_dom (w : H) : R w ∈ A.domain := by
    rw [show R = A.subInv z from rfl, LinearPMap.subInv_eq_neg_resolvent hzA]
    exact A.domain.neg_mem (LinearPMap.resolvent_mem_domain hzA w)
  have hA_sub (w : H) : A ⟨R w, hR_dom w⟩ - z • R w = w := by
    have hs := LinearPMap.smul_sub_apply_resolvent hzA w
    have hneg : R w = -A.resolvent z w := by
      rw [show R = A.subInv z from rfl, LinearPMap.subInv_eq_neg_resolvent hzA]; rfl
    have hsub : (⟨R w, hR_dom w⟩ : A.domain) =
        -⟨A.resolvent z w, LinearPMap.resolvent_mem_domain hzA w⟩ := Subtype.ext hneg
    rw [hsub, LinearPMap.map_neg, hneg, smul_neg]
    linear_combination (norm := module) hs
  have hdet : Γ.det ≠ 0 := by
    intro hdet0
    obtain ⟨d, hd_ne, hmul0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet0
    let u : H := d 0 • R v₁ + d 1 • R v₂
    have hu_domA : u ∈ A.domain :=
      A.domain.add_mem (A.domain.smul_mem (d 0) (hR_dom v₁))
        (A.domain.smul_mem (d 1) (hR_dom v₂))
    have hu_domB : u ∈ B.domain := by simpa [B] using hu_domA
    have hrow0 : ⟪v₁, R v₁⟫_ℂ * d 0 + (1 + ⟪v₁, R v₂⟫_ℂ) * d 1 = 0 := by
      simpa [Γ, rankTwoGamma, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        congrFun hmul0 0
    have hrow1 : (1 + ⟪v₂, R v₁⟫_ℂ) * d 0 + ⟪v₂, R v₂⟫_ℂ * d 1 = 0 := by
      simpa [Γ, rankTwoGamma, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        congrFun hmul0 1
    have hv1u : ⟪v₁, u⟫_ℂ = -d 1 := by
      dsimp [u]; rw [inner_add_right, inner_smul_right, inner_smul_right]
      linear_combination hrow0
    have hv2u : ⟪v₂, u⟫_ℂ = -d 0 := by
      dsimp [u]; rw [inner_add_right, inner_smul_right, inner_smul_right]
      linear_combination hrow1
    have hAu : A ⟨u, hu_domA⟩ - z • u = d 0 • v₁ + d 1 • v₂ := by
      have hsplit : (⟨u, hu_domA⟩ : A.domain) =
          d 0 • ⟨R v₁, hR_dom v₁⟩ + d 1 • ⟨R v₂, hR_dom v₂⟩ := Subtype.ext rfl
      rw [hsplit, LinearPMap.map_add, LinearPMap.map_smul, LinearPMap.map_smul]
      dsimp [u]
      rw [smul_add, smul_comm z (d 0), smul_comm z (d 1)]
      linear_combination (norm := module) d 0 • hA_sub v₁ + d 1 • hA_sub v₂
    have hBu : B ⟨u, hu_domB⟩ - z • u = 0 := by
      change V u + A ⟨u, hu_domA⟩ - z • u = 0
      have hVu : V u = -(d 0 • v₁ + d 1 • v₂) := by
        dsimp [V]; rw [rankTwoSymmPerturb_apply, hv2u, hv1u]; module
      rw [add_sub_assoc, hAu, hVu]; abel
    have hu0 : u = 0 := by
      have hsubB : B.subInv z (B ⟨u, hu_domB⟩ - z • u) = u := by
        rw [LinearPMap.subInv_eq_neg_resolvent hzB, neg_apply,
          show B ⟨u, hu_domB⟩ - z • u = -(z • u - B ⟨u, hu_domB⟩) by abel, map_neg, neg_neg]
        exact LinearPMap.resolvent_smul_sub_apply hzB ⟨u, hu_domB⟩
      rw [hBu, map_zero] at hsubB; exact hsubB.symm
    have hd0 : d 0 = 0 := by simpa [hu0] using hv2u.symm
    have hd1 : d 1 = 0 := by simpa [hu0] using hv1u.symm
    exact hd_ne (funext fun i ↦ by fin_cases i <;> simp [hd0, hd1])
  refine ⟨hB, hdet, ?_⟩
  let S : H →L[ℂ] H :=
    R - ((Γ⁻¹ 0 0) • (innerSL ℂ v₁).comp R + (Γ⁻¹ 0 1) • (innerSL ℂ v₂).comp R).smulRight (R v₁) -
      ((Γ⁻¹ 1 0) • (innerSL ℂ v₁).comp R + (Γ⁻¹ 1 1) • (innerSL ℂ v₂).comp R).smulRight (R v₂)
  have hS_eq (h : H) :
      let c : Fin 2 → ℂ := Γ⁻¹ *ᵥ ![⟪v₁, R h⟫_ℂ, ⟪v₂, R h⟫_ℂ]
      S h = R h - c 0 • R v₁ - c 1 • R v₂ := by
    intro c
    dsimp [S, c, Matrix.mulVec, dotProduct]
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp [add_smul]
  have hS_dom (h : H) : S h ∈ B.domain := by
    rw [hS_eq h]
    change _ ∈ A.domain
    exact A.domain.sub_mem
      (A.domain.sub_mem (hR_dom h) (A.domain.smul_mem _ (hR_dom v₁)))
      (A.domain.smul_mem _ (hR_dom v₂))
  have hS_right (h : H) : B ⟨S h, hS_dom h⟩ - z • S h = h := by
    let b : Fin 2 → ℂ := ![⟪v₁, R h⟫_ℂ, ⟪v₂, R h⟫_ℂ]
    let c : Fin 2 → ℂ := Γ⁻¹ *ᵥ b
    have hmul : Γ *ᵥ c = b := by
      dsimp [c]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Γ (isUnit_iff_ne_zero.2 hdet),
        Matrix.one_mulVec]
    have hrow0 : ⟪v₁, R v₁⟫_ℂ * c 0 + (1 + ⟪v₁, R v₂⟫_ℂ) * c 1 = ⟪v₁, R h⟫_ℂ := by
      simpa [Γ, rankTwoGamma, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        congrFun hmul 0
    have hrow1 : (1 + ⟪v₂, R v₁⟫_ℂ) * c 0 + ⟪v₂, R v₂⟫_ℂ * c 1 = ⟪v₂, R h⟫_ℂ := by
      simpa [Γ, rankTwoGamma, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        congrFun hmul 1
    have hSh : S h = R h - c 0 • R v₁ - c 1 • R v₂ := hS_eq h
    have hv1 : ⟪v₁, S h⟫_ℂ = c 1 := by
      rw [hSh, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right]
      linear_combination -hrow0
    have hv2 : ⟪v₂, S h⟫_ℂ = c 0 := by
      rw [hSh, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right]
      linear_combination -hrow1
    have hdomA : S h ∈ A.domain := hS_dom h
    have hAS : A ⟨S h, hdomA⟩ - z • S h = h - c 0 • v₁ - c 1 • v₂ := by
      have hsplit : (⟨S h, hdomA⟩ : A.domain) =
          ⟨R h, hR_dom h⟩ - c 0 • ⟨R v₁, hR_dom v₁⟩ - c 1 • ⟨R v₂, hR_dom v₂⟩ :=
        Subtype.ext hSh
      rw [hsplit, LinearPMap.map_sub, LinearPMap.map_sub, LinearPMap.map_smul,
        LinearPMap.map_smul, hSh, smul_sub, smul_sub, smul_comm z (c 0), smul_comm z (c 1)]
      linear_combination (norm := module) hA_sub h - c 0 • hA_sub v₁ - c 1 • hA_sub v₂
    change V (S h) + A ⟨S h, hdomA⟩ - z • S h = h
    have hVS : V (S h) = c 0 • v₁ + c 1 • v₂ := by
      dsimp [V]; rw [rankTwoSymmPerturb_apply, hv2, hv1]
    rw [add_sub_assoc, hAS, hVS]; abel
  have hsub_eq : B.subInv z = S := subInv_eq_of_rightInverse hzB S hS_dom hS_right
  intro h
  rw [hsub_eq, hS_eq h]

/-- **Erratum E3 counterexample** (`paper_DN_en_05.tex` Remark `3.1` lines 674–678): on
`L²(ℝ; ℂ)` with `A = 0`, unit vector `v₁ = v₂ = h = (Real.sqrt 2 : ℂ) • freeGreenLp (-I)`, and
`z = I`, the literal printed RHS `R_z h - d₀ • R_z v₁ - d₁ • R_z v₂` with
`d = Γ_printed(z)⁻¹ *ᵥ ![⟪v₁, h⟫_ℂ, ⟪v₂, h⟫_ℂ]` (missing `R_z` inside the inner products) does
**not** equal `((rankTwoSymmPerturb v₁ v₂ +ᵥ A).subInv z) h`. -/
theorem printedRankTwoFormula_counterexample :
    ∃ (A : L2Real →ₗ.[ℂ] L2Real), IsSelfAdjoint A ∧ ∃ (v₁ v₂ h : L2Real) (z : ℂ),
      z.im ≠ 0 ∧
      let V := rankTwoSymmPerturb v₁ v₂
      let B := (V : L2Real →ₗ[ℂ] L2Real) +ᵥ A
      let R := A.subInv z
      let Γp : Matrix (Fin 2) (Fin 2) ℂ :=
        !![⟪v₁, R v₁⟫_ℂ, 1 + ⟪v₂, R v₁⟫_ℂ;
           1 + ⟪v₁, R v₂⟫_ℂ, ⟪v₂, R v₂⟫_ℂ]
      let dp : Fin 2 → ℂ := Γp⁻¹ *ᵥ ![⟪v₁, h⟫_ℂ, ⟪v₂, h⟫_ℂ]
      B.subInv z h ≠ R h - dp 0 • R v₁ - dp 1 • R v₂ := by
  let A : L2Real →ₗ.[ℂ] L2Real := ((0 : L2Real →L[ℂ] L2Real) : L2Real →ₗ[ℂ] L2Real).toPMap ⊤
  have h0_sa : IsSelfAdjoint (0 : L2Real →L[ℂ] L2Real) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro x y; simp
  have hA : IsSelfAdjoint A := LinearPMap.isSelfAdjoint_toPMap_top h0_sa
  have hmI : (-I : ℂ).im ≠ 0 := by simp
  let e₀ : L2Real := ((Real.sqrt 2 : ℝ) : ℂ) • freeGreenLp (-I)
  have he₀_norm : ⟪e₀, e₀⟫_ℂ = 1 := by
    have hn : ‖freeGreenLp (-I)‖ = 1 / Real.sqrt 2 := by
      simpa using norm_freeGreen_eq hmI
    rw [show ⟪e₀, e₀⟫_ℂ = ((‖e₀‖ ^ 2 : ℝ) : ℂ) by simp [inner_self_eq_norm_sq_to_K]]
    have he₀_n : ‖e₀‖ = 1 := by
      change ‖((Real.sqrt 2 : ℝ) : ℂ) • freeGreenLp (-I)‖ = 1
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), hn]
      exact mul_one_div_cancel (Real.sqrt_ne_zero'.2 two_pos)
    simp [he₀_n]
  have hz : (I : ℂ).im ≠ 0 := by simp
  refine ⟨A, hA, e₀, e₀, e₀, I, hz, ?_⟩
  dsimp only
  let V := rankTwoSymmPerturb e₀ e₀
  let B := (V : L2Real →ₗ[ℂ] L2Real) +ᵥ A
  let R := A.subInv I
  have hR_eq : R = I • (1 : L2Real →L[ℂ] L2Real) := by
    refine subInv_eq_of_rightInverse (hA.mem_resolventSet_of_im_ne_zero hz)
      (I • (1 : L2Real →L[ℂ] L2Real)) (fun _ ↦ trivial) fun x ↦ ?_
    change (0 : L2Real) - I • (I • x) = x
    rw [smul_smul, Complex.I_mul_I, neg_one_smul, zero_sub, neg_neg]
  obtain ⟨_, hdet, hrep⟩ := subInv_rankTwoSymmPerturb_vadd hA e₀ e₀ hz
  have hRe₀ : R e₀ = I • e₀ := by simp [hR_eq]
  have hinner_R : ⟪e₀, R e₀⟫_ℂ = I := by rw [hRe₀, inner_smul_right, he₀_norm, mul_one]
  let Γ : Matrix (Fin 2) (Fin 2) ℂ := rankTwoGamma R e₀ e₀
  have hΓ_eq : Γ = !![I, 1 + I; 1 + I, I] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Γ, rankTwoGamma, hinner_R]
  have hinv_mul (u : Fin 2 → ℂ) : Γ⁻¹ *ᵥ (Γ *ᵥ u) = u := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Γ (isUnit_iff_ne_zero.2 hdet),
      Matrix.one_mulVec]
  have hne : (1 + 2 * I : ℂ) ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.re h0; norm_num at this
  have hI_div : I * (I / (1 + 2 * I)) + (1 + I) * (I / (1 + 2 * I)) = I := by
    calc I * (I / (1 + 2 * I)) + (1 + I) * (I / (1 + 2 * I))
        = (I + 2 * (I * I)) / (1 + 2 * I) := by ring
      _ = (I - 2) / (1 + 2 * I) := by rw [Complex.I_mul_I]; ring
      _ = I * (1 + 2 * I) / (1 + 2 * I) := by
        congr 1; calc I - 2 = I + 2 * (I * I) := by rw [Complex.I_mul_I]; ring
          _ = I * (1 + 2 * I) := by ring
      _ = I := mul_div_cancel_right₀ I hne
  have h1_div : I * (1 + 2 * I)⁻¹ + (1 + I) * (1 + 2 * I)⁻¹ = 1 := by
    calc I * (1 + 2 * I)⁻¹ + (1 + I) * (1 + 2 * I)⁻¹
        = (1 + 2 * I) * (1 + 2 * I)⁻¹ := by ring
      _ = 1 := mul_inv_cancel₀ hne
  have hB_val : ((V : L2Real →ₗ[ℂ] L2Real) +ᵥ A).subInv I e₀ =
      (1 - I / (1 + 2 * I) - I / (1 + 2 * I)) • R e₀ := by
    have h1 := hrep e₀
    dsimp only at h1
    have hc : ((rankTwoGamma (A.subInv I) e₀ e₀)⁻¹ *ᵥ
        ![⟪e₀, (A.subInv I) e₀⟫_ℂ, ⟪e₀, (A.subInv I) e₀⟫_ℂ]) =
        fun _ ↦ (I / (1 + 2 * I) : ℂ) := by
      have hmul : Γ *ᵥ (fun _ : Fin 2 ↦ (I / (1 + 2 * I) : ℂ)) = ![I, I] := by
        ext i; fin_cases i
        · simp [hΓ_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hI_div]
        · simp [hΓ_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
            show (1 + I) * (I / (1 + 2 * I)) + I * (I / (1 + 2 * I)) = I by
              rw [add_comm]; exact hI_div]
      have hinv := congrArg (Γ⁻¹ *ᵥ ·) hmul
      rw [hinv_mul] at hinv
      change (Γ⁻¹ *ᵥ ![⟪e₀, R e₀⟫_ℂ, ⟪e₀, R e₀⟫_ℂ]) = _
      rw [hinner_R]
      exact hinv.symm
    rw [h1, hc]
    change R e₀ - (I / (1 + 2 * I)) • R e₀ - (I / (1 + 2 * I)) • R e₀ = _
    module
  intro hbad
  have hΓp : (!![⟪e₀, (A.subInv I) e₀⟫_ℂ, 1 + ⟪e₀, (A.subInv I) e₀⟫_ℂ;
      1 + ⟪e₀, (A.subInv I) e₀⟫_ℂ, ⟪e₀, (A.subInv I) e₀⟫_ℂ] : Matrix (Fin 2) (Fin 2) ℂ) = Γ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Γ, R, rankTwoGamma]
  have hdp : (Γ⁻¹ *ᵥ ![⟪e₀, e₀⟫_ℂ, ⟪e₀, e₀⟫_ℂ]) =
      fun _ ↦ ((1 : ℂ) / (1 + 2 * I)) := by
    have hmul : Γ *ᵥ (fun _ : Fin 2 ↦ ((1 : ℂ) / (1 + 2 * I))) = ![1, 1] := by
      ext i; fin_cases i
      · simp [hΓ_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h1_div]
      · simp [hΓ_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          show (1 + I) * (1 + 2 * I)⁻¹ + I * (1 + 2 * I)⁻¹ = 1 by rw [add_comm]; exact h1_div]
    have hinv := congrArg (Γ⁻¹ *ᵥ ·) hmul
    rw [hinv_mul] at hinv
    rw [he₀_norm]
    exact hinv.symm
  have hbad' : ((V : L2Real →ₗ[ℂ] L2Real) +ᵥ A).subInv I e₀ =
      (1 - (1 : ℂ) / (1 + 2 * I) - (1 : ℂ) / (1 + 2 * I)) • R e₀ := by
    rw [hΓp, hdp] at hbad
    change ((V : L2Real →ₗ[ℂ] L2Real) +ᵥ A).subInv I e₀ =
      R e₀ - ((1 : ℂ) / (1 + 2 * I)) • R e₀ - ((1 : ℂ) / (1 + 2 * I)) • R e₀ at hbad
    rw [hbad]
    module
  have heq : (1 - I / (1 + 2 * I) - I / (1 + 2 * I)) • R e₀ =
      (1 - (1 : ℂ) / (1 + 2 * I) - (1 : ℂ) / (1 + 2 * I)) • R e₀ :=
    hB_val.symm.trans hbad'
  have h0 := congrArg (fun w : L2Real ↦ ⟪e₀, w⟫_ℂ) heq
  simp only [inner_smul_right, hinner_R] at h0
  have h1 : 1 - I / (1 + 2 * I) - I / (1 + 2 * I) =
      1 - (1 : ℂ) / (1 + 2 * I) - (1 : ℂ) / (1 + 2 * I) := mul_right_cancel₀ I_ne_zero h0
  have h2 : (I - 1) * (2 / (1 + 2 * I)) = 0 := by linear_combination -h1
  have hdiv_ne : (2 / (1 + 2 * I) : ℂ) ≠ 0 := div_ne_zero two_ne_zero hne
  have hI1 : (I : ℂ) = 1 := sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right hdiv_ne)
  have hre := congrArg Complex.re hI1
  norm_num at hre

end AbstractRankTwoPerturbation

end

end Papers.arxiv_2312_15775
