module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaodong Cheng, Tudor C. Ionescu,
   "Time-Domain Moment Matching for Second-Order Systems [Extended Version]", arXiv:2305.01254
   (v3), https://arxiv.org/abs/2305.01254. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01254.Moments

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Two-Sided Second-Order Moment Matching and Pole Placement

Formalizes the two-sided moment matching and pole-placement parts of Section IV
(`main_V05arXiv_ExtendedVersion.tex`, lines 690–806, and Appendices D–F) of `arXiv:2305.01254v3`:

1. **Proposition 7 (`lines 732–738`, Appendix D)**: differential-algebraic identity
   `HasDerivAt d (Q *ᵥ d t + (UpsMat * sys.B * L) *ᵥ ω t) t` on the invariant manifold
   `x = PiMat *ᵥ ω` for Eqs. (23)–(24) and (1).
2. **Theorem 2 (`lines 742–763`, Appendix E)**:
   - `twoSidedReducedG` (Eq. (26), with `F₀ = Π† K Π`, `H₀ = C_p Π`) and `twoSidedReducedH`
     (Eq. (27), with `G = Υ B`, `F₀ = Υ K Υ†`), membership in `reducedFamilyG`/`reducedFamilyH`,
     and left/right Sylvester identities (`P_S = 1`, `P_Q = Υ Π` for `twoSidedReducedG` and
     `P_S = Υ Π`, `P_Q = 1` for `twoSidedReducedH`).
   - Sharp simultaneous SISO moment matching (`SecondOrderMomentsEqAtSpectrum`) and MIMO diagonal
     tangential matching at both `σ(S)` and `σ(Q)` under pairwise spectrum disjointness.
   - Similarity equivalence (`IsCoordinateEquivalent`) between `twoSidedReducedG` and
     `twoSidedReducedH` via `T = Υ Π`.
   - Genuine-carrier counterexamples (`erratum_twoSided_nonUniqueness_counterexample` refuting
     the uniqueness claim in Parts 1–2, plus `erratum_twoSided_threeWayIntersection_counterexample`
     showing sharpness of pairwise disjointness over three-way disjointness).
3. **Theorem 3 (`lines 787–798`, Appendix F)**:
   - Algebraic factorization Eq. (72) and proof that `matrixSpectrum Q_p ⊆ red.poleSet` for
     `reducedFamilyG` under Eq. (28) (`C_p0 Π = 0`, `C_p1 Π = 0`), full row rank
     `(Ups_p * Π).rank = Fintype.card κ`, and the pole-placement constraints.
4. **Joint `Fin 2 → Fin 1` non-vacuity witnesses** for two-sided matching and pole placement.

## Main declarations

- `Papers.«arxiv-2305.01254».twoSidedInterconnection_rhs_eq`,
  `Papers.«arxiv-2305.01254».twoSidedInterconnection_hasDerivAt`.
- `Papers.«arxiv-2305.01254».IsCoordinateEquivalent`,
  `Papers.«arxiv-2305.01254».IsCoordinateEquivalent.poleSet_and_transferFun_eq`,
  `Papers.«arxiv-2305.01254».IsCoordinateEquivalent.complexMoment_eq`.
- `Papers.«arxiv-2305.01254».twoSidedReducedG`,
  `Papers.«arxiv-2305.01254».twoSidedReducedH`,
  `Papers.«arxiv-2305.01254».twoSidedReducedG_eq_reducedFamilyG`,
  `Papers.«arxiv-2305.01254».twoSidedReducedH_eq_reducedFamilyH`,
  `Papers.«arxiv-2305.01254».twoSidedReducedG_isCoordinateEquivalent_twoSidedReducedH`,
  `Papers.«arxiv-2305.01254».isLeftSecondOrderSylvester_twoSidedReducedG`,
  `Papers.«arxiv-2305.01254».isRightSecondOrderSylvester_twoSidedReducedH`,
  `Papers.«arxiv-2305.01254».twoSidedReducedH_output_eq`,
  `Papers.«arxiv-2305.01254».twoSidedReduced_matches_siso`,
  `Papers.«arxiv-2305.01254».twoSidedReduced_matches_mimo_diagonal`,
  `Papers.«arxiv-2305.01254».erratum_twoSided_threeWayIntersection_counterexample`,
  `Papers.«arxiv-2305.01254».erratum_twoSided_nonUniqueness_counterexample`.
- `Papers.«arxiv-2305.01254».polePlacement_pencil_factorization`,
  `Papers.«arxiv-2305.01254».matrixSpectrum_subset_poleSet_reducedFamilyG`,
  `Papers.«arxiv-2305.01254».matrixSpectrum_subset_poleSet_reducedFamilyG_of_vecMul_inj`,
  `Papers.«arxiv-2305.01254».exists_twoSided_fin2_to_fin1_witness`,
  `Papers.«arxiv-2305.01254».exists_polePlacement_fin2_to_fin1_witness`.

## Source correspondence

Corresponds to `main_V05arXiv_ExtendedVersion.tex`
(`arXiv:2305.01254v3`), Section IV (`lines 690–806`) and Appendices D–F: Proposition 7
(`line 732`), Theorem 2 (`line 742`, Eqs. (26)–(27)), and Theorem 3 (`line 787`, Eqs. (28), (72)).

## Formalization notes

- `main_V05arXiv_ExtendedVersion.tex:2154` (Proposition 7 proof): prints `- Q R_1 Π` instead of
  `- Q R C_1 Π`; proved with the exact factors in `twoSidedInterconnection_rhs_eq` and
  `twoSidedInterconnection_hasDerivAt`.
- `main_V05arXiv_ExtendedVersion.tex:750, 755, 2199` (Theorem 2, Parts 1–2): uniqueness in
  Eqs. (17)–(18) fails; refuted by `erratum_twoSided_nonUniqueness_counterexample`
  (`erratum_twoSided_threeWayIntersection_counterexample` also documents why pairwise disjointness
  cannot be relaxed to three-way disjointness).
- `main_V05arXiv_ExtendedVersion.tex:757–758, 2169` (Theorem 2): Eq. (27) omits repeating
  `G = Υ B` (fixed by Eq. (18)), and proof line 2169 prints `F₀ = Π† K` missing right factor `Π`.
- `main_V05arXiv_ExtendedVersion.tex:783, 2261` (Theorem 3): setup prints `C_{p0}ᵀ, C_{p1}ᵀ ∈
  ker(Π)` instead of `ker(Πᵀ)`; proof omits the eigenvector on `F₂⁻¹ ρ(λ)` and assumes `F₂⁻¹`
  unnecessarily (`matrixSpectrum_subset_poleSet_reducedFamilyG` drops `IsUnit F₂`).
-/

public section

namespace Papers.arxiv_2305_01254

open scoped Matrix

/-! ### 1. Two-Sided Interconnection Manifold Dynamics (Proposition 7, lines 732–739, Appendix D) -/

section Interconnection

/-- **Algebraic identity underlying the two-sided interconnection (Appendix D,
`main_V05arXiv_ExtendedVersion.tex:2151–2156`)**:
from `sys.IsRightSecondOrderSylvester S L PiMat` and `sys.IsLeftSecondOrderSylvester Q R UpsMat`,
`(R * sys.Cp) * PiMat + UpsMat * sys.D * PiMat * S + UpsMat * sys.M * PiMat * S^2` equals
`Q * (Q * UpsMat * sys.M + UpsMat * sys.D - R * sys.Cv) * PiMat + UpsMat * sys.B * L`. -/
theorem twoSidedInterconnection_rhs_eq {n p q ν 𝕜 : Type*} [Fintype n] [Fintype p] [Fintype q]
    [Fintype ν] [DecidableEq ν] [CommRing 𝕜]
    {sys : SecondOrderSystem n p q 𝕜} {S Q : Matrix ν ν 𝕜} {L : Matrix p ν 𝕜} {R : Matrix ν q 𝕜}
    {PiMat : Matrix n ν 𝕜} {UpsMat : Matrix ν n 𝕜}
    (hSylvR : sys.IsRightSecondOrderSylvester S L PiMat)
    (hSylvL : sys.IsLeftSecondOrderSylvester Q R UpsMat) :
    R * sys.Cp * PiMat + UpsMat * sys.D * PiMat * S + UpsMat * sys.M * PiMat * S ^ 2 =
      Q * (Q * UpsMat * sys.M + UpsMat * sys.D - R * sys.Cv) * PiMat + UpsMat * sys.B * L := by
  have hR := congrArg (UpsMat * ·) (SecondOrderSystem.isRightSecondOrderSylvester_iff.mp hSylvR)
  have hL := congrArg (· * PiMat) (SecondOrderSystem.isLeftSecondOrderSylvester_iff.mp hSylvL)
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc] at hR hL
  have hRCp : R * (sys.Cp * PiMat) =
      Q * (Q * (UpsMat * (sys.M * PiMat))) + Q * (UpsMat * (sys.D * PiMat)) +
        UpsMat * (sys.K * PiMat) - Q * (R * (sys.Cv * PiMat)) := by
    rw [sq, Matrix.mul_assoc Q Q] at hL
    have hL' := hL.symm
    calc R * (sys.Cp * PiMat)
        = R * (sys.Cp * PiMat) + Q * (R * (sys.Cv * PiMat)) - Q * (R * (sys.Cv * PiMat)) := by
          abel
      _ = Q * (Q * (UpsMat * (sys.M * PiMat))) + Q * (UpsMat * (sys.D * PiMat)) +
            UpsMat * (sys.K * PiMat) - Q * (R * (sys.Cv * PiMat)) := by rw [← hL']
  calc
    R * sys.Cp * PiMat + UpsMat * sys.D * PiMat * S + UpsMat * sys.M * PiMat * S ^ 2
        = R * (sys.Cp * PiMat) + (UpsMat * (sys.D * (PiMat * S)) +
            UpsMat * (sys.M * (PiMat * S ^ 2))) := by
          simp only [Matrix.mul_assoc, add_assoc]
    _ = Q * (Q * (UpsMat * (sys.M * PiMat))) + Q * (UpsMat * (sys.D * PiMat)) -
          Q * (R * (sys.Cv * PiMat)) +
          (UpsMat * (sys.M * (PiMat * S ^ 2)) + UpsMat * (sys.D * (PiMat * S)) +
            UpsMat * (sys.K * PiMat)) := by
          rw [hRCp]; abel
    _ = Q * (Q * UpsMat * sys.M + UpsMat * sys.D - R * sys.Cv) * PiMat +
          UpsMat * sys.B * L := by
          rw [hR]; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
            Matrix.mul_assoc]

private lemma hasDerivAt_mulVec_comp {a b : Type*} [Fintype b] (A : Matrix a b ℝ)
    {f : ℝ → b → ℝ} {f' : b → ℝ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ A *ᵥ f s) (A *ᵥ f') t := by
  rw [hasDerivAt_pi] at hf ⊢
  intro i
  simp only [Matrix.mulVec, dotProduct]
  exact HasDerivAt.fun_sum fun j _ ↦ (hf j).const_mul (A i j)

/-- **Proposition 7 (`main_V05arXiv_ExtendedVersion.tex:732–739`, Appendix D) — Real Time-Domain
Interconnection ODE**:
if `ω' = S ω`, `x = Π ω`, `ϖ' = Q ϖ + R (C_p x + C_v x')`, and `d = ϖ + (Q Υ M + Υ D - R C_v) x
+ Υ M x'` with `Π` and `Υ` solving (13) and (14), then
`d'(t) = Q d(t) + Υ B L ω(t)` for every `t : ℝ`. -/
theorem twoSidedInterconnection_hasDerivAt {n p q ν : Type*} [Fintype n] [Fintype p] [Fintype q]
    [Fintype ν] [DecidableEq ν]
    {sys : SecondOrderSystem n p q ℝ} {S Q : Matrix ν ν ℝ} {L : Matrix p ν ℝ} {R : Matrix ν q ℝ}
    {PiMat : Matrix n ν ℝ} {UpsMat : Matrix ν n ℝ}
    (hSylvR : sys.IsRightSecondOrderSylvester S L PiMat)
    (hSylvL : sys.IsLeftSecondOrderSylvester Q R UpsMat)
    {ω varpi : ℝ → ν → ℝ}
    (hω : ∀ t, HasDerivAt ω (S *ᵥ ω t) t)
    (hvarpi : ∀ t, HasDerivAt varpi
      (Q *ᵥ varpi t + R *ᵥ (sys.Cp *ᵥ (PiMat *ᵥ ω t) + sys.Cv *ᵥ (PiMat *ᵥ (S *ᵥ ω t)))) t)
    (t : ℝ) :
    let x : ℝ → n → ℝ := fun s ↦ PiMat *ᵥ ω s
    let x' : ℝ → n → ℝ := fun s ↦ PiMat *ᵥ (S *ᵥ ω s)
    let d : ℝ → ν → ℝ := fun s ↦
      varpi s + (Q * UpsMat * sys.M + UpsMat * sys.D - R * sys.Cv) *ᵥ x s +
        (UpsMat * sys.M) *ᵥ x' s
    HasDerivAt d (Q *ᵥ d t + (UpsMat * sys.B * L) *ᵥ ω t) t := by
  dsimp only
  have hx : HasDerivAt (fun s ↦ PiMat *ᵥ ω s) (PiMat *ᵥ (S *ᵥ ω t)) t :=
    hasDerivAt_mulVec_comp PiMat (hω t)
  have hx' : HasDerivAt (fun s ↦ PiMat *ᵥ (S *ᵥ ω s)) (PiMat *ᵥ (S *ᵥ (S *ᵥ ω t))) t :=
    hasDerivAt_mulVec_comp PiMat (hasDerivAt_mulVec_comp S (hω t))
  have h1 : HasDerivAt
      (fun s ↦ (Q * UpsMat * sys.M + UpsMat * sys.D - R * sys.Cv) *ᵥ (PiMat *ᵥ ω s))
      ((Q * UpsMat * sys.M + UpsMat * sys.D - R * sys.Cv) *ᵥ (PiMat *ᵥ (S *ᵥ ω t))) t :=
    hasDerivAt_mulVec_comp _ hx
  have h2 : HasDerivAt (fun s ↦ (UpsMat * sys.M) *ᵥ (PiMat *ᵥ (S *ᵥ ω s)))
      ((UpsMat * sys.M) *ᵥ (PiMat *ᵥ (S *ᵥ (S *ᵥ ω t)))) t :=
    hasDerivAt_mulVec_comp _ hx'
  refine ((hvarpi t).add h1 |>.add h2).congr_deriv ?_
  have hid := congrArg (· *ᵥ ω t) (twoSidedInterconnection_rhs_eq hSylvR hSylvL)
  rw [sq, ← Matrix.mul_assoc (UpsMat * sys.M * PiMat) S S] at hid
  simp only [Matrix.add_mulVec] at hid
  have h1s : R *ᵥ (sys.Cp *ᵥ (PiMat *ᵥ ω t) + sys.Cv *ᵥ (PiMat *ᵥ (S *ᵥ ω t))) +
      (Q * UpsMat * sys.M + UpsMat * sys.D - R * sys.Cv) *ᵥ (PiMat *ᵥ (S *ᵥ ω t)) +
      (UpsMat * sys.M) *ᵥ (PiMat *ᵥ (S *ᵥ (S *ᵥ ω t))) =
      ((R * sys.Cp * PiMat) *ᵥ ω t + (UpsMat * sys.D * PiMat * S) *ᵥ ω t +
        (UpsMat * sys.M * PiMat * S * S) *ᵥ ω t) +
        (Q * UpsMat * sys.M) *ᵥ (PiMat *ᵥ (S *ᵥ ω t)) := by
    simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.sub_mul, Matrix.add_mul,
      Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.mul_assoc]
    abel
  have h2s : ((Q * (Q * UpsMat * sys.M + UpsMat * sys.D - R * sys.Cv) * PiMat) *ᵥ ω t +
      (UpsMat * sys.B * L) *ᵥ ω t) + (Q * UpsMat * sys.M) *ᵥ (PiMat *ᵥ (S *ᵥ ω t)) =
      Q *ᵥ ((Q * UpsMat * sys.M + UpsMat * sys.D - R * sys.Cv) *ᵥ (PiMat *ᵥ ω t) +
        (UpsMat * sys.M) *ᵥ (PiMat *ᵥ (S *ᵥ ω t))) +
      (UpsMat * sys.B * L) *ᵥ ω t := by
    simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_assoc]; abel
  calc
    Q *ᵥ varpi t + R *ᵥ (sys.Cp *ᵥ (PiMat *ᵥ ω t) + sys.Cv *ᵥ (PiMat *ᵥ (S *ᵥ ω t))) +
        (Q * UpsMat * sys.M + UpsMat * sys.D - R * sys.Cv) *ᵥ (PiMat *ᵥ (S *ᵥ ω t)) +
        (UpsMat * sys.M) *ᵥ (PiMat *ᵥ (S *ᵥ (S *ᵥ ω t)))
        = Q *ᵥ varpi t + (R *ᵥ (sys.Cp *ᵥ (PiMat *ᵥ ω t) + sys.Cv *ᵥ (PiMat *ᵥ (S *ᵥ ω t))) +
            (Q * UpsMat * sys.M + UpsMat * sys.D - R * sys.Cv) *ᵥ (PiMat *ᵥ (S *ᵥ ω t)) +
            (UpsMat * sys.M) *ᵥ (PiMat *ᵥ (S *ᵥ (S *ᵥ ω t)))) := by abel
    _ = Q *ᵥ varpi t + (((R * sys.Cp * PiMat) *ᵥ ω t + (UpsMat * sys.D * PiMat * S) *ᵥ ω t +
            (UpsMat * sys.M * PiMat * S * S) *ᵥ ω t) +
            (Q * UpsMat * sys.M) *ᵥ (PiMat *ᵥ (S *ᵥ ω t))) := by rw [h1s]
    _ = Q *ᵥ varpi t + (((Q * (Q * UpsMat * sys.M + UpsMat * sys.D - R * sys.Cv) * PiMat) *ᵥ ω t +
            (UpsMat * sys.B * L) *ᵥ ω t) + (Q * UpsMat * sys.M) *ᵥ (PiMat *ᵥ (S *ᵥ ω t))) := by
          rw [hid]
    _ = Q *ᵥ varpi t + (Q *ᵥ ((Q * UpsMat * sys.M + UpsMat * sys.D - R * sys.Cv) *ᵥ
            (PiMat *ᵥ ω t) + (UpsMat * sys.M) *ᵥ (PiMat *ᵥ (S *ᵥ ω t))) +
            (UpsMat * sys.B * L) *ᵥ ω t) := by rw [h2s]
    _ = Q *ᵥ (varpi t + (Q * UpsMat * sys.M + UpsMat * sys.D - R * sys.Cv) *ᵥ (PiMat *ᵥ ω t) +
            (UpsMat * sys.M) *ᵥ (PiMat *ᵥ (S *ᵥ ω t))) + (UpsMat * sys.B * L) *ᵥ ω t := by
          simp only [Matrix.mulVec_add]; abel

end Interconnection

/-! ### 2. Two-Sided Reduced Models, Moment Matching, Equivalence, and Counterexamples -/

section CoordinateEquivalence

/-- Coordinate-transformation equivalence between two second-order systems (Appendix E,
`main_V05arXiv_ExtendedVersion.tex:2215`):
there exists invertible `T` with `M₂ = T M₁ T⁻¹`, `D₂ = T D₁ T⁻¹`, `K₂ = T K₁ T⁻¹`,
`B₂ = T B₁`, `Cp₂ = Cp₁ T⁻¹`, `Cv₂ = Cv₁ T⁻¹`. -/
def IsCoordinateEquivalent {n₁ n₂ p q 𝕜 : Type*} [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂] [CommRing 𝕜]
    (sys₁ : SecondOrderSystem n₁ p q 𝕜) (sys₂ : SecondOrderSystem n₂ p q 𝕜) : Prop :=
  ∃ T : Matrix n₂ n₁ 𝕜, ∃ Tinv : Matrix n₁ n₂ 𝕜,
    T * Tinv = 1 ∧ Tinv * T = 1 ∧
    sys₂.M = T * sys₁.M * Tinv ∧ sys₂.D = T * sys₁.D * Tinv ∧ sys₂.K = T * sys₁.K * Tinv ∧
    sys₂.B = T * sys₁.B ∧ sys₂.Cp = sys₁.Cp * Tinv ∧ sys₂.Cv = sys₁.Cv * Tinv

theorem isCoordinateEquivalent_def {n₁ n₂ p q 𝕜 : Type*} [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂] [CommRing 𝕜]
    (sys₁ : SecondOrderSystem n₁ p q 𝕜) (sys₂ : SecondOrderSystem n₂ p q 𝕜) :
    IsCoordinateEquivalent sys₁ sys₂ =
      (∃ T : Matrix n₂ n₁ 𝕜, ∃ Tinv : Matrix n₁ n₂ 𝕜,
        T * Tinv = 1 ∧ Tinv * T = 1 ∧
        sys₂.M = T * sys₁.M * Tinv ∧ sys₂.D = T * sys₁.D * Tinv ∧ sys₂.K = T * sys₁.K * Tinv ∧
        sys₂.B = T * sys₁.B ∧ sys₂.Cp = sys₁.Cp * Tinv ∧ sys₂.Cv = sys₁.Cv * Tinv) := by rfl

/-- Coordinate-equivalent complex systems have identical pole sets and identical transfer
functions everywhere on `ℂ` (and hence identical moments at all non-poles). -/
theorem IsCoordinateEquivalent.poleSet_and_transferFun_eq {n₁ n₂ p q : Type*} [Fintype n₁]
    [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    {sys₁ : SecondOrderSystem n₁ p q ℂ} {sys₂ : SecondOrderSystem n₂ p q ℂ}
    (heq : IsCoordinateEquivalent sys₁ sys₂) :
    sys₂.poleSet = sys₁.poleSet ∧ ∀ s : ℂ, sys₂.transferFun s = sys₁.transferFun s := by
  obtain ⟨T, Tinv, hTTi, hTiT, hM, hD, hK, hB, hCp, hCv⟩ := heq
  have hQ : ∀ s : ℂ, Matrix.quadPencilEval sys₂.M sys₂.D sys₂.K s =
      T * Matrix.quadPencilEval sys₁.M sys₁.D sys₁.K s * Tinv := fun s ↦ by
    rw [Matrix.quadPencilEval_def, Matrix.quadPencilEval_def, hM, hD, hK]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  have hpole : sys₂.poleSet = sys₁.poleSet := by
    ext s
    rw [SecondOrderSystem.mem_poleSet_iff, SecondOrderSystem.mem_poleSet_iff,
      ← Matrix.exists_mulVec_eq_zero_iff, ← Matrix.exists_mulVec_eq_zero_iff]
    constructor
    · rintro ⟨w, hw, hQw⟩
      refine ⟨Tinv *ᵥ w, fun h0 ↦ hw ?_, ?_⟩
      · calc w = (T * Tinv) *ᵥ w := by rw [hTTi, Matrix.one_mulVec]
          _ = T *ᵥ (Tinv *ᵥ w) := (Matrix.mulVec_mulVec w T Tinv).symm
          _ = 0 := by rw [h0, Matrix.mulVec_zero]
      · have hmul : Matrix.quadPencilEval sys₁.M sys₁.D sys₁.K s *ᵥ (Tinv *ᵥ w) =
            Tinv *ᵥ ((T * Matrix.quadPencilEval sys₁.M sys₁.D sys₁.K s * Tinv) *ᵥ w) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Tinv T _, hTiT, Matrix.one_mul]
        rw [hmul, ← hQ s, hQw, Matrix.mulVec_zero]
    · rintro ⟨v, hv, hQv⟩
      refine ⟨T *ᵥ v, fun h0 ↦ hv ?_, ?_⟩
      · calc v = (Tinv * T) *ᵥ v := by rw [hTiT, Matrix.one_mulVec]
          _ = Tinv *ᵥ (T *ᵥ v) := (Matrix.mulVec_mulVec v Tinv T).symm
          _ = 0 := by rw [h0, Matrix.mulVec_zero]
      · rw [hQ s]
        have hmul : (T * Matrix.quadPencilEval sys₁.M sys₁.D sys₁.K s * Tinv) *ᵥ (T *ᵥ v) =
            T *ᵥ (Matrix.quadPencilEval sys₁.M sys₁.D sys₁.K s *ᵥ v) := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (T * _), hTiT, Matrix.mul_one,
            Matrix.mulVec_mulVec]
        rw [hmul, hQv, Matrix.mulVec_zero]
  refine ⟨hpole, fun s ↦ ?_⟩
  by_cases hs : s ∈ sys₁.poleSet
  · have hQ1 : ¬ IsUnit (Matrix.quadPencilEval sys₁.M sys₁.D sys₁.K s).det :=
      fun h ↦ (isUnit_iff_ne_zero.mp h) (SecondOrderSystem.mem_poleSet_iff.mp hs)
    have hQ2 : ¬ IsUnit (Matrix.quadPencilEval sys₂.M sys₂.D sys₂.K s).det :=
      fun h ↦ (isUnit_iff_ne_zero.mp h) (SecondOrderSystem.mem_poleSet_iff.mp (hpole ▸ hs))
    rw [SecondOrderSystem.transferFun_def, SecondOrderSystem.transferFun_def,
      Matrix.nonsing_inv_apply_not_isUnit _ hQ1, Matrix.nonsing_inv_apply_not_isUnit _ hQ2,
      Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_zero, Matrix.zero_mul]
  · have hQ1 := SecondOrderSystem.notMem_poleSet_iff_isUnit.mp hs
    have hQ1det := (Matrix.isUnit_iff_isUnit_det _).mp hQ1
    have hinv : (Matrix.quadPencilEval sys₂.M sys₂.D sys₂.K s)⁻¹ =
        T * (Matrix.quadPencilEval sys₁.M sys₁.D sys₁.K s)⁻¹ * Tinv := by
      refine Matrix.inv_eq_right_inv ?_
      rw [hQ s]
      calc
        T * Matrix.quadPencilEval sys₁.M sys₁.D sys₁.K s * Tinv *
            (T * (Matrix.quadPencilEval sys₁.M sys₁.D sys₁.K s)⁻¹ * Tinv)
            = T * Matrix.quadPencilEval sys₁.M sys₁.D sys₁.K s * (Tinv * T) *
                (Matrix.quadPencilEval sys₁.M sys₁.D sys₁.K s)⁻¹ * Tinv := by
              simp only [Matrix.mul_assoc]
        _ = T * (Matrix.quadPencilEval sys₁.M sys₁.D sys₁.K s *
                (Matrix.quadPencilEval sys₁.M sys₁.D sys₁.K s)⁻¹) * Tinv := by
              rw [hTiT, Matrix.mul_one, Matrix.mul_assoc T]
        _ = 1 := by rw [Matrix.mul_nonsing_inv _ hQ1det, Matrix.mul_one, hTTi]
    rw [SecondOrderSystem.transferFun_def, SecondOrderSystem.transferFun_def, hCp, hCv, hB, hinv]
    have hC : sys₁.Cp * Tinv + s • (sys₁.Cv * Tinv) = (sys₁.Cp + s • sys₁.Cv) * Tinv := by
      rw [Matrix.add_mul, Matrix.smul_mul]
    rw [hC]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Tinv T _, hTiT, Matrix.one_mul,
      ← Matrix.mul_assoc Tinv T sys₁.B, hTiT, Matrix.one_mul]

/-- Coordinate-equivalent complex SISO systems have identical `complexMoment` for all `k` and
`s`. -/
theorem IsCoordinateEquivalent.complexMoment_eq {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂]
    {sys₁ : SecondOrderSystem n₁ (Fin 1) (Fin 1) ℂ}
    {sys₂ : SecondOrderSystem n₂ (Fin 1) (Fin 1) ℂ}
    (heq : IsCoordinateEquivalent sys₁ sys₂) (k : ℕ) (s : ℂ) :
    sys₂.complexMoment k s = sys₁.complexMoment k s := by
  rw [SecondOrderSystem.complexMoment_def, SecondOrderSystem.complexMoment_def,
    show (fun z : ℂ ↦ sys₂.transferFun z 0 0) = fun z : ℂ ↦ sys₁.transferFun z 0 0 from
      funext fun z ↦ congrFun (congrFun (heq.poleSet_and_transferFun_eq.2 z) 0) 0]

end CoordinateEquivalence

section TwoSidedModels

variable {n p q ν 𝕜 : Type*} [Fintype n] [Fintype ν] [DecidableEq ν] [CommRing 𝕜]

/-- **Two-sided reduced-order model `Σ̂_G` (`\eqref{eq:redMats}`)**: using
`Π† = (Υ Π)⁻¹ Υ`, sets `F₂ = Π† M Π`, `F₁ = Π† D Π`, `F₀ = Π† K Π`, `G = Π† B`,
`H₀ = C_p Π`, and `H₁ = C_v Π`. -/
noncomputable def twoSidedReducedG (sys : SecondOrderSystem n p q 𝕜)
    (PiMat : Matrix n ν 𝕜) (UpsMat : Matrix ν n 𝕜) : SecondOrderSystem ν p q 𝕜 :=
  let PiDag := (UpsMat * PiMat)⁻¹ * UpsMat
  { M := PiDag * sys.M * PiMat
    D := PiDag * sys.D * PiMat
    K := PiDag * sys.K * PiMat
    B := PiDag * sys.B
    Cp := sys.Cp * PiMat
    Cv := sys.Cv * PiMat }

theorem twoSidedReducedG_def (sys : SecondOrderSystem n p q 𝕜)
    (PiMat : Matrix n ν 𝕜) (UpsMat : Matrix ν n 𝕜) :
    twoSidedReducedG sys PiMat UpsMat =
      let PiDag := (UpsMat * PiMat)⁻¹ * UpsMat
      { M := PiDag * sys.M * PiMat
        D := PiDag * sys.D * PiMat
        K := PiDag * sys.K * PiMat
        B := PiDag * sys.B
        Cp := sys.Cp * PiMat
        Cv := sys.Cv * PiMat } := by rfl

@[simp, grind =] theorem twoSidedReducedG_M (sys : SecondOrderSystem n p q 𝕜)
    (PiMat : Matrix n ν 𝕜) (UpsMat : Matrix ν n 𝕜) :
    (twoSidedReducedG sys PiMat UpsMat).M = (UpsMat * PiMat)⁻¹ * UpsMat * sys.M * PiMat := by rfl

@[simp, grind =] theorem twoSidedReducedG_D (sys : SecondOrderSystem n p q 𝕜)
    (PiMat : Matrix n ν 𝕜) (UpsMat : Matrix ν n 𝕜) :
    (twoSidedReducedG sys PiMat UpsMat).D = (UpsMat * PiMat)⁻¹ * UpsMat * sys.D * PiMat := by rfl

@[simp, grind =] theorem twoSidedReducedG_K (sys : SecondOrderSystem n p q 𝕜)
    (PiMat : Matrix n ν 𝕜) (UpsMat : Matrix ν n 𝕜) :
    (twoSidedReducedG sys PiMat UpsMat).K = (UpsMat * PiMat)⁻¹ * UpsMat * sys.K * PiMat := by rfl

@[simp, grind =] theorem twoSidedReducedG_B (sys : SecondOrderSystem n p q 𝕜)
    (PiMat : Matrix n ν 𝕜) (UpsMat : Matrix ν n 𝕜) :
    (twoSidedReducedG sys PiMat UpsMat).B = (UpsMat * PiMat)⁻¹ * UpsMat * sys.B := by rfl

@[simp, grind =] theorem twoSidedReducedG_Cp (sys : SecondOrderSystem n p q 𝕜)
    (PiMat : Matrix n ν 𝕜) (UpsMat : Matrix ν n 𝕜) :
    (twoSidedReducedG sys PiMat UpsMat).Cp = sys.Cp * PiMat := by rfl

@[simp, grind =] theorem twoSidedReducedG_Cv (sys : SecondOrderSystem n p q 𝕜)
    (PiMat : Matrix n ν 𝕜) (UpsMat : Matrix ν n 𝕜) :
    (twoSidedReducedG sys PiMat UpsMat).Cv = sys.Cv * PiMat := by rfl

/-- **Two-sided reduced-order model `Σ̂_H` (`\eqref{eq:redMats2}`)**: using
`Υ† = Π (Υ Π)⁻¹`, sets `F₂ = Υ M Υ†`, `F₁ = Υ D Υ†`, `F₀ = Υ K Υ†`, `G = Υ B`,
`H₀ = C_p Υ†`, and `H₁ = C_v Υ†`. -/
noncomputable def twoSidedReducedH (sys : SecondOrderSystem n p q 𝕜)
    (PiMat : Matrix n ν 𝕜) (UpsMat : Matrix ν n 𝕜) : SecondOrderSystem ν p q 𝕜 :=
  let UpsDag := PiMat * (UpsMat * PiMat)⁻¹
  { M := UpsMat * sys.M * UpsDag
    D := UpsMat * sys.D * UpsDag
    K := UpsMat * sys.K * UpsDag
    B := UpsMat * sys.B
    Cp := sys.Cp * UpsDag
    Cv := sys.Cv * UpsDag }

theorem twoSidedReducedH_def (sys : SecondOrderSystem n p q 𝕜)
    (PiMat : Matrix n ν 𝕜) (UpsMat : Matrix ν n 𝕜) :
    twoSidedReducedH sys PiMat UpsMat =
      let UpsDag := PiMat * (UpsMat * PiMat)⁻¹
      { M := UpsMat * sys.M * UpsDag
        D := UpsMat * sys.D * UpsDag
        K := UpsMat * sys.K * UpsDag
        B := UpsMat * sys.B
        Cp := sys.Cp * UpsDag
        Cv := sys.Cv * UpsDag } := by rfl

@[simp, grind =] theorem twoSidedReducedH_M (sys : SecondOrderSystem n p q 𝕜)
    (PiMat : Matrix n ν 𝕜) (UpsMat : Matrix ν n 𝕜) :
    (twoSidedReducedH sys PiMat UpsMat).M = UpsMat * sys.M * (PiMat * (UpsMat * PiMat)⁻¹) := by rfl

@[simp, grind =] theorem twoSidedReducedH_D (sys : SecondOrderSystem n p q 𝕜)
    (PiMat : Matrix n ν 𝕜) (UpsMat : Matrix ν n 𝕜) :
    (twoSidedReducedH sys PiMat UpsMat).D = UpsMat * sys.D * (PiMat * (UpsMat * PiMat)⁻¹) := by rfl

@[simp, grind =] theorem twoSidedReducedH_K (sys : SecondOrderSystem n p q 𝕜)
    (PiMat : Matrix n ν 𝕜) (UpsMat : Matrix ν n 𝕜) :
    (twoSidedReducedH sys PiMat UpsMat).K = UpsMat * sys.K * (PiMat * (UpsMat * PiMat)⁻¹) := by rfl

@[simp, grind =] theorem twoSidedReducedH_B (sys : SecondOrderSystem n p q 𝕜)
    (PiMat : Matrix n ν 𝕜) (UpsMat : Matrix ν n 𝕜) :
    (twoSidedReducedH sys PiMat UpsMat).B = UpsMat * sys.B := by rfl

@[simp, grind =] theorem twoSidedReducedH_Cp (sys : SecondOrderSystem n p q 𝕜)
    (PiMat : Matrix n ν 𝕜) (UpsMat : Matrix ν n 𝕜) :
    (twoSidedReducedH sys PiMat UpsMat).Cp = sys.Cp * (PiMat * (UpsMat * PiMat)⁻¹) := by rfl

@[simp, grind =] theorem twoSidedReducedH_Cv (sys : SecondOrderSystem n p q 𝕜)
    (PiMat : Matrix n ν 𝕜) (UpsMat : Matrix ν n 𝕜) :
    (twoSidedReducedH sys PiMat UpsMat).Cv = sys.Cv * (PiMat * (UpsMat * PiMat)⁻¹) := by rfl

/-- `twoSidedReducedG` belongs to `sys.reducedFamilyG` (`\eqref{sys:2orG}`) when `PiMat` solves
the right second-order Sylvester equation. -/
theorem twoSidedReducedG_eq_reducedFamilyG [Fintype p] {sys : SecondOrderSystem n p q 𝕜}
    {S : Matrix ν ν 𝕜} {L : Matrix p ν 𝕜} {PiMat : Matrix n ν 𝕜} (UpsMat : Matrix ν n 𝕜)
    (hSylvR : sys.IsRightSecondOrderSylvester S L PiMat) :
    twoSidedReducedG sys PiMat UpsMat =
      let PiDag := (UpsMat * PiMat)⁻¹ * UpsMat
      sys.reducedFamilyG S L PiMat (PiDag * sys.M * PiMat) (PiDag * sys.D * PiMat)
        (PiDag * sys.B) (sys.Cv * PiMat) := by
  have hK := SecondOrderSystem.isRightSecondOrderSylvester_iff.mp hSylvR
  ext : 1 <;> simp only [twoSidedReducedG_M, twoSidedReducedG_D, twoSidedReducedG_K,
    twoSidedReducedG_B, twoSidedReducedG_Cp, twoSidedReducedG_Cv,
    SecondOrderSystem.reducedFamilyG_M, SecondOrderSystem.reducedFamilyG_D,
    SecondOrderSystem.reducedFamilyG_K, SecondOrderSystem.reducedFamilyG_B,
    SecondOrderSystem.reducedFamilyG_Cp, SecondOrderSystem.reducedFamilyG_Cv]
  · have hmul := congrArg (((UpsMat * PiMat)⁻¹ * UpsMat) * ·) hK
    simp only [Matrix.mul_add, Matrix.mul_assoc] at hmul ⊢
    rw [← hmul]; abel
  · abel

/-- `twoSidedReducedH` belongs to `sys.reducedFamilyH` (`\eqref{sys:2orH}`) when `UpsMat` solves
the left second-order Sylvester equation. -/
theorem twoSidedReducedH_eq_reducedFamilyH [Fintype q] {sys : SecondOrderSystem n p q 𝕜}
    {Q : Matrix ν ν 𝕜} {R : Matrix ν q 𝕜} (PiMat : Matrix n ν 𝕜) {UpsMat : Matrix ν n 𝕜}
    (hSylvL : sys.IsLeftSecondOrderSylvester Q R UpsMat) :
    twoSidedReducedH sys PiMat UpsMat =
      let UpsDag := PiMat * (UpsMat * PiMat)⁻¹
      sys.reducedFamilyH Q R UpsMat (UpsMat * sys.M * UpsDag) (UpsMat * sys.D * UpsDag)
        (sys.Cp * UpsDag) (sys.Cv * UpsDag) := by
  have hK := SecondOrderSystem.isLeftSecondOrderSylvester_iff.mp hSylvL
  ext : 1 <;> simp only [twoSidedReducedH_M, twoSidedReducedH_D, twoSidedReducedH_K,
    twoSidedReducedH_B, twoSidedReducedH_Cp, twoSidedReducedH_Cv,
    SecondOrderSystem.reducedFamilyH_M, SecondOrderSystem.reducedFamilyH_D,
    SecondOrderSystem.reducedFamilyH_K, SecondOrderSystem.reducedFamilyH_B,
    SecondOrderSystem.reducedFamilyH_Cp, SecondOrderSystem.reducedFamilyH_Cv]
  have hmul := congrArg (· * (PiMat * (UpsMat * PiMat)⁻¹)) hK
  simp only [Matrix.add_mul, Matrix.mul_assoc] at hmul ⊢
  rw [← hmul]; abel

/-- **Theorem 2, Part 3 (`main_V05arXiv_ExtendedVersion.tex:760`, Eqs. (26)–(27))**:
whenever `IsUnit (UpsMat * PiMat)`, `twoSidedReducedG sys PiMat UpsMat` and
`twoSidedReducedH sys PiMat UpsMat` are coordinate-equivalent via `T = UpsMat * PiMat`. -/
theorem twoSidedReducedG_isCoordinateEquivalent_twoSidedReducedH
    (sys : SecondOrderSystem n p q 𝕜) (PiMat : Matrix n ν 𝕜) (UpsMat : Matrix ν n 𝕜)
    (hUP : IsUnit (UpsMat * PiMat)) :
    IsCoordinateEquivalent (twoSidedReducedG sys PiMat UpsMat)
      (twoSidedReducedH sys PiMat UpsMat) := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hUP
  let T := UpsMat * PiMat
  refine ⟨T, T⁻¹, Matrix.mul_nonsing_inv _ hdet, Matrix.nonsing_inv_mul _ hdet, ?_⟩
  simp only [twoSidedReducedH_M, twoSidedReducedH_D, twoSidedReducedH_K, twoSidedReducedH_B,
    twoSidedReducedH_Cp, twoSidedReducedH_Cv, twoSidedReducedG_M, twoSidedReducedG_D,
    twoSidedReducedG_K, twoSidedReducedG_B, twoSidedReducedG_Cp, twoSidedReducedG_Cv]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [T, ← Matrix.mul_assoc (UpsMat * PiMat) (UpsMat * PiMat)⁻¹,
      Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul, Matrix.mul_assoc]
  · simp only [T, ← Matrix.mul_assoc (UpsMat * PiMat) (UpsMat * PiMat)⁻¹,
      Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul, Matrix.mul_assoc]
  · simp only [T, ← Matrix.mul_assoc (UpsMat * PiMat) (UpsMat * PiMat)⁻¹,
      Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul, Matrix.mul_assoc]
  · simp only [T, ← Matrix.mul_assoc (UpsMat * PiMat) (UpsMat * PiMat)⁻¹,
      Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul, Matrix.mul_assoc]
  · simp only [T, Matrix.mul_assoc]
  · simp only [T, Matrix.mul_assoc]

/-- Left Sylvester solution `P_Q = UpsMat * PiMat` for `twoSidedReducedG` (Appendix E,
`main_V05arXiv_ExtendedVersion.tex:2195`), valid whenever `IsUnit (UpsMat * PiMat)`. -/
theorem isLeftSecondOrderSylvester_twoSidedReducedG [Fintype q] {sys : SecondOrderSystem n p q 𝕜}
    {Q : Matrix ν ν 𝕜} {R : Matrix ν q 𝕜} (PiMat : Matrix n ν 𝕜) {UpsMat : Matrix ν n 𝕜}
    (hUP : IsUnit (UpsMat * PiMat)) (hSylvL : sys.IsLeftSecondOrderSylvester Q R UpsMat) :
    (twoSidedReducedG sys PiMat UpsMat).IsLeftSecondOrderSylvester Q R (UpsMat * PiMat) := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hUP
  have hL := congrArg (· * PiMat) (SecondOrderSystem.isLeftSecondOrderSylvester_iff.mp hSylvL)
  rw [SecondOrderSystem.isLeftSecondOrderSylvester_iff, twoSidedReducedG_M, twoSidedReducedG_D,
    twoSidedReducedG_K, twoSidedReducedG_Cp, twoSidedReducedG_Cv]
  have hcancel : ∀ X : Matrix n ν 𝕜,
      (UpsMat * PiMat) * ((UpsMat * PiMat)⁻¹ * UpsMat * X) = UpsMat * X := fun X ↦ by
    rw [← Matrix.mul_assoc (UpsMat * PiMat) ((UpsMat * PiMat)⁻¹ * UpsMat) X,
      ← Matrix.mul_assoc (UpsMat * PiMat) (UpsMat * PiMat)⁻¹ UpsMat,
      Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
  simp only [Matrix.mul_assoc] at hcancel ⊢
  rw [hcancel (sys.M * PiMat), hcancel (sys.D * PiMat), hcancel (sys.K * PiMat)]
  simp only [Matrix.add_mul, Matrix.mul_assoc] at hL; exact hL

/-- Right Sylvester solution `P_S = UpsMat * PiMat` for `twoSidedReducedH`, dual to
`isLeftSecondOrderSylvester_twoSidedReducedG`. -/
theorem isRightSecondOrderSylvester_twoSidedReducedH [Fintype p] {sys : SecondOrderSystem n p q 𝕜}
    {S : Matrix ν ν 𝕜} {L : Matrix p ν 𝕜} {PiMat : Matrix n ν 𝕜} (UpsMat : Matrix ν n 𝕜)
    (hUP : IsUnit (UpsMat * PiMat)) (hSylvR : sys.IsRightSecondOrderSylvester S L PiMat) :
    (twoSidedReducedH sys PiMat UpsMat).IsRightSecondOrderSylvester S L (UpsMat * PiMat) := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hUP
  have hR := congrArg (UpsMat * ·) (SecondOrderSystem.isRightSecondOrderSylvester_iff.mp hSylvR)
  rw [SecondOrderSystem.isRightSecondOrderSylvester_iff, twoSidedReducedH_M, twoSidedReducedH_D,
    twoSidedReducedH_K, twoSidedReducedH_B]
  have hcancel : ∀ X : Matrix ν n 𝕜,
      X * (PiMat * (UpsMat * PiMat)⁻¹) * (UpsMat * PiMat) = X * PiMat := fun X ↦ by
    rw [Matrix.mul_assoc X (PiMat * (UpsMat * PiMat)⁻¹) (UpsMat * PiMat),
      Matrix.mul_assoc PiMat (UpsMat * PiMat)⁻¹ (UpsMat * PiMat),
      Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]
  have hM : (UpsMat * sys.M * (PiMat * (UpsMat * PiMat)⁻¹)) * (UpsMat * PiMat) * S ^ 2 =
      UpsMat * sys.M * PiMat * S ^ 2 := by
    rw [hcancel (UpsMat * sys.M)]
  have hD : (UpsMat * sys.D * (PiMat * (UpsMat * PiMat)⁻¹)) * (UpsMat * PiMat) * S =
      UpsMat * sys.D * PiMat * S := by
    rw [hcancel (UpsMat * sys.D)]
  have hK : (UpsMat * sys.K * (PiMat * (UpsMat * PiMat)⁻¹)) * (UpsMat * PiMat) =
      UpsMat * sys.K * PiMat := hcancel (UpsMat * sys.K)
  rw [hM, hD, hK]; simp only [Matrix.mul_add, Matrix.mul_assoc] at hR ⊢; exact hR

/-- Output relation `H₀ * (Υ Π) + H₁ * (Υ Π) * S = C_p Π + C_v Π S` for `twoSidedReducedH`. -/
theorem twoSidedReducedH_output_eq {sys : SecondOrderSystem n p q 𝕜}
    (PiMat : Matrix n ν 𝕜) (UpsMat : Matrix ν n 𝕜) (S : Matrix ν ν 𝕜)
    (hUP : IsUnit (UpsMat * PiMat)) :
    (twoSidedReducedH sys PiMat UpsMat).Cp * (UpsMat * PiMat) +
        (twoSidedReducedH sys PiMat UpsMat).Cv * (UpsMat * PiMat) * S =
      sys.Cp * PiMat + sys.Cv * PiMat * S := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hUP
  simp only [twoSidedReducedH_Cp, twoSidedReducedH_Cv]
  have hCp : sys.Cp * (PiMat * (UpsMat * PiMat)⁻¹) * (UpsMat * PiMat) = sys.Cp * PiMat := by
    rw [Matrix.mul_assoc sys.Cp, Matrix.mul_assoc PiMat, Matrix.nonsing_inv_mul _ hdet,
      Matrix.mul_one]
  have hCv : sys.Cv * (PiMat * (UpsMat * PiMat)⁻¹) * (UpsMat * PiMat) * S =
      sys.Cv * PiMat * S := by
    rw [Matrix.mul_assoc sys.Cv, Matrix.mul_assoc PiMat, Matrix.nonsing_inv_mul _ hdet,
      Matrix.mul_one]
  rw [hCp, hCv]

end TwoSidedModels

section TwoSidedMatchingSISO

variable {n ν : Type*} [Fintype n] [DecidableEq n] [Fintype ν] [DecidableEq ν]

/-- **Theorem 2, SISO Parts 1–3 (`main_V05arXiv_ExtendedVersion.tex:742–763`, Appendix E)**: under
pairwise disjointness of `matrixSpectrum S` and `matrixSpectrum Q` from both `sys.poleSet` and
`redG.poleSet` (plus observability of `(S, L)`, controllability of `(Q, R)`, and
`IsUnit (UpsMat * PiMat)`), `twoSidedReducedG` and `twoSidedReducedH` are coordinate-equivalent,
belong to `reducedFamilyG` and `reducedFamilyH`, and match all moments of `sys` at both
`matrixSpectrum S` and `matrixSpectrum Q` simultaneously. -/
theorem twoSidedReduced_matches_siso
    {sys : SecondOrderSystem n (Fin 1) (Fin 1) ℂ} {S Q : Matrix ν ν ℂ}
    {L : Matrix (Fin 1) ν ℂ} {R : Matrix ν (Fin 1) ℂ}
    {PiMat : Matrix n ν ℂ} {UpsMat : Matrix ν n ℂ}
    (hobs : Matrix.IsObservable S L) (hctrl : Matrix.IsControllable Q R)
    (hdisjS : Disjoint (matrixSpectrum S) sys.poleSet)
    (hdisjQ : Disjoint (matrixSpectrum Q) sys.poleSet)
    (hSylvR : sys.IsRightSecondOrderSylvester S L PiMat)
    (hSylvL : sys.IsLeftSecondOrderSylvester Q R UpsMat)
    (hUP : IsUnit (UpsMat * PiMat))
    (hdisjS_red : Disjoint (matrixSpectrum S) (twoSidedReducedG sys PiMat UpsMat).poleSet)
    (hdisjQ_red : Disjoint (matrixSpectrum Q) (twoSidedReducedG sys PiMat UpsMat).poleSet) :
    let redG := twoSidedReducedG sys PiMat UpsMat
    let redH := twoSidedReducedH sys PiMat UpsMat
    IsCoordinateEquivalent redG redH ∧
      SecondOrderMomentsEqAtSpectrum redG sys S ∧ SecondOrderMomentsEqAtSpectrum redG sys Q ∧
      SecondOrderMomentsEqAtSpectrum redH sys S ∧ SecondOrderMomentsEqAtSpectrum redH sys Q := by
  intro redG redH
  have heq := twoSidedReducedG_isCoordinateEquivalent_twoSidedReducedH sys PiMat UpsMat hUP
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hUP
  have hG_fam := twoSidedReducedG_eq_reducedFamilyG UpsMat hSylvR
  have hG_S : SecondOrderMomentsEqAtSpectrum redG sys S := by
    rw [show redG = _ from hG_fam]
    exact secondOrderMomentsEqAtSpectrum_reducedFamilyG _ _ _ _ hobs hdisjS
      (by rwa [← hG_fam]) hSylvR
  have hG_Q : SecondOrderMomentsEqAtSpectrum redG sys Q := by
    refine (secondOrderMomentsEqAtSpectrum_reduced_left_iff hctrl hdisjQ hdisjQ_red hSylvL
      (isLeftSecondOrderSylvester_twoSidedReducedG PiMat hUP hSylvL)).mpr ?_
    change UpsMat * sys.B = (UpsMat * PiMat) * ((UpsMat * PiMat)⁻¹ * UpsMat * sys.B)
    rw [← Matrix.mul_assoc (UpsMat * PiMat) ((UpsMat * PiMat)⁻¹ * UpsMat) sys.B,
      ← Matrix.mul_assoc (UpsMat * PiMat) (UpsMat * PiMat)⁻¹ UpsMat,
      Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
  have hH_S : SecondOrderMomentsEqAtSpectrum redH sys S := by
    rw [secondOrderMomentsEqAtSpectrum_iff]
    intro s hs k hk
    rw [heq.complexMoment_eq k s]
    exact secondOrderMomentsEqAtSpectrum_iff.mp hG_S s hs k hk
  have hH_Q : SecondOrderMomentsEqAtSpectrum redH sys Q := by
    rw [secondOrderMomentsEqAtSpectrum_iff]
    intro s hs k hk
    rw [heq.complexMoment_eq k s]
    exact secondOrderMomentsEqAtSpectrum_iff.mp hG_Q s hs k hk
  exact ⟨heq, hG_S, hG_Q, hH_S, hH_Q⟩

end TwoSidedMatchingSISO

section TwoSidedMatchingMIMO

/-- **Two-Sided Theorem, MIMO diagonal tangential interpolation**: when `S = Matrix.diagonal
s_right` and `Q = Matrix.diagonal s_left`, both `twoSidedReducedG` and `twoSidedReducedH` match
the right and left tangential transfer values of `sys` simultaneously. -/
theorem twoSidedReduced_matches_mimo_diagonal {n p q ν : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [Fintype q] [Fintype ν] [DecidableEq ν]
    {sys : SecondOrderSystem n p q ℂ} {s_right s_left : ν → ℂ}
    {L : Matrix p ν ℂ} {R : Matrix ν q ℂ}
    {PiMat : Matrix n ν ℂ} {UpsMat : Matrix ν n ℂ}
    (hSylvR : sys.IsRightSecondOrderSylvester (Matrix.diagonal s_right) L PiMat)
    (hSylvL : sys.IsLeftSecondOrderSylvester (Matrix.diagonal s_left) R UpsMat)
    (hUP : IsUnit (UpsMat * PiMat))
    (hs_right : ∀ i : ν, s_right i ∉ sys.poleSet)
    (hs_left : ∀ i : ν, s_left i ∉ sys.poleSet)
    (hs_right_red : ∀ i : ν, s_right i ∉ (twoSidedReducedG sys PiMat UpsMat).poleSet)
    (hs_left_red : ∀ i : ν, s_left i ∉ (twoSidedReducedG sys PiMat UpsMat).poleSet) :
    let redG := twoSidedReducedG sys PiMat UpsMat
    let redH := twoSidedReducedH sys PiMat UpsMat
    IsCoordinateEquivalent redG redH ∧
      (∀ i : ν, redG.transferFun (s_right i) *ᵥ (fun c : p ↦ L c i) =
          sys.transferFun (s_right i) *ᵥ (fun c : p ↦ L c i)) ∧
      (∀ i : ν, (fun r : q ↦ R i r) ᵥ* redG.transferFun (s_left i) =
          (fun r : q ↦ R i r) ᵥ* sys.transferFun (s_left i)) ∧
      (∀ i : ν, redH.transferFun (s_right i) *ᵥ (fun c : p ↦ L c i) =
          sys.transferFun (s_right i) *ᵥ (fun c : p ↦ L c i)) ∧
      (∀ i : ν, (fun r : q ↦ R i r) ᵥ* redH.transferFun (s_left i) =
          (fun r : q ↦ R i r) ᵥ* sys.transferFun (s_left i)) := by
  intro redG redH
  have heq := twoSidedReducedG_isCoordinateEquivalent_twoSidedReducedH sys PiMat UpsMat hUP
  have hG_fam := twoSidedReducedG_eq_reducedFamilyG UpsMat hSylvR
  have hH_fam := twoSidedReducedH_eq_reducedFamilyH PiMat hSylvL
  have hpole_eq := heq.poleSet_and_transferFun_eq.1
  have htf_eq := heq.poleSet_and_transferFun_eq.2
  have hGR : ∀ i : ν, redG.transferFun (s_right i) *ᵥ (fun c : p ↦ L c i) =
      sys.transferFun (s_right i) *ᵥ (fun c : p ↦ L c i) := fun i ↦ by
    rw [show redG = _ from hG_fam]
    exact transferFun_reducedFamilyG_mulVec_col _ _ _ _ hSylvR (hs_right i)
      (by rw [← hG_fam]; exact hs_right_red i)
  have hHL : ∀ i : ν, (fun r : q ↦ R i r) ᵥ* redH.transferFun (s_left i) =
      (fun r : q ↦ R i r) ᵥ* sys.transferFun (s_left i) := fun i ↦ by
    rw [show redH = _ from hH_fam]
    exact vecMul_transferFun_reducedFamilyH_row _ _ _ _ hSylvL (hs_left i)
      (by rw [← hH_fam, hpole_eq]; exact hs_left_red i)
  have hGL : ∀ i : ν, (fun r : q ↦ R i r) ᵥ* redG.transferFun (s_left i) =
      (fun r : q ↦ R i r) ᵥ* sys.transferFun (s_left i) := fun i ↦ by
    rw [← htf_eq (s_left i)]; exact hHL i
  have hHR : ∀ i : ν, redH.transferFun (s_right i) *ᵥ (fun c : p ↦ L c i) =
      sys.transferFun (s_right i) *ᵥ (fun c : p ↦ L c i) := fun i ↦ by
    rw [htf_eq (s_right i)]; exact hGR i
  exact ⟨heq, hGR, hGL, hHR, hHL⟩

end TwoSidedMatchingMIMO

section TwoSidedErrataCounterexamples

private lemma isObservable_fin1_one (S : Matrix (Fin 1) (Fin 1) ℂ) :
    Matrix.IsObservable S (1 : Matrix (Fin 1) (Fin 1) ℂ) :=
  Matrix.isObservable_iff_pbh.mpr fun _ v hv _ hLv ↦ hv (by simpa using hLv)

private lemma isControllable_fin1_one (Q : Matrix (Fin 1) (Fin 1) ℂ) :
    Matrix.IsControllable Q (1 : Matrix (Fin 1) (Fin 1) ℂ) :=
  Matrix.isControllable_iff_isObservable_transpose_field.mpr <|
    Matrix.isObservable_iff_pbh.mpr fun _ v hv _ hLv ↦ hv (by simpa using hLv)

/-- **Sharpness witness for pairwise pole disjointness in Theorem 2**:
on `Fin 2 → Fin 1`, with `M = I₂`, `D = 0`, `K = diag(1, -1)`, `B = [1, 1]ᵀ`, `C_p = [1, -3/5]`,
`C_v = 0`, `S = [0]`, `L = [1]`, `Q = [2]`, `R = [1]`, both `σ(S) ∩ σ(Q) ∩ Ω = ∅` and
`redG.poleSet ∩ σ(S) ∩ σ(Q) = ∅` hold (in fact `σ(S) ∩ Ω = ∅`, `σ(Q) ∩ Ω = ∅`,
`σ(Q) ∩ redG.poleSet = ∅`), and `UpsMat * PiMat = 2/5` is nonsingular; yet
`0 ∈ σ(S) ∩ redG.poleSet`, so `redG` has a pole at `0` and its transfer value
`0 ≠ 8/5 = sys.transferFun 0 0 0`. -/
theorem erratum_twoSided_threeWayIntersection_counterexample :
    ∃ (sys : SecondOrderSystem (Fin 2) (Fin 1) (Fin 1) ℂ)
      (S Q : Matrix (Fin 1) (Fin 1) ℂ) (L : Matrix (Fin 1) (Fin 1) ℂ) (R : Matrix (Fin 1) (Fin 1) ℂ)
      (PiMat : Matrix (Fin 2) (Fin 1) ℂ) (UpsMat : Matrix (Fin 1) (Fin 2) ℂ),
      let redG := twoSidedReducedG sys PiMat UpsMat
      Matrix.IsObservable S L ∧ Matrix.IsControllable Q R ∧
      (matrixSpectrum S ∩ matrixSpectrum Q ∩ sys.poleSet = ∅) ∧
      (redG.poleSet ∩ matrixSpectrum S ∩ matrixSpectrum Q = ∅) ∧
      Disjoint (matrixSpectrum S) sys.poleSet ∧ Disjoint (matrixSpectrum Q) sys.poleSet ∧
      sys.IsRightSecondOrderSylvester S L PiMat ∧ sys.IsLeftSecondOrderSylvester Q R UpsMat ∧
      IsUnit (UpsMat * PiMat) ∧
      (0 : ℂ) ∈ matrixSpectrum S ∧ (0 : ℂ) ∈ redG.poleSet ∧
      redG.transferFun 0 0 0 ≠ sys.transferFun 0 0 0 := by
  let sys : SecondOrderSystem (Fin 2) (Fin 1) (Fin 1) ℂ :=
    { M := 1, D := 0, K := Matrix.diagonal ![1, -1]
      B := Matrix.of ![![1], ![1]], Cp := Matrix.of ![![1, -3 / 5]], Cv := 0 }
  let S : Matrix (Fin 1) (Fin 1) ℂ := 0
  let Q : Matrix (Fin 1) (Fin 1) ℂ := (2 : ℂ) • 1
  let L : Matrix (Fin 1) (Fin 1) ℂ := 1
  let PiMat : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![1], ![-1]]
  let UpsMat : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of ![![1 / 5, -1 / 5]]
  refine ⟨sys, S, Q, L, L, PiMat, UpsMat, ?_⟩; dsimp only
  have hspecS : matrixSpectrum S = {0} := by ext z; simp [S, mem_matrixSpectrum_iff]
  have hspecQ : matrixSpectrum Q = {2} := by ext z; simp [Q, mem_matrixSpectrum_iff, sub_eq_zero]
  have hinterSQ : matrixSpectrum S ∩ matrixSpectrum Q = ∅ := by
    rw [hspecS, hspecQ]; ext z; simp [eq_comm]
  have h0_sys : (0 : ℂ) ∉ sys.poleSet := by
    rw [SecondOrderSystem.mem_poleSet_iff,
      show Matrix.quadPencilEval sys.M sys.D sys.K 0 = Matrix.diagonal ![1, -1] by
        ext i j; fin_cases i <;> fin_cases j <;> simp [sys],
      Matrix.det_diagonal, Fin.prod_univ_two]; norm_num
  have h2_sys : (2 : ℂ) ∉ sys.poleSet := by
    rw [SecondOrderSystem.mem_poleSet_iff,
      show Matrix.quadPencilEval sys.M sys.D sys.K 2 = Matrix.diagonal ![5, 3] by
        ext i j; fin_cases i <;> fin_cases j <;> simp [sys] <;> norm_num,
      Matrix.det_diagonal, Fin.prod_univ_two]; norm_num
  have hSylvR : sys.IsRightSecondOrderSylvester S L PiMat := by
    rw [SecondOrderSystem.isRightSecondOrderSylvester_iff]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [sys, S, L, PiMat]
  have hSylvL : sys.IsLeftSecondOrderSylvester Q L UpsMat := by
    rw [SecondOrderSystem.isLeftSecondOrderSylvester_iff]; ext i j; fin_cases i; fin_cases j <;>
      · simp only [sys, Q, L, UpsMat, sq, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply,
          Matrix.one_apply, Matrix.diagonal_apply, Matrix.of_apply, Fin.sum_univ_two,
          Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Matrix.cons_val', Matrix.empty_val', smul_eq_mul, ↓reduceIte,
          Fin.zero_eta, Fin.mk_one, Fin.reduceEq, Matrix.zero_apply]
        norm_num
  have hUP_eq : UpsMat * PiMat = Matrix.of ![![2 / 5]] := by
    ext i j; fin_cases i; fin_cases j
    simp only [UpsMat, PiMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; norm_num
  have hUP : IsUnit (UpsMat * PiMat) := by
    rw [Matrix.isUnit_iff_isUnit_det, hUP_eq, Matrix.det_fin_one]; simp
  have hUPinv : (UpsMat * PiMat)⁻¹ = Matrix.of ![![5 / 2]] := by
    refine Matrix.inv_eq_right_inv ?_; rw [hUP_eq]
    ext i j; fin_cases i; fin_cases j; simp
  have hredK : (twoSidedReducedG sys PiMat UpsMat).K = 0 := by
    rw [twoSidedReducedG_K, hUPinv]; ext i j; fin_cases i; fin_cases j
    simp only [sys, PiMat, UpsMat, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply,
      Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, ↓reduceIte, Fin.zero_eta, Fin.reduceEq]
    norm_num
  have h0_red : (0 : ℂ) ∈ (twoSidedReducedG sys PiMat UpsMat).poleSet := by
    rw [SecondOrderSystem.mem_poleSet_iff, Matrix.quadPencilEval_def, hredK,
      zero_pow two_ne_zero, zero_smul, zero_add, zero_smul, zero_add, Matrix.det_zero]
  have hred_val : (twoSidedReducedG sys PiMat UpsMat).transferFun 0 0 0 = 0 := by
    rw [SecondOrderSystem.transferFun_apply, Matrix.quadPencilEval_def, hredK,
      zero_pow two_ne_zero, zero_smul, zero_smul, add_zero, add_zero,
      Matrix.nonsing_inv_apply_not_isUnit _ (by simp), Matrix.mul_zero,
      Matrix.zero_mul, Matrix.zero_apply]
  have hsys_val : sys.transferFun 0 0 0 = 8 / 5 := by
    have hKinv : (Matrix.quadPencilEval sys.M sys.D sys.K 0)⁻¹ = Matrix.diagonal ![1, -1] := by
      refine Matrix.inv_eq_right_inv ?_; ext i j; fin_cases i <;> fin_cases j <;> simp [sys]
    rw [SecondOrderSystem.transferFun_apply, hKinv]
    simp only [sys, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, zero_mul, add_zero,
      Matrix.mul_apply, Matrix.of_apply, Matrix.diagonal_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte,
      Fin.reduceEq, mul_zero, mul_one]
    norm_num
  refine ⟨isObservable_fin1_one S, isControllable_fin1_one Q,
    by rw [hinterSQ, Set.empty_inter], ?_,
    by rw [hspecS]; simpa using h0_sys, by rw [hspecQ]; simpa using h2_sys,
    hSylvR, hSylvL, hUP, by simp [hspecS], h0_red, ?_⟩
  · ext z; constructor
    · rintro ⟨⟨_, hzS⟩, hzQ⟩
      have : z ∈ matrixSpectrum S ∩ matrixSpectrum Q := ⟨hzS, hzQ⟩
      rw [hinterSQ] at this; exact this
    · exact False.elim
  · rw [hred_val, hsys_val]; norm_num

/-- **Counterexample to uniqueness in Theorem 2, Parts 1–2
(`main_V05arXiv_ExtendedVersion.tex:750,755,2199`)**:
for the same `(S = 0, L = 1, Q = 1, R = 1)` two-sided matching problem on a `Fin 2` stable system
(`IsUnit sys.M`, `W(0) = 3`, `W(1) = 1`), `reducedFamilyG` contains two distinct asymptotically
stable models `(F₂=1, F₁=1, G=1, H₁=0)` and `(F₂=1, F₁=3, G=2, H₁=0)` satisfying
`IsUnit (UpsMat * PiMat)` and pairwise disjoint spectra from `σ(S), σ(Q)` that both match all
moments at `σ(S) = {0}` and `σ(Q) = {1}` yet have unequal transfer functions at `s = 2`
(`W₁(2) = 3/7 ≠ 1/2 = W₂(2)`). -/
theorem erratum_twoSided_nonUniqueness_counterexample :
    ∃ (sys : SecondOrderSystem (Fin 2) (Fin 1) (Fin 1) ℂ)
      (S Q : Matrix (Fin 1) (Fin 1) ℂ) (L : Matrix (Fin 1) (Fin 1) ℂ) (R : Matrix (Fin 1) (Fin 1) ℂ)
      (PiMat : Matrix (Fin 2) (Fin 1) ℂ) (UpsMat : Matrix (Fin 1) (Fin 2) ℂ)
      (red₁ red₂ : SecondOrderSystem (Fin 1) (Fin 1) (Fin 1) ℂ),
      red₁ = sys.reducedFamilyG S L PiMat 1 1 1 0 ∧
      red₂ = sys.reducedFamilyG S L PiMat 1 ((3 : ℂ) • 1) ((2 : ℂ) • 1) 0 ∧
      IsUnit sys.M ∧ sys.IsAsymptoticallyStable ∧
      red₁.IsAsymptoticallyStable ∧ red₂.IsAsymptoticallyStable ∧
      Matrix.IsObservable S L ∧ Matrix.IsControllable Q R ∧
      Disjoint (matrixSpectrum S) (matrixSpectrum Q) ∧
      Disjoint (matrixSpectrum S) sys.poleSet ∧ Disjoint (matrixSpectrum Q) sys.poleSet ∧
      Disjoint (matrixSpectrum S) red₁.poleSet ∧ Disjoint (matrixSpectrum Q) red₁.poleSet ∧
      Disjoint (matrixSpectrum S) red₂.poleSet ∧ Disjoint (matrixSpectrum Q) red₂.poleSet ∧
      sys.IsRightSecondOrderSylvester S L PiMat ∧ sys.IsLeftSecondOrderSylvester Q R UpsMat ∧
      IsUnit (UpsMat * PiMat) ∧
      SecondOrderMomentsEqAtSpectrum red₁ sys S ∧ SecondOrderMomentsEqAtSpectrum red₁ sys Q ∧
      SecondOrderMomentsEqAtSpectrum red₂ sys S ∧ SecondOrderMomentsEqAtSpectrum red₂ sys Q ∧
      (2 : ℂ) ∉ red₁.poleSet ∧ (2 : ℂ) ∉ red₂.poleSet ∧
      red₁ ≠ red₂ ∧ red₁.transferFun 2 ≠ red₂.transferFun 2 := by
  let sys : SecondOrderSystem (Fin 2) (Fin 1) (Fin 1) ℂ :=
    { M := 1, D := 1, K := 1, B := Matrix.of ![![1], ![1]], Cp := Matrix.of ![![1, 2]], Cv := 0 }
  let S : Matrix (Fin 1) (Fin 1) ℂ := 0
  let Q : Matrix (Fin 1) (Fin 1) ℂ := 1
  let L : Matrix (Fin 1) (Fin 1) ℂ := 1
  let PiMat : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![1], ![1]]
  let UpsMat : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of ![![1 / 3, 2 / 3]]
  let red₁ := sys.reducedFamilyG S L PiMat 1 1 1 0
  let red₂ := sys.reducedFamilyG S L PiMat 1 ((3 : ℂ) • 1) ((2 : ℂ) • 1) 0
  refine ⟨sys, S, Q, L, L, PiMat, UpsMat, red₁, red₂, rfl, rfl, ?_⟩
  have hobs := isObservable_fin1_one S
  have hctrl := isControllable_fin1_one Q
  have hspecS : matrixSpectrum S = {0} := by ext z; simp [S, mem_matrixSpectrum_iff]
  have hspecQ : matrixSpectrum Q = {1} := by ext z; simp [Q, mem_matrixSpectrum_iff, sub_eq_zero]
  have hdisjSQ : Disjoint (matrixSpectrum S) (matrixSpectrum Q) := by rw [hspecS, hspecQ]; simp
  have hquad_neg : ∀ (b c : ℝ), 0 < b → 0 < c → ∀ s : ℂ,
      s ^ 2 + (b : ℂ) * s + (c : ℂ) = 0 → s.re < 0 := fun b c hb hc s hs ↦ by
    have him : (2 * s.re + b) * s.im = 0 := by
      have h := congrArg Complex.im hs
      simp only [Complex.add_im, Complex.mul_im, sq, Complex.ofReal_re, Complex.ofReal_im,
        Complex.zero_im] at h
      linarith
    rcases mul_eq_zero.mp him with hlin | him0
    · linarith
    · have hre : s.re ^ 2 + b * s.re + c = 0 := by
        have h := congrArg Complex.re hs
        simp only [Complex.add_re, Complex.mul_re, sq, him0, mul_zero, sub_zero, Complex.ofReal_re,
          Complex.ofReal_im, Complex.zero_re] at h
        linear_combination h
      nlinarith [sq_nonneg s.re]
  have hstab_sys : sys.IsAsymptoticallyStable := by
    rw [SecondOrderSystem.isAsymptoticallyStable_iff]; intro s hs
    rw [SecondOrderSystem.mem_poleSet_iff] at hs
    have hq : Matrix.quadPencilEval sys.M sys.D sys.K s =
        (s ^ 2 + s + 1) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [sys, Matrix.quadPencilEval_apply]
    rw [hq, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin,
      pow_eq_zero_iff two_ne_zero] at hs
    exact hquad_neg 1 1 zero_lt_one zero_lt_one s (by simpa using hs)
  have h0_sys : (0 : ℂ) ∉ sys.poleSet := by
    rw [SecondOrderSystem.mem_poleSet_iff,
      show Matrix.quadPencilEval sys.M sys.D sys.K 0 = 1 by
        ext i j; fin_cases i <;> fin_cases j <;> simp [sys],
      Matrix.det_one]
    exact one_ne_zero
  have h1_sys : (1 : ℂ) ∉ sys.poleSet := by
    rw [SecondOrderSystem.mem_poleSet_iff,
      show Matrix.quadPencilEval sys.M sys.D sys.K 1 = (3 : ℂ) • 1 by
        ext i j; fin_cases i <;> fin_cases j <;> simp [sys] <;> norm_num,
      Matrix.det_smul, Matrix.det_one]; norm_num
  have hSylvR : sys.IsRightSecondOrderSylvester S L PiMat := by
    rw [SecondOrderSystem.isRightSecondOrderSylvester_iff]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [sys, S, L, PiMat]
  have hSylvL : sys.IsLeftSecondOrderSylvester Q L UpsMat := by
    rw [SecondOrderSystem.isLeftSecondOrderSylvester_iff]; ext i j; fin_cases i; fin_cases j <;>
      · simp only [sys, Q, L, UpsMat, sq, Matrix.add_apply, Matrix.one_mul, Matrix.mul_one,
          Matrix.zero_apply, Matrix.of_apply, Matrix.cons_val_fin_one]
        norm_num
  have hUP : IsUnit (UpsMat * PiMat) := by
    have heq : UpsMat * PiMat = 1 := by
      ext i j; fin_cases i; fin_cases j
      simp only [UpsMat, PiMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply,
        ↓reduceIte]
      norm_num
    rw [heq]; exact isUnit_one
  have hdisjS : Disjoint (matrixSpectrum S) sys.poleSet := by rw [hspecS]; simpa using h0_sys
  have hdisjQ : Disjoint (matrixSpectrum Q) sys.poleSet := by rw [hspecQ]; simpa using h1_sys
  have hCp_pi : sys.Cp * PiMat = Matrix.of ![![3]] := by
    ext i j; fin_cases i; fin_cases j
    simp [sys, PiMat, Matrix.mul_apply]; norm_num
  have hpole₁ : ∀ z : ℂ, z ∈ red₁.poleSet ↔ z ^ 2 + z + 1 = 0 := fun z ↦ by
    rw [SecondOrderSystem.mem_poleSet_iff, Matrix.det_fin_one]
    simp [red₁, S, L, Matrix.quadPencilEval_apply]
  have hpole₂ : ∀ z : ℂ, z ∈ red₂.poleSet ↔ z ^ 2 + 3 * z + 2 = 0 := fun z ↦ by
    rw [SecondOrderSystem.mem_poleSet_iff, Matrix.det_fin_one]
    have hq : Matrix.quadPencilEval red₂.M red₂.D red₂.K z 0 0 = z ^ 2 + 3 * z + 2 := by
      simp only [red₂, SecondOrderSystem.reducedFamilyG_M, SecondOrderSystem.reducedFamilyG_D,
        SecondOrderSystem.reducedFamilyG_K, Matrix.quadPencilEval_apply, S, L,
        zero_pow two_ne_zero, Matrix.one_apply, ↓reduceIte, Matrix.smul_apply, smul_eq_mul,
        mul_one, Matrix.mul_zero, sub_zero]
      ring
    rw [hq]
  have hstab₁ : red₁.IsAsymptoticallyStable := by
    rw [SecondOrderSystem.isAsymptoticallyStable_iff]; intro s hs
    exact hquad_neg 1 1 zero_lt_one zero_lt_one s (by simpa using (hpole₁ s).mp hs)
  have hstab₂ : red₂.IsAsymptoticallyStable := by
    rw [SecondOrderSystem.isAsymptoticallyStable_iff]; intro s hs
    exact hquad_neg 3 2 (by norm_num) (by norm_num) s
      (by simpa [show ((3 : ℝ) : ℂ) = 3 by norm_num] using (hpole₂ s).mp hs)
  have hdisjS₁ : Disjoint (matrixSpectrum S) red₁.poleSet := by
    rw [hspecS, Set.disjoint_singleton_left, hpole₁]; norm_num
  have hdisjQ₁ : Disjoint (matrixSpectrum Q) red₁.poleSet := by
    rw [hspecQ, Set.disjoint_singleton_left, hpole₁]; norm_num
  have hdisjS₂ : Disjoint (matrixSpectrum S) red₂.poleSet := by
    rw [hspecS, Set.disjoint_singleton_left, hpole₂]; norm_num
  have hdisjQ₂ : Disjoint (matrixSpectrum Q) red₂.poleSet := by
    rw [hspecQ, Set.disjoint_singleton_left, hpole₂]; norm_num
  have h2_red₁ : (2 : ℂ) ∉ red₁.poleSet := by rw [hpole₁]; norm_num
  have h2_red₂ : (2 : ℂ) ∉ red₂.poleSet := by rw [hpole₂]; norm_num
  have hM₁_S := secondOrderMomentsEqAtSpectrum_reducedFamilyG (sys := sys) (S := S) (L := L)
    (PiMat := PiMat) 1 1 1 0 hobs hdisjS hdisjS₁ hSylvR
  have hM₂_S := secondOrderMomentsEqAtSpectrum_reducedFamilyG (sys := sys) (S := S) (L := L)
    (PiMat := PiMat) 1 ((3 : ℂ) • 1) ((2 : ℂ) • 1) 0 hobs hdisjS hdisjS₂ hSylvR
  have hSylv_red₁_Q : red₁.IsLeftSecondOrderSylvester Q L (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    rw [SecondOrderSystem.isLeftSecondOrderSylvester_iff]; ext i j; fin_cases i; fin_cases j
    simp only [red₁, SecondOrderSystem.reducedFamilyG_M, SecondOrderSystem.reducedFamilyG_D,
      SecondOrderSystem.reducedFamilyG_K, SecondOrderSystem.reducedFamilyG_Cp,
      SecondOrderSystem.reducedFamilyG_Cv, S, Q, L, hCp_pi, sq, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_zero, add_zero, sub_zero, Matrix.add_apply, Matrix.of_apply,
      Matrix.cons_val_fin_one]
    norm_num
  have hSylv_red₂_Q :
      red₂.IsLeftSecondOrderSylvester Q L ((1 / 2 : ℂ) • 1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    rw [SecondOrderSystem.isLeftSecondOrderSylvester_iff]; ext i j; fin_cases i; fin_cases j
    simp only [red₂, SecondOrderSystem.reducedFamilyG_M, SecondOrderSystem.reducedFamilyG_D,
      SecondOrderSystem.reducedFamilyG_K, SecondOrderSystem.reducedFamilyG_Cp,
      SecondOrderSystem.reducedFamilyG_Cv, S, Q, L, hCp_pi, sq, Matrix.one_mul,
      Matrix.mul_zero, add_zero, sub_zero, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      ↓reduceIte, smul_eq_mul, mul_one, Matrix.of_apply, Matrix.cons_val_fin_one]
    norm_num
  have hM₁_Q := (secondOrderMomentsEqAtSpectrum_reduced_left_iff hctrl hdisjQ hdisjQ₁ hSylvL
      hSylv_red₁_Q).mpr (by ext i j; fin_cases i; fin_cases j; simp [sys, UpsMat, red₁]; norm_num)
  have hM₂_Q := (secondOrderMomentsEqAtSpectrum_reduced_left_iff hctrl hdisjQ hdisjQ₂ hSylvL
      hSylv_red₂_Q).mpr (by
      ext i j; fin_cases i; fin_cases j
      simp [sys, UpsMat, red₂, Matrix.mul_apply]; norm_num)
  have hne : red₁ ≠ red₂ := fun h ↦ by
    have hD := congrFun (congrFun (congrArg SecondOrderSystem.D h) 0) 0
    simp [red₁, red₂] at hD
  have htf_ne : red₁.transferFun 2 ≠ red₂.transferFun 2 := by
    have h1 : red₁.transferFun 2 0 0 = 3 / 7 := by
      have hQ1 : Matrix.quadPencilEval red₁.M red₁.D red₁.K 2 = (7 : ℂ) • 1 := by
        ext i j; fin_cases i; fin_cases j
        simp [red₁, Matrix.quadPencilEval_apply, S, L]; norm_num
      have hQ1inv : (Matrix.quadPencilEval red₁.M red₁.D red₁.K 2)⁻¹ = (1 / 7 : ℂ) • 1 := by
        refine Matrix.inv_eq_right_inv ?_; rw [hQ1, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, smul_smul]; norm_num
      rw [SecondOrderSystem.transferFun_apply, hQ1inv]
      simp [red₁, hCp_pi, S]; norm_num
    have h2 : red₂.transferFun 2 0 0 = 1 / 2 := by
      have hQ2 : Matrix.quadPencilEval red₂.M red₂.D red₂.K 2 = (12 : ℂ) • 1 := by
        ext i j; fin_cases i; fin_cases j
        simp [red₂, Matrix.quadPencilEval_apply, S, L]; norm_num
      have hQ2inv : (Matrix.quadPencilEval red₂.M red₂.D red₂.K 2)⁻¹ = (1 / 12 : ℂ) • 1 := by
        refine Matrix.inv_eq_right_inv ?_; rw [hQ2, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, smul_smul]; norm_num
      rw [SecondOrderSystem.transferFun_apply, hQ2inv]
      simp [red₂, hCp_pi, S]; norm_num
    intro h; have h0 := congrFun (congrFun h 0) 0; rw [h1, h2] at h0; norm_num at h0
  exact ⟨isUnit_one, hstab_sys, hstab₁, hstab₂, hobs, hctrl, hdisjSQ, hdisjS, hdisjQ,
    hdisjS₁, hdisjQ₁, hdisjS₂, hdisjQ₂, hSylvR, hSylvL, hUP, hM₁_S, hM₁_Q, hM₂_S, hM₂_Q,
    h2_red₁, h2_red₂, hne, htf_ne⟩

end TwoSidedErrataCounterexamples

/-! ### 3. Moment Matching with Pole Placement (Theorem 3, lines 787–798, Appendix F) -/

section PolePlacement

/-- **Algebraic pole-placement polynomial identity (`\eqref{eq:poleprove_rho}`)**:
given `PiMat` solving `sys.IsRightSecondOrderSylvester S L PiMat`, `UpsP` solving
`sys.IsLeftSecondOrderSylvester Qp Rp UpsP` with auxiliary annihilating outputs `Cp0 * PiMat = 0`
and `Cp1 * PiMat = 0`, and the linear constraints `\eqref{eq:constraints}`, the projected reduced
pencil satisfies
`(UpsP * PiMat) * Q_red(lam) = (lam • 1 - Qp) * ((lam • 1 + Qp) * UpsP * M * PiMat +
  UpsP * D * PiMat)`. -/
theorem polePlacement_pencil_factorization {n p q ν κ 𝕜 : Type*} [Fintype n] [Fintype p]
    [Fintype q] [Fintype ν] [Fintype κ] [DecidableEq ν] [DecidableEq κ] [CommRing 𝕜]
    {sys : SecondOrderSystem n p q 𝕜} {S : Matrix ν ν 𝕜} {L : Matrix p ν 𝕜} {PiMat : Matrix n ν 𝕜}
    {Qp : Matrix κ κ 𝕜} {Rp : Matrix κ q 𝕜} {UpsP : Matrix κ n 𝕜}
    {F₂ F₁ : Matrix ν ν 𝕜} {G : Matrix ν p 𝕜} {H₁ : Matrix q ν 𝕜}
    (Cp0 Cp1 : Matrix q n 𝕜)
    (hSylvR : sys.IsRightSecondOrderSylvester S L PiMat)
    (hSylvQp : Qp ^ 2 * UpsP * sys.M + Qp * UpsP * sys.D + UpsP * sys.K =
      Rp * Cp0 + Qp * Rp * Cp1)
    (hCp0 : Cp0 * PiMat = 0) (hCp1 : Cp1 * PiMat = 0)
    (hF₂ : UpsP * PiMat * F₂ = UpsP * sys.M * PiMat)
    (hF₁ : UpsP * PiMat * F₁ = UpsP * sys.D * PiMat)
    (hG : UpsP * PiMat * G = UpsP * sys.B) (lam : 𝕜) :
    let red := sys.reducedFamilyG S L PiMat F₂ F₁ G H₁
    (UpsP * PiMat) * Matrix.quadPencilEval red.M red.D red.K lam =
      (lam • (1 : Matrix κ κ 𝕜) - Qp) *
        ((lam • (1 : Matrix κ κ 𝕜) + Qp) * (UpsP * sys.M * PiMat) + UpsP * sys.D * PiMat) := by
  have h1 := congrArg (UpsP * ·) (SecondOrderSystem.isRightSecondOrderSylvester_iff.mp hSylvR)
  have h2 := congrArg (· * PiMat) hSylvQp
  rw [Matrix.add_mul, Matrix.add_mul, Matrix.add_mul, Matrix.mul_assoc Rp Cp0 PiMat, hCp0,
    Matrix.mul_zero, zero_add,
    show Qp * Rp * Cp1 * PiMat = Qp * Rp * (Cp1 * PiMat) by simp only [Matrix.mul_assoc],
    hCp1, Matrix.mul_zero] at h2
  have hUKP : UpsP * sys.K * PiMat =
      -(Qp ^ 2 * UpsP * sys.M * PiMat) - Qp * UpsP * sys.D * PiMat := by
    calc UpsP * sys.K * PiMat
        = UpsP * sys.K * PiMat -
            (Qp ^ 2 * UpsP * sys.M * PiMat + Qp * UpsP * sys.D * PiMat +
              UpsP * sys.K * PiMat) := by
          simp only [Matrix.mul_assoc] at h2 ⊢; rw [h2, sub_zero]
      _ = -(Qp ^ 2 * UpsP * sys.M * PiMat) - Qp * UpsP * sys.D * PiMat := by abel
  have hUBL : UpsP * sys.B * L - UpsP * sys.M * PiMat * S ^ 2 - UpsP * sys.D * PiMat * S =
      UpsP * sys.K * PiMat := by
    simp only [Matrix.mul_add, Matrix.mul_assoc] at h1 ⊢; rw [← h1]; abel
  dsimp only
  rw [Matrix.quadPencilEval_def, SecondOrderSystem.reducedFamilyG_M,
    SecondOrderSystem.reducedFamilyG_D, SecondOrderSystem.reducedFamilyG_K]
  have hLHS : UpsP * PiMat * (lam ^ 2 • F₂ + lam • F₁ + (G * L - F₂ * S ^ 2 - F₁ * S)) =
      lam ^ 2 • (UpsP * sys.M * PiMat) + lam • (UpsP * sys.D * PiMat) +
        (UpsP * sys.B * L - UpsP * sys.M * PiMat * S ^ 2 - UpsP * sys.D * PiMat * S) := by
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul]
    rw [← Matrix.mul_assoc (UpsP * PiMat) G L, hG,
      ← Matrix.mul_assoc (UpsP * PiMat) F₂ (S ^ 2), hF₂,
      ← Matrix.mul_assoc (UpsP * PiMat) F₁ S, hF₁]
  rw [hLHS, hUBL, hUKP]
  simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.one_mul, sq]
  simp only [Matrix.mul_assoc, Matrix.mul_smul, smul_smul]
  abel

/-- **Theorem 3 (Pole Placement, `main_V05arXiv_ExtendedVersion.tex:787–798`, Appendix F)**:
under (13), (28) with `C_p0 Π = 0`, `C_p1 Π = 0`, full row rank of `UpsP * PiMat`
(`(UpsP * PiMat).rank = Fintype.card κ`, equivalently `(UpsP * PiMat)ᵀ.mulVec` injective), and
the linear constraints (29a)–(29c), every eigenvalue of `Qp` is a pole of
`sys.reducedFamilyG S L PiMat F₂ F₁ G H₁`. -/
theorem matrixSpectrum_subset_poleSet_reducedFamilyG {n p q ν κ : Type*} [Fintype n] [Fintype p]
    [Fintype q] [Fintype ν] [Fintype κ] [DecidableEq ν] [DecidableEq κ]
    {sys : SecondOrderSystem n p q ℂ} {S : Matrix ν ν ℂ} {L : Matrix p ν ℂ} {PiMat : Matrix n ν ℂ}
    {Qp : Matrix κ κ ℂ} {Rp : Matrix κ q ℂ} {UpsP : Matrix κ n ℂ}
    {F₂ F₁ : Matrix ν ν ℂ} {G : Matrix ν p ℂ} {H₁ : Matrix q ν ℂ}
    (Cp0 Cp1 : Matrix q n ℂ)
    (hSylvR : sys.IsRightSecondOrderSylvester S L PiMat)
    (hSylvQp : Qp ^ 2 * UpsP * sys.M + Qp * UpsP * sys.D + UpsP * sys.K =
      Rp * Cp0 + Qp * Rp * Cp1)
    (hCp0 : Cp0 * PiMat = 0) (hCp1 : Cp1 * PiMat = 0)
    (hrank : (UpsP * PiMat).rank = Fintype.card κ)
    (hF₂ : UpsP * PiMat * F₂ = UpsP * sys.M * PiMat)
    (hF₁ : UpsP * PiMat * F₁ = UpsP * sys.D * PiMat)
    (hG : UpsP * PiMat * G = UpsP * sys.B) :
    matrixSpectrum Qp ⊆ (sys.reducedFamilyG S L PiMat F₂ F₁ G H₁).poleSet := by
  intro lam hlam
  rw [mem_matrixSpectrum_iff, ← Matrix.det_transpose, Matrix.transpose_sub, Matrix.transpose_smul,
    Matrix.transpose_one, ← Matrix.exists_mulVec_eq_zero_iff] at hlam
  obtain ⟨v, hv_ne, hv_eig⟩ := hlam
  have hinjT : Function.Injective (UpsP * PiMat)ᵀ.mulVec :=
    (Matrix.rank_eq_card_iff_mulVec_injective (UpsP * PiMat)ᵀ).mp (by
      rw [Matrix.rank_transpose]; exact hrank)
  have hw_ne : (UpsP * PiMat)ᵀ *ᵥ v ≠ 0 := fun h0 ↦
    hv_ne (hinjT (h0.trans (Matrix.mulVec_zero _).symm))
  have hfac := congrArg Matrix.transpose
    (polePlacement_pencil_factorization Cp0 Cp1 hSylvR hSylvQp hCp0 hCp1 hF₂ hF₁ hG lam
      (H₁ := H₁))
  rw [Matrix.transpose_mul, Matrix.transpose_mul] at hfac
  have hfac' : (Matrix.quadPencilEval (sys.reducedFamilyG S L PiMat F₂ F₁ G H₁).M
      (sys.reducedFamilyG S L PiMat F₂ F₁ G H₁).D
      (sys.reducedFamilyG S L PiMat F₂ F₁ G H₁).K lam)ᵀ * (UpsP * PiMat)ᵀ =
      ((lam • (1 : Matrix κ κ ℂ) + Qp) * (UpsP * sys.M * PiMat) + UpsP * sys.D * PiMat)ᵀ *
        (lam • (1 : Matrix κ κ ℂ) - Qpᵀ) := by
    simpa [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one] using hfac
  have hmul := congrArg (· *ᵥ v) hfac'
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hv_eig, Matrix.mulVec_zero] at hmul
  rw [SecondOrderSystem.mem_poleSet_iff, ← Matrix.det_transpose,
    ← Matrix.exists_mulVec_eq_zero_iff]
  exact ⟨(UpsP * PiMat)ᵀ *ᵥ v, hw_ne, hmul⟩

/-- Full-rank condition `(UpsP * PiMat).rank = Fintype.card κ` phrased directly via left
multiplication (`v ᵥ* (UpsP * PiMat) = 0 → v = 0`). -/
theorem matrixSpectrum_subset_poleSet_reducedFamilyG_of_vecMul_inj {n p q ν κ : Type*}
    [Fintype n] [Fintype p] [Fintype q] [Fintype ν] [Fintype κ] [DecidableEq ν] [DecidableEq κ]
    {sys : SecondOrderSystem n p q ℂ} {S : Matrix ν ν ℂ} {L : Matrix p ν ℂ} {PiMat : Matrix n ν ℂ}
    {Qp : Matrix κ κ ℂ} {Rp : Matrix κ q ℂ} {UpsP : Matrix κ n ℂ}
    {F₂ F₁ : Matrix ν ν ℂ} {G : Matrix ν p ℂ} {H₁ : Matrix q ν ℂ}
    (Cp0 Cp1 : Matrix q n ℂ)
    (hSylvR : sys.IsRightSecondOrderSylvester S L PiMat)
    (hSylvQp : Qp ^ 2 * UpsP * sys.M + Qp * UpsP * sys.D + UpsP * sys.K =
      Rp * Cp0 + Qp * Rp * Cp1)
    (hCp0 : Cp0 * PiMat = 0) (hCp1 : Cp1 * PiMat = 0)
    (hinj : Function.Injective (UpsP * PiMat).vecMul)
    (hF₂ : UpsP * PiMat * F₂ = UpsP * sys.M * PiMat)
    (hF₁ : UpsP * PiMat * F₁ = UpsP * sys.D * PiMat)
    (hG : UpsP * PiMat * G = UpsP * sys.B) :
    matrixSpectrum Qp ⊆ (sys.reducedFamilyG S L PiMat F₂ F₁ G H₁).poleSet := by
  have hrank : (UpsP * PiMat).rank = Fintype.card κ := by
    rw [← Matrix.rank_transpose]
    exact (Matrix.rank_eq_card_iff_mulVec_injective (UpsP * PiMat)ᵀ).mpr fun a b hab ↦
      hinj (by change a ᵥ* (UpsP * PiMat) = b ᵥ* (UpsP * PiMat)
               rwa [← Matrix.mulVec_transpose, ← Matrix.mulVec_transpose])
  exact matrixSpectrum_subset_poleSet_reducedFamilyG Cp0 Cp1 hSylvR hSylvQp hCp0 hCp1 hrank hF₂ hF₁
    hG

end PolePlacement

/-! ### 4. Joint `Fin 2` → `Fin 1` Non-Vacuity Witnesses -/

section NonVacuity

/-- Non-vacuity witness for the Two-Sided Theorem (`twoSidedReduced_matches_siso`) on a concrete
asymptotically stable `Fin 2` → `Fin 1` system with `S = [1]`, `Q = [2]`. -/
theorem exists_twoSided_fin2_to_fin1_witness :
    ∃ (sys : SecondOrderSystem (Fin 2) (Fin 1) (Fin 1) ℂ)
      (S Q : Matrix (Fin 1) (Fin 1) ℂ) (L R : Matrix (Fin 1) (Fin 1) ℂ)
      (PiMat : Matrix (Fin 2) (Fin 1) ℂ) (UpsMat : Matrix (Fin 1) (Fin 2) ℂ),
      Matrix.IsObservable S L ∧ Matrix.IsControllable Q R ∧
      Disjoint (matrixSpectrum S) sys.poleSet ∧ Disjoint (matrixSpectrum Q) sys.poleSet ∧
      sys.IsRightSecondOrderSylvester S L PiMat ∧ sys.IsLeftSecondOrderSylvester Q R UpsMat ∧
      IsUnit (UpsMat * PiMat) ∧
      SecondOrderMomentsEqAtSpectrum (twoSidedReducedG sys PiMat UpsMat) sys S ∧
      SecondOrderMomentsEqAtSpectrum (twoSidedReducedG sys PiMat UpsMat) sys Q ∧
      SecondOrderMomentsEqAtSpectrum (twoSidedReducedH sys PiMat UpsMat) sys S ∧
      SecondOrderMomentsEqAtSpectrum (twoSidedReducedH sys PiMat UpsMat) sys Q := by
  let sys : SecondOrderSystem (Fin 2) (Fin 1) (Fin 1) ℂ :=
    { M := 1, D := Matrix.diagonal ![2, 4], K := Matrix.diagonal ![1, 3]
      B := Matrix.of ![![1], ![1]], Cp := Matrix.of ![![1, 0]], Cv := Matrix.of ![![0, 1]] }
  let S : Matrix (Fin 1) (Fin 1) ℂ := 1
  let Q : Matrix (Fin 1) (Fin 1) ℂ := (2 : ℂ) • 1
  let L : Matrix (Fin 1) (Fin 1) ℂ := 1
  let PiMat : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![1 / 4], ![1 / 8]]
  let UpsMat : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of ![![1 / 9, 2 / 15]]
  have hobs := isObservable_fin1_one S
  have hctrl := isControllable_fin1_one Q
  have hspecS : matrixSpectrum S = {1} := by ext s; simp [S, mem_matrixSpectrum_iff, sub_eq_zero]
  have hspecQ : matrixSpectrum Q = {2} := by ext s; simp [Q, mem_matrixSpectrum_iff, sub_eq_zero]
  have h1_sys : (1 : ℂ) ∉ sys.poleSet := by
    rw [SecondOrderSystem.mem_poleSet_iff,
      show Matrix.quadPencilEval sys.M sys.D sys.K 1 = Matrix.diagonal ![4, 8] by
        ext i j; fin_cases i <;> fin_cases j <;> simp [sys] <;> norm_num,
      Matrix.det_diagonal, Fin.prod_univ_two]; norm_num
  have h2_sys : (2 : ℂ) ∉ sys.poleSet := by
    rw [SecondOrderSystem.mem_poleSet_iff,
      show Matrix.quadPencilEval sys.M sys.D sys.K 2 = Matrix.diagonal ![9, 15] by
        ext i j; fin_cases i <;> fin_cases j <;> simp [sys] <;> norm_num,
      Matrix.det_diagonal, Fin.prod_univ_two]; norm_num
  have hdisjS : Disjoint (matrixSpectrum S) sys.poleSet := by rw [hspecS]; simpa using h1_sys
  have hdisjQ : Disjoint (matrixSpectrum Q) sys.poleSet := by rw [hspecQ]; simpa using h2_sys
  have hSylvR : sys.IsRightSecondOrderSylvester S L PiMat := by
    rw [SecondOrderSystem.isRightSecondOrderSylvester_iff]; ext i j; fin_cases i <;> fin_cases j <;>
      (simp [sys, S, L, PiMat]; norm_num)
  have hSylvL : sys.IsLeftSecondOrderSylvester Q L UpsMat := by
    rw [SecondOrderSystem.isLeftSecondOrderSylvester_iff]; ext i j; fin_cases i; fin_cases j <;>
      · simp only [sys, Q, L, UpsMat, sq, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply,
          Matrix.one_apply, Matrix.diagonal_apply, Matrix.of_apply, Fin.sum_univ_two,
          Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Matrix.cons_val', Matrix.empty_val', smul_eq_mul, ↓reduceIte,
          Fin.zero_eta, Fin.mk_one, Fin.reduceEq]
        norm_num
  have hUP_eq : UpsMat * PiMat = Matrix.of ![![2 / 45]] := by
    ext i j; fin_cases i; fin_cases j
    simp only [UpsMat, PiMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; norm_num
  have hUP : IsUnit (UpsMat * PiMat) := by
    rw [Matrix.isUnit_iff_isUnit_det, hUP_eq, Matrix.det_fin_one]; simp
  have hUPinv : (UpsMat * PiMat)⁻¹ = Matrix.of ![![45 / 2]] := by
    refine Matrix.inv_eq_right_inv ?_; rw [hUP_eq]
    ext i j; fin_cases i; fin_cases j; simp
  have hred_entry : ∀ s : ℂ, (Matrix.quadPencilEval (twoSidedReducedG sys PiMat UpsMat).M
      (twoSidedReducedG sys PiMat UpsMat).D (twoSidedReducedG sys PiMat UpsMat).K s) 0 0 =
      (s ^ 2 + (11 / 4 : ℂ) * s + (7 / 4 : ℂ)) := fun s ↦ by
    rw [Matrix.quadPencilEval_apply, twoSidedReducedG_M, twoSidedReducedG_D,
      twoSidedReducedG_K, hUPinv]
    simp only [sys, PiMat, UpsMat, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply,
      Matrix.one_apply, Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, ↓reduceIte, Fin.reduceEq]
    ring_nf
  have hdisjS_red : Disjoint (matrixSpectrum S) (twoSidedReducedG sys PiMat UpsMat).poleSet := by
    rw [hspecS, Set.disjoint_singleton_left, SecondOrderSystem.mem_poleSet_iff, Matrix.det_fin_one,
      hred_entry]; norm_num
  have hdisjQ_red : Disjoint (matrixSpectrum Q) (twoSidedReducedG sys PiMat UpsMat).poleSet := by
    rw [hspecQ, Set.disjoint_singleton_left, SecondOrderSystem.mem_poleSet_iff, Matrix.det_fin_one,
      hred_entry]; norm_num
  obtain ⟨_, hGS, hGQ, hHS, hHQ⟩ := twoSidedReduced_matches_siso hobs hctrl hdisjS hdisjQ
    hSylvR hSylvL hUP hdisjS_red hdisjQ_red
  exact ⟨sys, S, Q, L, L, PiMat, UpsMat, hobs, hctrl, hdisjS, hdisjQ, hSylvR, hSylvL, hUP,
    hGS, hGQ, hHS, hHQ⟩

/-- Non-vacuity witness for the Pole Placement Theorem
(`matrixSpectrum_subset_poleSet_reducedFamilyG`) on a concrete `Fin 2` → `Fin 1` reduction placing
a prescribed pole at `Qp = [-3]`. -/
theorem exists_polePlacement_fin2_to_fin1_witness :
    ∃ (sys : SecondOrderSystem (Fin 2) (Fin 1) (Fin 1) ℂ)
      (S : Matrix (Fin 1) (Fin 1) ℂ) (L : Matrix (Fin 1) (Fin 1) ℂ)
      (PiMat : Matrix (Fin 2) (Fin 1) ℂ)
      (Qp : Matrix (Fin 1) (Fin 1) ℂ) (Rp : Matrix (Fin 1) (Fin 1) ℂ)
      (UpsP : Matrix (Fin 1) (Fin 2) ℂ) (Cp0 Cp1 : Matrix (Fin 1) (Fin 2) ℂ)
      (F₂ F₁ : Matrix (Fin 1) (Fin 1) ℂ) (G : Matrix (Fin 1) (Fin 1) ℂ),
      sys.IsRightSecondOrderSylvester S L PiMat ∧
      Qp ^ 2 * UpsP * sys.M + Qp * UpsP * sys.D + UpsP * sys.K = Rp * Cp0 + Qp * Rp * Cp1 ∧
      Cp0 * PiMat = 0 ∧ Cp1 * PiMat = 0 ∧
      (UpsP * PiMat).rank = 1 ∧
      matrixSpectrum Qp ⊆ (sys.reducedFamilyG S L PiMat F₂ F₁ G 0).poleSet ∧
      (-3 : ℂ) ∈ (sys.reducedFamilyG S L PiMat F₂ F₁ G 0).poleSet := by
  let S : Matrix (Fin 1) (Fin 1) ℂ := 0
  let L : Matrix (Fin 1) (Fin 1) ℂ := 1
  let PiMat : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![1], ![1 / 3]]
  let Rp : Matrix (Fin 1) (Fin 1) ℂ := 1
  let Cp0 : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of ![![1, -3]]
  let Cp1 : Matrix (Fin 1) (Fin 2) ℂ := 0
  let Qp : Matrix (Fin 1) (Fin 1) ℂ := (-3 : ℂ) • 1
  let sys : SecondOrderSystem (Fin 2) (Fin 1) (Fin 1) ℂ :=
    { M := 1, D := Matrix.diagonal ![2, 5], K := Matrix.diagonal ![1, 3]
      B := Matrix.of ![![1], ![1]], Cp := Matrix.of ![![1, 0]], Cv := 0 }
  let UpsP : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of ![![1 / 4, 1]]
  have hSylvR : sys.IsRightSecondOrderSylvester S L PiMat := by
    rw [SecondOrderSystem.isRightSecondOrderSylvester_iff]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [sys, S, L, PiMat]
  have hSylvQp : Qp ^ 2 * UpsP * sys.M + Qp * UpsP * sys.D + UpsP * sys.K =
      Rp * Cp0 + Qp * Rp * Cp1 := by
    ext i j; fin_cases i; fin_cases j <;>
      · simp only [sys, Qp, Rp, UpsP, Cp0, Cp1, sq, Matrix.add_apply, Matrix.mul_apply,
          Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, Matrix.of_apply,
          Matrix.mul_zero, Matrix.zero_apply, Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul,
          ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceEq]
        norm_num
  have hCp0 : Cp0 * PiMat = 0 := by
    ext i j; fin_cases i; fin_cases j
    simp only [Cp0, PiMat, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply, Fin.sum_univ_two,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; norm_num
  have hCp1 : Cp1 * PiMat = 0 := by simp [Cp1]
  let F₂ : Matrix (Fin 1) (Fin 1) ℂ := 1
  let F₁ : Matrix (Fin 1) (Fin 1) ℂ := (26 / 7 : ℂ) • 1
  let G : Matrix (Fin 1) (Fin 1) ℂ := (15 / 7 : ℂ) • 1
  have hUP_inj : Function.Injective (UpsP * PiMat).vecMul := fun u v huv ↦ by
    ext j; rw [Fin.eq_zero j]
    have h0 := congrFun huv 0
    simp only [UpsP, PiMat, Matrix.vecMul, dotProduct, Matrix.mul_apply, Matrix.of_apply,
      Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h0
    have h0' : u 0 * (7 / 12 : ℂ) = v 0 * (7 / 12 : ℂ) := by linear_combination h0
    exact mul_right_cancel₀ (by norm_num) h0'
  have hrank : (UpsP * PiMat).rank = 1 := by
    rw [← Matrix.rank_transpose]
    exact (Matrix.rank_eq_card_iff_mulVec_injective (UpsP * PiMat)ᵀ).mpr fun a b hab ↦
      hUP_inj (by
        change a ᵥ* (UpsP * PiMat) = b ᵥ* (UpsP * PiMat)
        rw [← Matrix.mulVec_transpose, ← Matrix.mulVec_transpose]; exact hab)
  have hF₂ : UpsP * PiMat * F₂ = UpsP * sys.M * PiMat := by
    ext i j; fin_cases i; fin_cases j; simp [sys, UpsP, PiMat, F₂]
  have hF₁ : UpsP * PiMat * F₁ = UpsP * sys.D * PiMat := by
    ext i j; fin_cases i; fin_cases j
    simp only [sys, UpsP, PiMat, F₁, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.of_apply, Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, ↓reduceIte,
      Matrix.diagonal_apply, Fin.zero_eta, Fin.reduceEq]
    norm_num
  have hG : UpsP * PiMat * G = UpsP * sys.B := by
    ext i j; fin_cases i; fin_cases j
    simp [sys, UpsP, PiMat, G, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hsub := matrixSpectrum_subset_poleSet_reducedFamilyG Cp0 Cp1 hSylvR hSylvQp hCp0 hCp1 hrank
    hF₂ hF₁ hG (H₁ := 0)
  have hm3 : (-3 : ℂ) ∈ matrixSpectrum Qp := by simp [Qp, mem_matrixSpectrum_iff]
  exact ⟨sys, S, L, PiMat, Qp, Rp, UpsP, Cp0, Cp1, F₂, F₁, G,
    hSylvR, hSylvQp, hCp0, hCp1, hrank, hsub, hsub hm3⟩

end NonVacuity

end Papers.arxiv_2305_01254
