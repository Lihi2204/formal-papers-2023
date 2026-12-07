module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqi Chen, Saiyu Wang, Hui Zhang, "The
   moment map for the variety of Leibniz algebras", arXiv:2301.13203,
   https://arxiv.org/abs/2301.13203, DOI: https://doi.org/10.1142/s0219199723500438. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_13203.Extensions
public import Papers.arxiv_2301_13203.LevelOneLeibniz
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Fin.Tuple.Basic

/-!
# General Reductive Extensions of Critical Points

Formalization of the general reductive extension construction (Theorem 4.10 `\label{converse}` and
Remark 4.10.1 `\label{s-c}`) together with a concrete non-solvable, non-Lie 5-dimensional
$\mathfrak{sl}_2(\mathbb{C}) \oplus \mu_{sy,2}$ non-vacuity witness from Section 4.4 (`main.tex`,
lines 710--765) of Zhiqi Chen, Saiyu Wang, and Hui Zhang,
*The moment map for the variety of Leibniz algebras* (`arXiv:2301.13203v3`), proved in Lean with
standard Lean axioms.

## Main declarations

- `genExtMetric_hnz_of_reductive`:
  automatic nondegeneracy of the general extension metric $\langle \cdot, \cdot \rangle$ on a
  reductive Lie algebra $\mathfrak{f} = \mathfrak{h} \oplus \mathfrak{z}$ from $[\mathfrak{h},
  \mathfrak{h}] = \mathfrak{h}$, skew-Hermiticity on $\mathfrak{h}$, and hypothesis (ii) on
  $\mathfrak{z}$.
- `general_extension_critical_point_of_leibniz`:
  Remark 4.10.1 for Theorem 4.10, proving the general extension critical-point
  theorem for left Leibniz extensions $\mu = \mathfrak{f} \ltimes_\rho \lambda$ satisfying
  $R_A^\mu \in \mathrm{Der}(\mu)$ for all $A \in \mathbb{C}^{d_1}$.
- `general_extension_critical_point`:
  Theorem 4.10, extending a symmetric Leibniz critical point $[\lambda] \in
  S_m$ of positive type $(k_2 < \dots < k_r; d_2, \dots, d_r)$ by a reductive Lie algebra
  $\mathfrak{f} = \mathfrak{h} \oplus \mathfrak{z}$ to obtain a symmetric Leibniz critical point of
  type $(0 < k_2 < \dots < k_r; d_1, d_2, \dots, d_r)$.
- `sl2CrossAlg`, `hasCriticalType_and_critScalar_muSymNonLie_two`, `general_extension_sl2_witness`:
  concrete non-vacuity witness instantiating Theorem 4.10 on $\mathfrak{sl}_2(\mathbb{C})$ (realized
  via the complexified cross product on $\mathbb{C}^3$) and the 2-dimensional non-Lie symmetric
  Leibniz algebra $\mu_{sy,2}$, producing a 5-dimensional non-solvable, non-Lie symmetric Leibniz
  critical point of type $(0 < 1 < 2; 3, 1, 1)$.

## Source correspondence

- `main.tex`, lines 710--765:
  - Theorem 4.10: `general_extension_critical_point`.
  - Remark 4.10.1 (`\label{s-c}` for Theorem 4.10): `general_extension_critical_point_of_leibniz`.

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace LinearAlgebra.Projectivization Matrix

namespace Papers.arxiv_2301_13203

noncomputable section

/-! ### 1. Algebraic, Derivation, and Trace Identities -/

section ReductiveHelpers

variable {d₁ m n : ℕ}

private theorem adjoint_mul {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (A B : Module.End ℂ V) :
    LinearMap.adjoint (A * B) = LinearMap.adjoint B * LinearMap.adjoint A := by
  rw [Module.End.mul_eq_comp, LinearMap.adjoint_comp, Module.End.mul_eq_comp]

private theorem leftMulOp_bracket_of_isLieAlg {f : AlgSpace d₁} (hf : IsLieAlg f) (A B : Cn d₁) :
    leftMulOp f (f A B) = leftMulOp f A * leftMulOp f B - leftMulOp f B * leftMulOp f A := by
  refine LinearMap.ext fun C ↦ ?_
  have h := hf.isLeibnizAlg.left_leibniz A B C
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, leftMulOp_apply]
  exact eq_sub_of_add_eq h.symm

private theorem Lρ_bracket_of_isLeibnizAlg {f : AlgSpace d₁}
    {Lρ Rρ : Cn d₁ →ₗ[ℂ] Module.End ℂ (Cn m)} {lam : AlgSpace m}
    (hμ : IsLeibnizAlg (extAlg f Lρ Rρ lam)) (A B : Cn d₁) :
    Lρ (f A B) = Lρ A * Lρ B - Lρ B * Lρ A := by
  refine LinearMap.ext fun Y ↦ ?_
  have h := congrArg (fun w ↦ ((splitEquiv d₁ m).symm w).2)
    (hμ.left_leibniz (splitEquiv d₁ m (A, 0)) (splitEquiv d₁ m (B, 0)) (splitEquiv d₁ m (0, Y)))
  simp only [extAlg_apply, map_add, Prod.snd_add, map_zero, LinearMap.zero_apply, add_zero,
    LinearEquiv.symm_apply_apply] at h
  simp only [LinearMap.sub_apply, mul_apply_eq_comp]
  exact eq_sub_of_add_eq h.symm

private theorem Rρ_bracket_of_rightMulOp_der {f : AlgSpace d₁} (hf : IsLieAlg f)
    {Lρ Rρ : Cn d₁ →ₗ[ℂ] Module.End ℂ (Cn m)} {lam : AlgSpace m}
    (hR_der : ∀ A : Cn d₁,
      rightMulOp (extAlg f Lρ Rρ lam) (splitEquiv d₁ m (A, 0)) ∈
        derivationSubalgebra (extAlg f Lρ Rρ lam))
    (A B : Cn d₁) :
    Rρ (f A B) = Rρ B * Rρ A - Rρ A * Rρ B := by
  refine LinearMap.ext fun X ↦ ?_
  have hder := (mem_derivationSubalgebra_iff _ _).mp (hR_der A)
    (splitEquiv d₁ m (0, X)) (splitEquiv d₁ m (B, 0))
  have h := congrArg (fun w ↦ ((splitEquiv d₁ m).symm w).2) hder
  simp only [rightMulOp_apply, extAlg_apply, map_add, Prod.snd_add, map_zero, LinearMap.zero_apply,
    add_zero, zero_add, LinearEquiv.symm_apply_apply] at h
  have hskew : f B A = -f A B := hf.skew A B
  change (Rρ A) ((Rρ B) X) = (Rρ B) ((Rρ A) X) + (Rρ (f B A)) X at h
  rw [hskew, map_neg, LinearMap.neg_apply] at h
  simp only [LinearMap.sub_apply, mul_apply_eq_comp]
  rw [eq_sub_iff_add_eq, add_comm, h]; abel

private theorem rightMulOp_mem_derivationSubalgebra_of_isSymLeibnizAlg {μ : AlgSpace n}
    (hμ : IsSymLeibnizAlg μ) (z : Cn n) :
    rightMulOp μ z ∈ derivationSubalgebra μ := by
  rw [mem_derivationSubalgebra_iff, isAlgDerivation_def]
  intro x y
  simpa [rightMulOp_apply] using hμ.right_leibniz x y z

private theorem trace_adjoint_skew_invariance {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {X A B A' B' : Module.End ℂ V} (hX : LinearMap.adjoint X = -X)
    (hsame : (A' = X * A - A * X ∧ B' = X * B - B * X) ∨
      (A' = A * X - X * A ∧ B' = B * X - X * B)) :
    LinearMap.trace ℂ V (LinearMap.adjoint A' * B) +
      LinearMap.trace ℂ V (LinearMap.adjoint A * B') = 0 := by
  have hcase (A₁ B₁ : Module.End ℂ V) (h1 : A₁ = X * A - A * X) (h2 : B₁ = X * B - B * X) :
      LinearMap.trace ℂ V (LinearMap.adjoint A₁ * B) +
        LinearMap.trace ℂ V (LinearMap.adjoint A * B₁) = 0 := by
    rw [h1, h2, map_sub, adjoint_mul, adjoint_mul, hX,
      mul_neg, neg_mul, sub_neg_eq_add, add_mul, neg_mul, mul_sub,
      map_add, map_neg, map_sub, mul_assoc, mul_assoc,
      LinearMap.trace_mul_comm (R := ℂ) X (LinearMap.adjoint A * B),
      mul_assoc (LinearMap.adjoint A) B X]
    ring
  rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hcase A' B' h1 h2
  · have h1' : -A' = X * A - A * X := by rw [h1]; abel
    have h2' : -B' = X * B - B * X := by rw [h2]; abel
    have hneg := hcase (-A') (-B') h1' h2'
    rw [map_neg, neg_mul, mul_neg, map_neg, map_neg] at hneg
    linear_combination -hneg

private theorem trace_adjoint_skew_comm_zero {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {X Y Z C : Module.End ℂ V} (hX : LinearMap.adjoint X = -X)
    (hXZ : X * Z = Z * X)
    (hC : C = X * Y - Y * X ∨ C = Y * X - X * Y) :
    LinearMap.trace ℂ V (LinearMap.adjoint C * Z) = 0 := by
  have hmain : LinearMap.trace ℂ V (LinearMap.adjoint (X * Y - Y * X) * Z) = 0 := by
    rw [map_sub, adjoint_mul, adjoint_mul, hX, mul_neg, neg_mul,
      sub_neg_eq_add, add_mul, neg_mul, map_add, map_neg, mul_assoc, mul_assoc,
      LinearMap.trace_mul_comm (R := ℂ) X (LinearMap.adjoint Y * Z),
      mul_assoc (LinearMap.adjoint Y) Z X, ← hXZ]
    ring
  rcases hC with rfl | rfl
  · exact hmain
  · rw [show Y * X - X * Y = -(X * Y - Y * X) by abel, map_neg, neg_mul, map_neg, hmain, neg_zero]

private theorem trace_adjoint_skew_real {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {T₁ T₂ : Module.End ℂ V} (h₁ : LinearMap.adjoint T₁ = -T₁) (h₂ : LinearMap.adjoint T₂ = -T₂) :
    ((LinearMap.trace ℂ V (LinearMap.adjoint T₁ * T₂)).re : ℂ) =
      LinearMap.trace ℂ V (LinearMap.adjoint T₁ * T₂) := by
  rw [← Complex.conj_eq_iff_re]
  have h1 : LinearMap.trace ℂ V (LinearMap.adjoint T₁ * T₂) =
      -LinearMap.trace ℂ V (T₁ * T₂) := by rw [h₁, neg_mul, map_neg]
  have h2 : LinearMap.trace ℂ V (LinearMap.adjoint T₂ * T₁) =
      -LinearMap.trace ℂ V (T₁ * T₂) := by
    rw [h₂, neg_mul, map_neg, LinearMap.trace_mul_comm (R := ℂ) T₂ T₁]
  have hconj : starRingEnd ℂ (LinearMap.trace ℂ V (LinearMap.adjoint T₁ * T₂)) =
      LinearMap.trace ℂ V (LinearMap.adjoint T₂ * T₁) := by
    let b := stdOrthonormalBasis ℂ V
    rw [LinearMap.trace_eq_sum_inner _ b, LinearMap.trace_eq_sum_inner _ b, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_apply_eq_comp, mul_apply_eq_comp, LinearMap.adjoint_inner_right,
      LinearMap.adjoint_inner_right, inner_conj_symm]
  rw [hconj, h2, h1]

private theorem inner_momentOp_of_skew_stdBasis {f : AlgSpace d₁}
    (hskew : ∀ i : Fin d₁,
      LinearMap.adjoint (leftMulOp f (stdBasis d₁ i)) = -leftMulOp f (stdBasis d₁ i))
    (A B : Cn d₁) :
    ⟪momentOp f A, B⟫_ℂ =
      -2 * LinearMap.trace ℂ (Cn d₁) (LinearMap.adjoint (leftMulOp f A) * leftMulOp f B) := by
  rw [inner_momentOp_apply (stdBasis d₁) f, trace_adjoint_mul_eq_sum]
  have h12 :
      (∑ i : Fin d₁, ∑ j : Fin d₁,
          starRingEnd ℂ ⟪f (stdBasis d₁ i) (stdBasis d₁ j), A⟫_ℂ *
            ⟪f (stdBasis d₁ i) (stdBasis d₁ j), B⟫_ℂ) =
      (∑ i : Fin d₁, ∑ j : Fin d₁,
          ⟪f (stdBasis d₁ i) A, stdBasis d₁ j⟫_ℂ *
            starRingEnd ℂ ⟪f (stdBasis d₁ i) B, stdBasis d₁ j⟫_ℂ) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hA : ⟪f (stdBasis d₁ i) (stdBasis d₁ j), A⟫_ℂ =
        -⟪stdBasis d₁ j, f (stdBasis d₁ i) A⟫_ℂ := by
      change ⟪leftMulOp f (stdBasis d₁ i) (stdBasis d₁ j), A⟫_ℂ = _
      rw [← LinearMap.adjoint_inner_right, hskew i, LinearMap.neg_apply, inner_neg_right,
        leftMulOp_apply]
    have hB : ⟪f (stdBasis d₁ i) (stdBasis d₁ j), B⟫_ℂ =
        -⟪stdBasis d₁ j, f (stdBasis d₁ i) B⟫_ℂ := by
      change ⟪leftMulOp f (stdBasis d₁ i) (stdBasis d₁ j), B⟫_ℂ = _
      rw [← LinearMap.adjoint_inner_right, hskew i, LinearMap.neg_apply, inner_neg_right,
        leftMulOp_apply]
    rw [hA, hB, map_neg, inner_conj_symm, inner_conj_symm]; ring
  have h3 :
      (∑ i : Fin d₁, ∑ j : Fin d₁,
          ⟪f A (stdBasis d₁ i), stdBasis d₁ j⟫_ℂ *
            starRingEnd ℂ ⟪f B (stdBasis d₁ i), stdBasis d₁ j⟫_ℂ) =
        ∑ i : Fin d₁, ⟪leftMulOp f A (stdBasis d₁ i), leftMulOp f B (stdBasis d₁ i)⟫_ℂ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [inner_conj_symm]
    exact (stdBasis d₁).sum_inner_mul_inner (f A (stdBasis d₁ i)) (f B (stdBasis d₁ i))
  rw [h12, h3]; ring

private theorem leftMulOp_gl_smul (g : LinearMap.GeneralLinearGroup ℂ (Cn d₁))
    (f : AlgSpace d₁) (A : Cn d₁) :
    leftMulOp (g • f) A = g.1 * leftMulOp f (g.toLinearEquiv.symm A) * g.inv := by
  refine LinearMap.ext fun C ↦ ?_
  simp only [leftMulOp_apply, gl_smul_algSpace_apply, mul_apply_eq_comp]
  rfl

private theorem rightMulOp_gl_smul (g : LinearMap.GeneralLinearGroup ℂ (Cn n))
    (μ : AlgSpace n) (v : Cn n) :
    rightMulOp (g • μ) v = g.1 * rightMulOp μ (g.toLinearEquiv.symm v) * g.inv := by
  refine LinearMap.ext fun u ↦ ?_
  simp only [rightMulOp_apply, gl_smul_algSpace_apply, mul_apply_eq_comp]
  rfl

private theorem conj_mem_derivationSubalgebra_gl_smul
    (g : LinearMap.GeneralLinearGroup ℂ (Cn n)) {μ : AlgSpace n} {D : Module.End ℂ (Cn n)}
    (hD : D ∈ derivationSubalgebra μ) :
    g.1 * D * g.inv ∈ derivationSubalgebra (g • μ) := by
  rw [mem_derivationSubalgebra_iff, isAlgDerivation_def] at hD ⊢
  intro u v
  have hinv_val (z : Cn n) : g.inv (g.1 z) = z := g.toLinearEquiv.symm_apply_apply z
  change g.1 (D (g.inv ((g • μ) u v))) =
    (g • μ) (g.1 (D (g.inv u))) v + (g • μ) u (g.1 (D (g.inv v)))
  simp only [gl_smul_algSpace_apply]
  change g.1 (D (g.inv (g.1 (μ (g.inv u) (g.inv v))))) =
    g.1 (μ (g.inv (g.1 (D (g.inv u)))) (g.inv v)) + g.1 (μ (g.inv u) (g.inv (g.1 (D (g.inv v)))))
  rw [hinv_val, hinv_val, hinv_val, hD, map_add]

private theorem isNormal_smul {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] {T : Module.End ℂ V}
    (hT : T * LinearMap.adjoint T = LinearMap.adjoint T * T) (c : ℂ) :
    (c • T) * LinearMap.adjoint (c • T) = LinearMap.adjoint (c • T) * (c • T) := by
  rw [map_smulₛₗ, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, hT, smul_comm]

private theorem isNormal_of_skew {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] {T : Module.End ℂ V} (hT : LinearMap.adjoint T = -T) :
    T * LinearMap.adjoint T = LinearMap.adjoint T * T := by
  rw [hT, mul_neg, neg_mul]

private theorem adjoint_real_linear_comb_skew {ι : Type*} [Fintype ι] {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (Φ : Cn d₁ →ₗ[ℂ] Module.End ℂ V) (v : ι → Cn d₁) (r : ι → ℝ)
    (hskew : ∀ i : ι, LinearMap.adjoint (Φ (v i)) = -Φ (v i)) :
    LinearMap.adjoint (Φ (∑ i : ι, (r i : ℂ) • v i)) = -Φ (∑ i : ι, (r i : ℂ) • v i) := by
  rw [map_sum, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, map_smulₛₗ, Complex.conj_ofReal, hskew i, smul_neg]

end ReductiveHelpers

/-! ### 2. Automatic Nondegeneracy and Standard-Metric Core -/

section GeneralExtCore

variable {d₁ m r d_h d_z : ℕ}

/-- Nondegeneracy of the general extension metric on a reductive Lie algebra
$\mathfrak{f} = \mathfrak{h} \oplus \mathfrak{z}$: if $\mathrm{ad}_{\mathfrak{f}}(A) = 0$ then
$A \in \mathfrak{z}$ (since $\mathfrak{h} = [\mathfrak{h}, \mathfrak{h}]$ is orthogonal to the
center of $\mathfrak{h}$ under $\langle \cdot, \cdot \rangle_1$), whence $L_A^\rho \neq 0$ or
$R_A^\rho \neq 0$ by hypothesis (ii). -/
theorem genExtMetric_hnz_of_reductive {f : AlgSpace d₁} (hf_lie : IsLieAlg f)
    {h z : Submodule ℂ (Cn d₁)}
    (hh_perfect : ∀ A ∈ h, A ∈ Submodule.span ℂ { C : Cn d₁ | ∃ X ∈ h, ∃ Y ∈ h, C = f X Y })
    (hz_central : ∀ Z ∈ z, ∀ A : Cn d₁, f Z A = 0)
    (hhz_disj : Disjoint h z)
    {Lρ Rρ : Cn d₁ →ₗ[ℂ] Module.End ℂ (Cn m)}
    (hnz_z : ∀ Z ∈ z, Z ≠ 0 → Lρ Z ≠ 0 ∨ Rρ Z ≠ 0)
    {hip₁ : HermitianInnerProduct d₁}
    (b : Module.Basis (Fin d_h ⊕ Fin d_z) ℂ (Cn d₁))
    (hb_h : ∀ i : Fin d_h, b (Sum.inl i) ∈ h)
    (hb_z : ∀ j : Fin d_z, b (Sum.inr j) ∈ z)
    (hskew_f : ∀ i : Fin d_h,
      hipAdjoint hip₁ (leftMulOp f (b (Sum.inl i))) = -leftMulOp f (b (Sum.inl i))) :
    ∀ A : Cn d₁, A ≠ 0 → leftMulOp f A ≠ 0 ∨ Lρ A ≠ 0 ∨ Rρ A ≠ 0 := by
  intro A hA
  by_cases had : leftMulOp f A ≠ 0
  · exact Or.inl had
  push Not at had
  let H : Cn d₁ := ∑ i : Fin d_h, b.repr A (Sum.inl i) • b (Sum.inl i)
  let Z : Cn d₁ := ∑ j : Fin d_z, b.repr A (Sum.inr j) • b (Sum.inr j)
  have hH_mem : H ∈ h := Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hb_h i)
  have hZ_mem : Z ∈ z := Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hb_z j)
  have hA_eq : A = H + Z := by
    have hsum := (b.sum_repr A).symm
    rw [Fintype.sum_sum_type] at hsum
    exact hsum
  have hZ_ad : leftMulOp f Z = 0 := LinearMap.ext fun B ↦ hz_central Z hZ_mem B
  have hH_ad : leftMulOp f H = 0 := by
    have h1 : leftMulOp f H + leftMulOp f Z = 0 := by
      rw [← leftMulOp_add_right, ← hA_eq, had]
    rwa [hZ_ad, add_zero] at h1
  have hf_BH (B : Cn d₁) : f B H = 0 := by
    rw [hf_lie.skew H B, show f H B = leftMulOp f H B from rfl, hH_ad, LinearMap.zero_apply,
      neg_zero]
  have hspan_h : ∀ X ∈ h, X ∈ Submodule.span ℂ (Set.range fun i : Fin d_h ↦ b (Sum.inl i)) := by
    intro X hX
    have hX_eq : X = (∑ i : Fin d_h, b.repr X (Sum.inl i) • b (Sum.inl i)) +
        (∑ j : Fin d_z, b.repr X (Sum.inr j) • b (Sum.inr j)) := by
      have hsum := (b.sum_repr X).symm
      rw [Fintype.sum_sum_type] at hsum; exact hsum
    have h1 : (∑ i : Fin d_h, b.repr X (Sum.inl i) • b (Sum.inl i)) ∈ h :=
      Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hb_h i)
    have h2 : (∑ j : Fin d_z, b.repr X (Sum.inr j) • b (Sum.inr j)) ∈ z :=
      Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hb_z j)
    have h2_mem_h : (∑ j : Fin d_z, b.repr X (Sum.inr j) • b (Sum.inr j)) ∈ h := by
      have heq : (∑ j : Fin d_z, b.repr X (Sum.inr j) • b (Sum.inr j)) =
          X - ∑ i : Fin d_h, b.repr X (Sum.inl i) • b (Sum.inl i) := eq_sub_of_add_eq' hX_eq.symm
      rw [heq]; exact Submodule.sub_mem h hX h1
    have h2_zero : (∑ j : Fin d_z, b.repr X (Sum.inr j) • b (Sum.inr j)) = 0 :=
      (Submodule.mem_bot ℂ).mp ((Submodule.disjoint_def.mp hhz_disj) _ h2_mem_h h2)
    rw [hX_eq, h2_zero, add_zero]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have horth_span : ∀ X ∈ Submodule.span ℂ (Set.range fun i : Fin d_h ↦ b (Sum.inl i)),
      ∀ Y : Cn d₁, hip₁.form (f X Y) H = 0 := by
    intro X hX Y
    induction hX using Submodule.span_induction with
    | mem _ hx =>
      rcases hx with ⟨i, rfl⟩
      change hip₁.form (leftMulOp f (b (Sum.inl i)) Y) H = 0
      rw [← hipAdjoint_inner_right, hskew_f i, LinearMap.neg_apply, leftMulOp_apply,
        hf_BH (b (Sum.inl i)), neg_zero, map_zero]
    | zero => change hip₁.form (f.toBilin 0 Y) H = 0; simp
    | add x₁ x₂ _ _ ih₁ ih₂ =>
      rw [AlgSpace.map_add_left, map_add, LinearMap.add_apply, ih₁, ih₂, add_zero]
    | smul c x _ ih =>
      rw [AlgSpace.map_smul_left, map_smulₛₗ, LinearMap.smul_apply, ih, smul_zero]
  have horth_comm : ∀ C ∈ Submodule.span ℂ { C : Cn d₁ | ∃ X ∈ h, ∃ Y ∈ h, C = f X Y },
      hip₁.form C H = 0 := by
    intro C hC
    induction hC using Submodule.span_induction with
    | mem _ hC' => rcases hC' with ⟨X, hX, Y, _, rfl⟩; exact horth_span X (hspan_h X hX) Y
    | zero => simp
    | add x₁ x₂ _ _ ih₁ ih₂ => rw [map_add, LinearMap.add_apply, ih₁, ih₂, add_zero]
    | smul c x _ ih => rw [map_smulₛₗ, LinearMap.smul_apply, ih, smul_zero]
  have hHH : hip₁.form H H = 0 := horth_comm H (hh_perfect H hH_mem)
  have hH0 : H = 0 := by
    by_contra hne
    have hpos := hip₁.pos_def H hne
    rw [hHH, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos
  have hAZ : A = Z := by rw [hA_eq, hH0, zero_add]
  rw [hAZ] at hA ⊢
  exact Or.inr (hnz_z Z hZ_mem hA)

/-- Standard-metric core of Theorem 4.10 and Remark 4.10.1: assuming `hip₁ = stdHermitianInner d₁`
and a splitting `e_idx : Fin d_h ⊕ Fin d_z ≃ Fin d₁` placing `h` on `Sum.inl` and `z` on `Sum.inr`
of `stdBasis d₁`, constructs `g_mid ∈ GL(d₁, ℂ)` realizing `genExtMetric` as `stdHermitianInner d₁`
such that `(blockGL g_mid 1) • extAlg f Lρ Rρ lam` has the exact block moment operator
`c_λ I + diag(0, D_λ)`. -/
private theorem general_extension_std_metric_core (hd₁ : 0 < d₁) {lam : AlgSpace m}
    {k : Fin r → ℤ} {d : Fin r → ℕ} (hcrit_lam : HasCriticalType lam r k d)
    (hk0 : 0 < k ⟨0, hcrit_lam.pos_r⟩)
    {f : AlgSpace d₁} (hf_lie : IsLieAlg f)
    {h z : Submodule ℂ (Cn d₁)}
    (hh_perfect : ∀ A ∈ h, A ∈ Submodule.span ℂ { C : Cn d₁ | ∃ X ∈ h, ∃ Y ∈ h, C = f X Y })
    (hz_central : ∀ Z ∈ z, ∀ A : Cn d₁, f Z A = 0)
    (hhz_disj : Disjoint h z)
    {Lρ Rρ : Cn d₁ →ₗ[ℂ] Module.End ℂ (Cn m)}
    (hμ_leib : IsLeibnizAlg (extAlg f Lρ Rρ lam))
    (hR_der : ∀ A : Cn d₁,
      rightMulOp (extAlg f Lρ Rρ lam) (splitEquiv d₁ m (A, 0)) ∈
        derivationSubalgebra (extAlg f Lρ Rρ lam))
    (hcomm : ∀ A : Cn d₁, critDeriv lam * Lρ A = Lρ A * critDeriv lam ∧
      critDeriv lam * Rρ A = Rρ A * critDeriv lam)
    (hnorm_z : ∀ Z ∈ z,
      Lρ Z * LinearMap.adjoint (Lρ Z) = LinearMap.adjoint (Lρ Z) * Lρ Z ∧
      Rρ Z * LinearMap.adjoint (Rρ Z) = LinearMap.adjoint (Rρ Z) * Rρ Z)
    (hnz : ∀ A : Cn d₁, A ≠ 0 → leftMulOp f A ≠ 0 ∨ Lρ A ≠ 0 ∨ Rρ A ≠ 0)
    (e_idx : Fin d_h ⊕ Fin d_z ≃ Fin d₁)
    (heH : ∀ i : Fin d_h, stdBasis d₁ (e_idx (Sum.inl i)) ∈ h)
    (heZ : ∀ j : Fin d_z, stdBasis d₁ (e_idx (Sum.inr j)) ∈ z)
    (hskew : ∀ i : Fin d_h,
      LinearMap.adjoint (leftMulOp f (stdBasis d₁ (e_idx (Sum.inl i)))) =
        -leftMulOp f (stdBasis d₁ (e_idx (Sum.inl i))) ∧
      LinearMap.adjoint (Lρ (stdBasis d₁ (e_idx (Sum.inl i)))) =
        -Lρ (stdBasis d₁ (e_idx (Sum.inl i))) ∧
      LinearMap.adjoint (Rρ (stdBasis d₁ (e_idx (Sum.inl i)))) =
        -Rρ (stdBasis d₁ (e_idx (Sum.inl i)))) :
    ∃ g_mid : LinearMap.GeneralLinearGroup ℂ (Cn d₁),
      let hip := genExtMetric (critScalar_neg hcrit_lam.ne_zero) f (stdHermitianInner d₁) Lρ Rρ hnz
      let μ' := blockGL g_mid (1 : LinearMap.GeneralLinearGroup ℂ (Cn m)) • extAlg f Lρ Rρ lam
      g_mid • hip = stdHermitianInner d₁ ∧
      μ' ≠ 0 ∧ HasCriticalType μ' (r + 1) (Fin.cons 0 k) (Fin.cons d₁ d) ∧
      critScalar μ' = critScalar lam ∧
      momentOp μ' = (critScalar lam : ℂ) • (1 : Module.End ℂ (Cn (d₁ + m))) +
        blockEnd 0 (critDeriv lam) := by
  classical
  let hip := genExtMetric (critScalar_neg hcrit_lam.ne_zero) f (stdHermitianInner d₁) Lρ Rρ hnz
  let eH : Fin d_h → Cn d₁ := fun i ↦ stdBasis d₁ (e_idx (Sum.inl i))
  let eZ : Fin d_z → Cn d₁ := fun j ↦ stdBasis d₁ (e_idx (Sum.inr j))
  -- Step 1: Span characterizations of h and z
  have hmem_h_iff : ∀ X : Cn d₁, X ∈ h ↔
      ∀ j : Fin d_z, ⟪eZ j, X⟫_ℂ = 0 := by
    intro X
    have hdecomp : X = (∑ i : Fin d_h, ⟪eH i, X⟫_ℂ • eH i) +
        (∑ j : Fin d_z, ⟪eZ j, X⟫_ℂ • eZ j) := by
      have h1 := ((stdBasis d₁).sum_repr' X).symm
      rw [← Equiv.sum_comp e_idx, Fintype.sum_sum_type] at h1
      exact h1
    have hH_mem : (∑ i : Fin d_h, ⟪eH i, X⟫_ℂ • eH i) ∈ h :=
      Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (heH i)
    have hZ_mem : (∑ j : Fin d_z, ⟪eZ j, X⟫_ℂ • eZ j) ∈ z :=
      Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (heZ j)
    constructor
    · intro hX j
      have hZ_in_h : (∑ j' : Fin d_z, ⟪eZ j', X⟫_ℂ • eZ j') ∈ h := by
        rw [show (∑ j' : Fin d_z, ⟪eZ j', X⟫_ℂ • eZ j') =
          X - ∑ i : Fin d_h, ⟪eH i, X⟫_ℂ • eH i from eq_sub_of_add_eq' hdecomp.symm]
        exact Submodule.sub_mem h hX hH_mem
      have hZ0 : (∑ j' : Fin d_z, ⟪eZ j', X⟫_ℂ • eZ j') = 0 :=
        (Submodule.mem_bot ℂ).mp ((Submodule.disjoint_def.mp hhz_disj) _ hZ_in_h hZ_mem)
      have hinner := congrArg (⟪eZ j, ·⟫_ℂ) hZ0
      rw [inner_sum, inner_zero_right] at hinner
      simpa [eZ, inner_smul_right, orthonormal_iff_ite.mp (stdBasis d₁).orthonormal] using hinner
    · intro horth
      have hz0 : (∑ j : Fin d_z, ⟪eZ j, X⟫_ℂ • eZ j) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by rw [horth j, zero_smul]
      rw [hdecomp, hz0, add_zero]
      exact hH_mem
  have hmem_z_iff : ∀ X : Cn d₁, X ∈ z ↔
      ∀ i : Fin d_h, ⟪eH i, X⟫_ℂ = 0 := by
    intro X
    have hdecomp : X = (∑ i : Fin d_h, ⟪eH i, X⟫_ℂ • eH i) +
        (∑ j : Fin d_z, ⟪eZ j, X⟫_ℂ • eZ j) := by
      have h1 := ((stdBasis d₁).sum_repr' X).symm
      rw [← Equiv.sum_comp e_idx, Fintype.sum_sum_type] at h1
      exact h1
    have hH_mem : (∑ i : Fin d_h, ⟪eH i, X⟫_ℂ • eH i) ∈ h :=
      Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (heH i)
    have hZ_mem : (∑ j : Fin d_z, ⟪eZ j, X⟫_ℂ • eZ j) ∈ z :=
      Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (heZ j)
    constructor
    · intro hX i
      have hH_in_z : (∑ i' : Fin d_h, ⟪eH i', X⟫_ℂ • eH i') ∈ z := by
        rw [show (∑ i' : Fin d_h, ⟪eH i', X⟫_ℂ • eH i') =
          X - ∑ j : Fin d_z, ⟪eZ j, X⟫_ℂ • eZ j from eq_sub_of_add_eq hdecomp.symm]
        exact Submodule.sub_mem z hX hZ_mem
      have hH0 : (∑ i' : Fin d_h, ⟪eH i', X⟫_ℂ • eH i') = 0 :=
        (Submodule.mem_bot ℂ).mp ((Submodule.disjoint_def.mp hhz_disj) _ hH_mem hH_in_z)
      have hinner := congrArg (⟪eH i, ·⟫_ℂ) hH0
      rw [inner_sum, inner_zero_right] at hinner
      simpa [eH, inner_smul_right, orthonormal_iff_ite.mp (stdBasis d₁).orthonormal] using hinner
    · intro horth
      have hh0 : (∑ i : Fin d_h, ⟪eH i, X⟫_ℂ • eH i) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [horth i, zero_smul]
      rw [hdecomp, hh0, zero_add]
      exact hZ_mem
  have hspan_h : ∀ X ∈ h, X = ∑ i : Fin d_h, ⟪eH i, X⟫_ℂ • eH i := fun X hX ↦ by
    have h1 := ((stdBasis d₁).sum_repr' X).symm
    rw [← Equiv.sum_comp e_idx, Fintype.sum_sum_type] at h1
    have hz0 : (∑ j : Fin d_z, ⟪eZ j, X⟫_ℂ • eZ j) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [(hmem_h_iff X).mp hX j, zero_smul]
    change X = (∑ i : Fin d_h, ⟪eH i, X⟫_ℂ • eH i) + (∑ j : Fin d_z, ⟪eZ j, X⟫_ℂ • eZ j) at h1
    rw [hz0, add_zero] at h1
    exact h1
  let P : Module.End ℂ (Cn d₁) :=
    { toFun := fun B ↦ ∑ p : Fin d₁, hip.form (stdBasis d₁ p) B • stdBasis d₁ p
      map_add' := fun B₁ B₂ ↦ by
        simp only [map_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c B ↦ by
        simp only [map_smul, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  have hP_inner (A B : Cn d₁) : ⟪A, P B⟫_ℂ = hip.form A B := by
    rw [← (stdBasis d₁).sum_repr' A, sum_inner, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [inner_smul_left, map_smulₛₗ, LinearMap.smul_apply]
    congr 1
    simp only [P, LinearMap.coe_mk, AddHom.coe_mk, inner_sum, inner_smul_right,
      orthonormal_iff_ite.mp (stdBasis d₁).orthonormal, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hP_symm : P.IsSymmetric := fun A B ↦ by
    rw [← inner_conj_symm, hP_inner, ← Complex.star_def, hip.conj_symm, ← hP_inner]
  have hhip_orth (H : Cn d₁) (hH : H ∈ h) (Z : Cn d₁) (hZ : Z ∈ z) : hip.form H Z = 0 := by
    have hgen : ∀ (i : Fin d_h) (Y : Cn d₁), hip.form (f (eH i) Y) Z = 0 := fun i Y ↦ by
      simp only [hip, genExtMetric_form_apply, hipAdjoint_stdHermitianInner]
      have hfZ : leftMulOp f Z = 0 := LinearMap.ext fun B ↦ hz_central Z hZ B
      have hf_comm_L : Lρ (eH i) * Lρ Z = Lρ Z * Lρ (eH i) := by
        have hbr := Lρ_bracket_of_isLeibnizAlg hμ_leib (eH i) Z
        have hf0 : f (eH i) Z = 0 := by rw [hf_lie.skew Z (eH i), hz_central Z hZ, neg_zero]
        rw [hf0, map_zero] at hbr; exact sub_eq_zero.mp hbr.symm
      have hf_comm_R : Rρ (eH i) * Rρ Z = Rρ Z * Rρ (eH i) := by
        have hbr := Rρ_bracket_of_rightMulOp_der hf_lie hR_der (eH i) Z
        have hf0 : f (eH i) Z = 0 := by rw [hf_lie.skew Z (eH i), hz_central Z hZ, neg_zero]
        rw [hf0, map_zero] at hbr; exact (sub_eq_zero.mp hbr.symm).symm
      have htrL := trace_adjoint_skew_comm_zero (hskew i).2.1 hf_comm_L
        (Or.inl (Lρ_bracket_of_isLeibnizAlg hμ_leib (eH i) Y))
      have htrR := trace_adjoint_skew_comm_zero (hskew i).2.2 hf_comm_R
        (Or.inr (Rρ_bracket_of_rightMulOp_der hf_lie hR_der (eH i) Y))
      rw [hfZ, mul_zero, map_zero, htrL, htrR]; ring
    have hcomm_span : ∀ C ∈ Submodule.span ℂ { C : Cn d₁ | ∃ X ∈ h, ∃ Y ∈ h, C = f X Y },
        hip.form C Z = 0 := by
      intro C hC
      induction hC using Submodule.span_induction with
      | mem _ hC' =>
        rcases hC' with ⟨X, hX, Y, _, rfl⟩
        rw [hspan_h X hX]
        change hip.form (f.toBilin (∑ i : Fin d_h, ⟪eH i, X⟫_ℂ • eH i) Y) Z = 0
        rw [map_sum, LinearMap.sum_apply, map_sum, LinearMap.sum_apply]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [map_smul, LinearMap.smul_apply, map_smulₛₗ, LinearMap.smul_apply]
        change starRingEnd ℂ ⟪eH i, X⟫_ℂ • hip.form (f (eH i) Y) Z = 0
        rw [hgen i Y, smul_zero]
      | zero => simp
      | add x₁ x₂ _ _ ih₁ ih₂ => rw [map_add, LinearMap.add_apply, ih₁, ih₂, add_zero]
      | smul c x _ ih => rw [map_smulₛₗ, LinearMap.smul_apply, ih, smul_zero]
    exact hcomm_span H (hh_perfect H hH)
  have hP_pres_h (H : Cn d₁) (hH : H ∈ h) : P H ∈ h :=
    (hmem_h_iff (P H)).mpr fun j ↦ by
      rw [hP_inner, ← hip.conj_symm, hhip_orth H hH (eZ j) (heZ j), star_zero]
  have hP_pres_z (Z : Cn d₁) (hZ : Z ∈ z) : P Z ∈ z :=
    (hmem_z_iff (P Z)).mpr fun i ↦ by
      rw [hP_inner, hhip_orth (eH i) (heH i) Z hZ]
  have hP_comm_ad (X : Cn d₁) : P * leftMulOp f X = leftMulOp f X * P := by
    have heH_comm (i : Fin d_h) : P * leftMulOp f (eH i) = leftMulOp f (eH i) * P := by
      refine LinearMap.ext fun B ↦ ext_inner_left ℂ fun A ↦ ?_
      have hinv : hip.form (f (eH i) A) B + hip.form A (f (eH i) B) = 0 := by
        simp only [hip, genExtMetric_form_apply, hipAdjoint_stdHermitianInner]
        have hf_tr := trace_adjoint_skew_invariance (hskew i).1
          (Or.inl ⟨leftMulOp_bracket_of_isLieAlg hf_lie (eH i) A,
            leftMulOp_bracket_of_isLieAlg hf_lie (eH i) B⟩)
        have hL_tr := trace_adjoint_skew_invariance (hskew i).2.1
          (Or.inl ⟨Lρ_bracket_of_isLeibnizAlg hμ_leib (eH i) A,
            Lρ_bracket_of_isLeibnizAlg hμ_leib (eH i) B⟩)
        have hR_tr := trace_adjoint_skew_invariance (hskew i).2.2
          (Or.inr ⟨Rρ_bracket_of_rightMulOp_der hf_lie hR_der (eH i) A,
            Rρ_bracket_of_rightMulOp_der hf_lie hR_der (eH i) B⟩)
        linear_combination ((-2 / critScalar lam : ℝ) : ℂ) * (hf_tr + hL_tr + hR_tr)
      have h1 : ⟪A, P (f (eH i) B)⟫_ℂ = hip.form A (f (eH i) B) := hP_inner A (f (eH i) B)
      have h2 : ⟪A, f (eH i) (P B)⟫_ℂ = -hip.form (f (eH i) A) B := by
        change ⟪A, leftMulOp f (eH i) (P B)⟫_ℂ = _
        rw [← neg_neg (leftMulOp f (eH i)), ← (hskew i).1, LinearMap.neg_apply, inner_neg_right,
          LinearMap.adjoint_inner_right, leftMulOp_apply, hP_inner]
      simp only [mul_apply_eq_comp, leftMulOp_apply]
      rw [h1, h2]; linear_combination hinv
    rw [← (stdBasis d₁).sum_repr' X, ← Equiv.sum_comp e_idx, Fintype.sum_sum_type]
    change P * leftMulBilin f _ = leftMulBilin f _ * P
    rw [map_add, map_sum, map_sum, mul_add, add_mul, Finset.mul_sum, Finset.mul_sum,
      Finset.sum_mul, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, mul_smul_comm, smul_mul_assoc]
      change ⟪eH i, X⟫_ℂ • (P * leftMulOp f (eH i)) = ⟪eH i, X⟫_ℂ • (leftMulOp f (eH i) * P)
      rw [heH_comm i]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, mul_smul_comm, smul_mul_assoc]
      have h0 : leftMulBilin f (eZ j) = 0 := LinearMap.ext fun C ↦ hz_central (eZ j) (heZ j) C
      change ⟪eZ j, X⟫_ℂ • (P * leftMulBilin f (eZ j)) = ⟪eZ j, X⟫_ℂ • (leftMulBilin f (eZ j) * P)
      rw [h0, mul_zero, zero_mul]
  have hhip_eH_real (i j : Fin d_h) :
      ((hip.form (eH i) (eH j)).re : ℂ) = hip.form (eH i) (eH j) := by
    simp only [hip, genExtMetric_form_apply, hipAdjoint_stdHermitianInner]
    have h1 := trace_adjoint_skew_real (hskew i).1 (hskew j).1
    have h2 := trace_adjoint_skew_real (hskew i).2.1 (hskew j).2.1
    have h3 := trace_adjoint_skew_real (hskew i).2.2 (hskew j).2.2
    rw [← h1, ← h2, ← h3, ← Complex.ofReal_add, ← Complex.ofReal_add, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  let M : Matrix (Fin d_h) (Fin d_h) ℝ := fun i j ↦ (hip.form (eH i) (eH j)).re
  have hM : M.IsHermitian := by
    ext i j
    change M j i = M i j
    dsimp only [M]
    have hc := congrArg Complex.re (hip.conj_symm (eH i) (eH j))
    simpa [Complex.star_def] using hc.symm
  let vR : Fin d_h → EuclideanSpace ℝ (Fin d_h) := hM.eigenvectorBasis
  let lamH : Fin d_h → ℝ := hM.eigenvalues
  let u : Fin d_h → Cn d₁ := fun k ↦ ∑ i : Fin d_h, ((vR k).ofLp i : ℂ) • eH i
  have hu_mem (k : Fin d_h) : u k ∈ h :=
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (heH i)
  have hu_inner (k l : Fin d_h) : ⟪u k, u l⟫_ℂ = if k = l then 1 else 0 := by
    simp only [u, sum_inner, inner_sum, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    have horth (i j : Fin d_h) : ⟪eH i, eH j⟫_ℂ = if i = j then 1 else 0 := by
      simpa [eH] using orthonormal_iff_ite.mp (stdBasis d₁).orthonormal
        (e_idx (Sum.inl i)) (e_idx (Sum.inl j))
    simp only [horth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hreal : (∑ i : Fin d_h, ((vR l).ofLp i : ℂ) * ((vR k).ofLp i : ℂ)) =
        (⟪vR k, vR l⟫_ℝ : ℂ) := by
      rw [PiLp.inner_apply, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp
    rw [hreal, orthonormal_iff_ite.mp hM.eigenvectorBasis.orthonormal k l]
    split_ifs <;> simp
  have hP_u (k : Fin d_h) : P (u k) = (lamH k : ℂ) • u k := by
    refine ext_inner_left ℂ fun A ↦ ?_
    rw [← (stdBasis d₁).sum_repr' A, ← Equiv.sum_comp e_idx, Fintype.sum_sum_type,
      inner_add_left, inner_add_left, sum_inner, sum_inner, sum_inner, sum_inner]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_smul_left, inner_smul_left]; congr 1
      have h1 : ⟪eH i, P (u k)⟫_ℂ = (((M *ᵥ (vR k).ofLp) i : ℝ) : ℂ) := by
        rw [hP_inner, map_sum]
        simp only [Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, smul_eq_mul, hhip_eH_real i j]; ring
      have h2 : ⟪eH i, (lamH k : ℂ) • u k⟫_ℂ = ((lamH k * (vR k).ofLp i : ℝ) : ℂ) := by
        rw [inner_smul_right, inner_sum]
        simp only [inner_smul_right, eH, orthonormal_iff_ite.mp (stdBasis d₁).orthonormal,
          EmbeddingLike.apply_eq_iff_eq, Sum.inl.injEq, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Complex.ofReal_mul]
      have heig : (M *ᵥ (vR k).ofLp) i = lamH k * (vR k).ofLp i := by
        simpa [Pi.smul_apply, smul_eq_mul] using congrFun (hM.mulVec_eigenvectorBasis k) i
      rw [h1, h2, heig]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_smul_left, inner_smul_left,
        (hmem_h_iff (P (u k))).mp (hP_pres_h (u k) (hu_mem k)) j,
        inner_smul_right, (hmem_h_iff (u k)).mp (hu_mem k) j, mul_zero, mul_zero, mul_zero]
  have hlamH_pos (k : Fin d_h) : 0 < lamH k := by
    have hu_ne : u k ≠ 0 := fun h0 ↦ by
      have := hu_inner k k; rw [h0, inner_zero_left] at this; simp at this
    have hpos := hip.pos_def (u k) hu_ne
    rw [← hP_inner, hP_u k, inner_smul_right, hu_inner k k] at hpos
    simpa using hpos
  let N : Matrix (Fin d_z) (Fin d_z) ℂ := fun i j ↦ hip.form (eZ i) (eZ j)
  have hN : N.IsHermitian := by
    ext i j; simp only [N]; exact hip.conj_symm (eZ j) (eZ i)
  let wC : Fin d_z → EuclideanSpace ℂ (Fin d_z) := hN.eigenvectorBasis
  let lamZ : Fin d_z → ℝ := hN.eigenvalues
  let w : Fin d_z → Cn d₁ := fun l ↦ ∑ j : Fin d_z, (wC l).ofLp j • eZ j
  have hw_mem (l : Fin d_z) : w l ∈ z :=
    Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (heZ j)
  have hw_inner (k l : Fin d_z) : ⟪w k, w l⟫_ℂ = if k = l then 1 else 0 := by
    simp only [w, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
    have horth (i j : Fin d_z) : ⟪eZ i, eZ j⟫_ℂ = if i = j then 1 else 0 := by
      simpa [eZ] using orthonormal_iff_ite.mp (stdBasis d₁).orthonormal
        (e_idx (Sum.inr i)) (e_idx (Sum.inr j))
    simp only [horth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hC : (∑ i : Fin d_z, (wC l).ofLp i * starRingEnd ℂ ((wC k).ofLp i)) = ⟪wC k, wC l⟫_ℂ := by
      rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp
    rw [hC, orthonormal_iff_ite.mp hN.eigenvectorBasis.orthonormal k l]
  have hP_w (l : Fin d_z) : P (w l) = (lamZ l : ℂ) • w l := by
    refine ext_inner_left ℂ fun A ↦ ?_
    rw [← (stdBasis d₁).sum_repr' A, ← Equiv.sum_comp e_idx, Fintype.sum_sum_type,
      inner_add_left, inner_add_left, sum_inner, sum_inner, sum_inner, sum_inner]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_smul_left, inner_smul_left,
        (hmem_z_iff (P (w l))).mp (hP_pres_z (w l) (hw_mem l)) i,
        inner_smul_right, (hmem_z_iff (w l)).mp (hw_mem l) i, mul_zero, mul_zero, mul_zero]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_smul_left, inner_smul_left]; congr 1
      have h1 : ⟪eZ i, P (w l)⟫_ℂ = (N *ᵥ (wC l).ofLp) i := by
        rw [hP_inner, map_sum]
        simp only [Matrix.mulVec, dotProduct, N]
        refine Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul]; ring
      have h2 : ⟪eZ i, (lamZ l : ℂ) • w l⟫_ℂ = (lamZ l : ℂ) * (wC l).ofLp i := by
        rw [inner_smul_right, inner_sum]
        simp only [inner_smul_right, eZ, orthonormal_iff_ite.mp (stdBasis d₁).orthonormal,
          EmbeddingLike.apply_eq_iff_eq, Sum.inr.injEq, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have heig : (N *ᵥ (wC l).ofLp) i = (lamZ l : ℂ) * (wC l).ofLp i := by
        simpa [Pi.smul_apply, Complex.real_smul] using congrFun (hN.mulVec_eigenvectorBasis l) i
      rw [h1, h2, heig]
  have hlamZ_pos (l : Fin d_z) : 0 < lamZ l := by
    have hw_ne : w l ≠ 0 := fun h0 ↦ by
      have := hw_inner l l; rw [h0, inner_zero_left] at this; simp at this
    have hpos := hip.pos_def (w l) hw_ne
    rw [← hP_inner, hP_w l, inner_smul_right, hw_inner l l] at hpos
    simpa using hpos
  -- Step 6: Combined orthonormal eigenbasis B of P on Cn d₁
  let B_vec : Fin d₁ → Cn d₁ := fun p ↦ Sum.elim u w (e_idx.symm p)
  let ev : Fin d₁ → ℝ := fun p ↦ Sum.elim lamH lamZ (e_idx.symm p)
  have hB_inner (p q : Fin d₁) : ⟪B_vec p, B_vec q⟫_ℂ = if p = q then 1 else 0 := by
    have hiff : e_idx.symm p = e_idx.symm q ↔ p = q := e_idx.symm.injective.eq_iff
    cases hp : e_idx.symm p with
    | inl i =>
      cases hq : e_idx.symm q with
      | inl j =>
        simp only [B_vec, hp, hq, Sum.elim_inl, hu_inner i j]
        have : i = j ↔ p = q := by rw [← hiff, hp, hq]; simp
        simp [this]
      | inr j =>
        have hne : p ≠ q := fun heq ↦ by rw [heq, hq] at hp; exact absurd hp (by simp)
        simp only [B_vec, hp, hq, Sum.elim_inl, Sum.elim_inr, hne, ↓reduceIte]
        rw [show u i = ∑ a : Fin d_h, ((vR i).ofLp a : ℂ) • eH a from rfl, sum_inner]
        exact Finset.sum_eq_zero fun a _ ↦ by
          rw [inner_smul_left, (hmem_z_iff (w j)).mp (hw_mem j) a, mul_zero]
    | inr i =>
      cases hq : e_idx.symm q with
      | inl j =>
        have hne : p ≠ q := fun heq ↦ by rw [heq, hq] at hp; exact absurd hp (by simp)
        simp only [B_vec, hp, hq, Sum.elim_inl, Sum.elim_inr, hne, ↓reduceIte]
        rw [show w i = ∑ a : Fin d_z, (wC i).ofLp a • eZ a from rfl, sum_inner]
        exact Finset.sum_eq_zero fun a _ ↦ by
          rw [inner_smul_left, (hmem_h_iff (u j)).mp (hu_mem j) a, mul_zero]
      | inr j =>
        simp only [B_vec, hp, hq, Sum.elim_inr, hw_inner i j]
        have : i = j ↔ p = q := by rw [← hiff, hp, hq]; simp
        simp [this]
  have hB_orth : Orthonormal ℂ B_vec := orthonormal_iff_ite.mpr hB_inner
  have : Nonempty (Fin d₁) := Fin.pos_iff_nonempty.mp hd₁
  let B_bas : Module.Basis (Fin d₁) ℂ (Cn d₁) :=
    basisOfLinearIndependentOfCardEqFinrank hB_orth.linearIndependent
      (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])
  let B : OrthonormalBasis (Fin d₁) ℂ (Cn d₁) :=
    B_bas.toOrthonormalBasis
      (by simpa [B_bas, basisOfLinearIndependentOfCardEqFinrank] using hB_orth)
  have hB_apply (p : Fin d₁) : B p = B_vec p := by
    simp only [B, B_bas, Module.Basis.coe_toOrthonormalBasis,
      coe_basisOfLinearIndependentOfCardEqFinrank]
  have hP_B (p : Fin d₁) : P (B p) = (ev p : ℂ) • B p := by
    rw [hB_apply]; dsimp only [B_vec, ev]
    cases e_idx.symm p with
    | inl i => exact hP_u i
    | inr j => exact hP_w j
  have hev_pos (p : Fin d₁) : 0 < ev p := by
    dsimp only [ev]; cases e_idx.symm p with
    | inl i => exact hlamH_pos i
    | inr j => exact hlamZ_pos j
  -- Step 7: Square root S = P^{1/2}, its inverse Sinv, and unitary U₁ : B p ↦ stdBasis d₁ p
  let S : Module.End ℂ (Cn d₁) :=
    { toFun := fun x ↦ ∑ p : Fin d₁, ((Real.sqrt (ev p) : ℝ) : ℂ) • (⟪B p, x⟫_ℂ • B p)
      map_add' := fun x y ↦ by
        simp only [inner_add_right, add_smul, smul_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        simp only [inner_smul_right, mul_smul, Finset.smul_sum, RingHom.id_apply]
        exact Finset.sum_congr rfl fun p _ ↦ smul_comm _ _ _ }
  let Sinv : Module.End ℂ (Cn d₁) :=
    { toFun := fun x ↦ ∑ p : Fin d₁, (((Real.sqrt (ev p))⁻¹ : ℝ) : ℂ) • (⟪B p, x⟫_ℂ • B p)
      map_add' := fun x y ↦ by
        simp only [inner_add_right, add_smul, smul_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        simp only [inner_smul_right, mul_smul, Finset.smul_sum, RingHom.id_apply]
        exact Finset.sum_congr rfl fun p _ ↦ smul_comm _ _ _ }
  have hS_B (p : Fin d₁) : S (B p) = ((Real.sqrt (ev p) : ℝ) : ℂ) • B p := by
    simp only [S, LinearMap.coe_mk, AddHom.coe_mk, orthonormal_iff_ite.mp B.orthonormal,
      ite_smul, one_smul, zero_smul, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
  have hSinv_B (p : Fin d₁) : Sinv (B p) = (((Real.sqrt (ev p))⁻¹ : ℝ) : ℂ) • B p := by
    simp only [Sinv, LinearMap.coe_mk, AddHom.coe_mk, orthonormal_iff_ite.mp B.orthonormal,
      ite_smul, one_smul, zero_smul, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
  have hS_mul_Sinv : S * Sinv = 1 := B.toBasis.ext fun p ↦ by
    simp only [OrthonormalBasis.coe_toBasis, mul_apply_eq_comp, one_apply_eq_self, hSinv_B,
      map_smul, hS_B, smul_smul, ← Complex.ofReal_mul,
      inv_mul_cancel₀ (Real.sqrt_pos.mpr (hev_pos p)).ne', Complex.ofReal_one, one_smul]
  have hSinv_mul_S : Sinv * S = 1 := B.toBasis.ext fun p ↦ by
    simp only [OrthonormalBasis.coe_toBasis, mul_apply_eq_comp, one_apply_eq_self, hS_B,
      map_smul, hSinv_B, smul_smul, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr (hev_pos p)).ne', Complex.ofReal_one, one_smul]
  have hS_sq : S * S = P := B.toBasis.ext fun p ↦ by
    simp only [OrthonormalBasis.coe_toBasis, mul_apply_eq_comp, hS_B, map_smul, smul_smul,
      ← Complex.ofReal_mul, Real.mul_self_sqrt (hev_pos p).le, hP_B]
  have hS_symm : S.IsSymmetric := fun x y ↦ by
    rw [← B.sum_repr' x, ← B.sum_repr' y, map_sum, map_sum, sum_inner, inner_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [inner_sum, sum_inner]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [map_smul, hS_B, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      orthonormal_iff_ite.mp B.orthonormal]
    by_cases hpq : p = q
    · subst hpq; simp only [↓reduceIte, mul_one]; ring
    · simp [hpq, Ne.symm hpq]
  -- S commutes with leftMulOp f X for all X
  have hS_comm_ad (X : Cn d₁) : S * leftMulOp f X = leftMulOp f X * S := B.toBasis.ext fun p ↦ by
    simp only [OrthonormalBasis.coe_toBasis, mul_apply_eq_comp, hS_B, map_smul]
    have hPT : P (leftMulOp f X (B p)) = (ev p : ℂ) • leftMulOp f X (B p) := by
      have hc := LinearMap.congr_fun (hP_comm_ad X) (B p)
      simpa [mul_apply_eq_comp, hP_B, map_smul] using hc
    have hcoeff (q : Fin d₁) :
        ((Real.sqrt (ev q) : ℝ) : ℂ) * ⟪B q, leftMulOp f X (B p)⟫_ℂ =
          ((Real.sqrt (ev p) : ℝ) : ℂ) * ⟪B q, leftMulOp f X (B p)⟫_ℂ := by
      by_cases heq : ev q = ev p
      · rw [heq]
      · have h1 := congrArg (⟪B q, ·⟫_ℂ) hPT
        rw [← hP_symm (B q), hP_B q, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h1
        have hzero : ⟪B q, leftMulOp f X (B p)⟫_ℂ = 0 :=
          (mul_eq_zero.mp (by linear_combination h1 :
            ((ev q : ℂ) - (ev p : ℂ)) * ⟪B q, leftMulOp f X (B p)⟫_ℂ = 0)).resolve_left
              (sub_ne_zero.mpr (Complex.ofReal_injective.ne heq))
        rw [hzero, mul_zero, mul_zero]
    change ∑ q : Fin d₁, ((Real.sqrt (ev q) : ℝ) : ℂ) • (⟪B q, leftMulOp f X (B p)⟫_ℂ • B q) = _
    simp_rw [smul_smul, hcoeff, ← smul_smul, ← Finset.smul_sum, B.sum_repr']
  -- Unitary U₁ : B p ↦ stdBasis d₁ p
  let U₁_equiv : Cn d₁ ≃ₗᵢ[ℂ] Cn d₁ := B.equiv (stdBasis d₁) (Equiv.refl (Fin d₁))
  let gU₁ : LinearMap.GeneralLinearGroup ℂ (Cn d₁) :=
    LinearMap.GeneralLinearGroup.ofLinearEquiv U₁_equiv.toLinearEquiv
  let gS : LinearMap.GeneralLinearGroup ℂ (Cn d₁) :=
    ⟨S, Sinv, hS_mul_Sinv, hSinv_mul_S⟩
  let g_mid : LinearMap.GeneralLinearGroup ℂ (Cn d₁) := gU₁ * gS
  have hgU₁_mem : gU₁ ∈ UnitarySubgroup d₁ := by
    rw [mem_unitarySubgroup_iff]
    refine LinearMap.ext fun x ↦ ext_inner_left ℂ fun y ↦ ?_
    rw [mul_apply_eq_comp, LinearMap.adjoint_inner_right, one_apply_eq_self]
    exact U₁_equiv.inner_map_map y x
  have hgU₁_smul_std : gU₁ • stdHermitianInner d₁ = stdHermitianInner d₁ := by
    ext x y
    simp only [gl_smul_hermitianInnerProduct_form_apply, stdHermitianInner_form_apply]
    exact U₁_equiv.symm.inner_map_map x y
  have hg_mid_hip : g_mid • hip = stdHermitianInner d₁ := by
    ext x y
    simp only [gl_smul_hermitianInnerProduct_form_apply, stdHermitianInner_form_apply]
    have h1 : hip.form (g_mid.toLinearEquiv.symm x) (g_mid.toLinearEquiv.symm y) =
        ⟪S (g_mid.toLinearEquiv.symm x), S (g_mid.toLinearEquiv.symm y)⟫_ℂ := by
      rw [← hP_inner, ← hS_sq, mul_apply_eq_comp, hS_symm]
    have h2 (z : Cn d₁) : S (g_mid.toLinearEquiv.symm z) = U₁_equiv.symm z := by
      change (S * (Sinv * gU₁.inv)) z = _
      rw [← mul_assoc, hS_mul_Sinv, one_mul]; rfl
    rw [h1, h2 x, h2 y, U₁_equiv.symm.inner_map_map]
  -- Step 8: Compute the three blocks of momentOp (g_mid • μ)
  let g := blockGL g_mid (1 : LinearMap.GeneralLinearGroup ℂ (Cn m))
  let f' := g_mid • f
  let Lρ' := Lρ.comp g_mid.toLinearEquiv.symm.toLinearMap
  let Rρ' := Rρ.comp g_mid.toLinearEquiv.symm.toLinearMap
  have hμ'_eq : g • extAlg f Lρ Rρ lam = extAlg f' Lρ' Rρ' lam := by
    simpa [g, f', Lρ', Rρ'] using blockGL_smul_extAlg g_mid f Lρ Rρ lam
  have hleft_f' (A : Cn d₁) :
      leftMulOp f' A = gU₁.1 * leftMulOp f (g_mid.toLinearEquiv.symm A) * gU₁.inv := by
    rw [leftMulOp_gl_smul]
    change (gU₁.1 * S) * leftMulOp f (g_mid.toLinearEquiv.symm A) * (Sinv * gU₁.inv) = _
    calc (gU₁.1 * S) * leftMulOp f (g_mid.toLinearEquiv.symm A) * (Sinv * gU₁.inv)
        = gU₁.1 * ((S * leftMulOp f (g_mid.toLinearEquiv.symm A)) * Sinv) * gU₁.inv := by
          noncomm_ring
      _ = gU₁.1 * (leftMulOp f (g_mid.toLinearEquiv.symm A) * (S * Sinv)) * gU₁.inv := by
          rw [hS_comm_ad]; noncomm_ring
      _ = gU₁.1 * leftMulOp f (g_mid.toLinearEquiv.symm A) * gU₁.inv := by
          rw [hS_mul_Sinv, mul_one]
  have hg_mid_inv_std (p : Fin d₁) :
      g_mid.toLinearEquiv.symm (stdBasis d₁ p) = (((Real.sqrt (ev p))⁻¹ : ℝ) : ℂ) • B p := by
    change Sinv (U₁_equiv.symm (stdBasis d₁ p)) = _
    have hU : U₁_equiv.symm (stdBasis d₁ p) = B p := by
      simp [U₁_equiv]
    rw [hU, hSinv_B]
  -- Skew-Hermiticity of leftMulOp f' (stdBasis d₁ p) and normality of Lρ', Rρ' on stdBasis d₁ p
  have hf'_skew (p : Fin d₁) :
      LinearMap.adjoint (leftMulOp f' (stdBasis d₁ p)) = -leftMulOp f' (stdBasis d₁ p) := by
    rw [hleft_f', ← hipAdjoint_stdHermitianInner, ← hgU₁_smul_std, hipAdjoint_gl_smul,
      hipAdjoint_stdHermitianInner, hg_mid_inv_std p, leftMulOp_smul_right]
    have hinner_skew : LinearMap.adjoint (leftMulOp f (B p)) = -leftMulOp f (B p) := by
      rw [hB_apply]; dsimp only [B_vec]
      cases e_idx.symm p with
      | inl k =>
        exact adjoint_real_linear_comb_skew (leftMulBilin f) eH (vR k).ofLp (fun i ↦ (hskew i).1)
      | inr l =>
        have h0 : leftMulOp f (w l) = 0 := LinearMap.ext fun C ↦ hz_central (w l) (hw_mem l) C
        change LinearMap.adjoint (leftMulOp f (w l)) = -leftMulOp f (w l)
        rw [h0, map_zero, neg_zero]
    rw [map_smulₛₗ, Complex.conj_ofReal, hinner_skew, smul_neg, mul_neg, neg_mul]
  have hnorm' (p : Fin d₁) :
      Lρ' (stdBasis d₁ p) * LinearMap.adjoint (Lρ' (stdBasis d₁ p)) =
        LinearMap.adjoint (Lρ' (stdBasis d₁ p)) * Lρ' (stdBasis d₁ p) ∧
      Rρ' (stdBasis d₁ p) * LinearMap.adjoint (Rρ' (stdBasis d₁ p)) =
        LinearMap.adjoint (Rρ' (stdBasis d₁ p)) * Rρ' (stdBasis d₁ p) := by
    simp only [Lρ', Rρ', LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hg_mid_inv_std p,
      map_smul]
    rw [hB_apply]; dsimp only [B_vec]
    cases e_idx.symm p with
    | inl k =>
      exact ⟨isNormal_smul (isNormal_of_skew (adjoint_real_linear_comb_skew Lρ eH (vR k).ofLp
          fun i ↦ (hskew i).2.1)) _,
        isNormal_smul (isNormal_of_skew (adjoint_real_linear_comb_skew Rρ eH (vR k).ofLp
          fun i ↦ (hskew i).2.2)) _⟩
    | inr l =>
      exact ⟨isNormal_smul (hnorm_z (w l) (hw_mem l)).1 _,
        isNormal_smul (hnorm_z (w l) (hw_mem l)).2 _⟩
  obtain ⟨_, hD_symm, _, hD_der, hmom_lam, _, hev_pos_lam, _⟩ :=
    hasCriticalType_pos_eigenvalues hcrit_lam hk0
  have hcomm' (A : Cn d₁) : critDeriv lam * Lρ' A = Lρ' A * critDeriv lam ∧
      critDeriv lam * Rρ' A = Rρ' A * critDeriv lam := hcomm (g_mid.toLinearEquiv.symm A)
  have hmom_eq : momentOp (extAlg f' Lρ' Rρ' lam) =
      (critScalar lam : ℂ) • (1 : Module.End ℂ (Cn (d₁ + m))) + blockEnd 0 (critDeriv lam) := by
    refine momentOp_eq_block_of_inner (fun A B' ↦ ?_) (fun X B' ↦ ?_) (fun X Y ↦ ?_)
    · rw [inner_momentOp_extAlg_left_left, inner_momentOp_of_skew_stdBasis hf'_skew,
        hleft_f' A, hleft_f' B',
        ← trace_hipAdjoint_mul_conj_eq (stdHermitianInner d₁) hgU₁_smul_std,
        hipAdjoint_stdHermitianInner]
      have hhip := congrArg (fun h' : HermitianInnerProduct d₁ ↦ h'.form A B') hg_mid_hip
      simp only [gl_smul_hermitianInnerProduct_form_apply, hip, genExtMetric_form_apply,
        hipAdjoint_stdHermitianInner, stdHermitianInner_form_apply] at hhip
      have hc_ne : (critScalar lam : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (critScalar_neg hcrit_lam.ne_zero).ne
      rw [← hhip]
      change -2 * LinearMap.trace ℂ (Cn d₁)
          (LinearMap.adjoint (leftMulOp f (g_mid.toLinearEquiv.symm A)) *
            leftMulOp f (g_mid.toLinearEquiv.symm B')) -
        2 * LinearMap.trace ℂ (Cn m)
          (LinearMap.adjoint (Lρ (g_mid.toLinearEquiv.symm A)) *
            Lρ (g_mid.toLinearEquiv.symm B')) -
        2 * LinearMap.trace ℂ (Cn m)
          (LinearMap.adjoint (Rρ (g_mid.toLinearEquiv.symm A)) *
            Rρ (g_mid.toLinearEquiv.symm B')) = _
      push_cast; field_simp [hc_ne]; ring
    · rw [inner_momentOp_extAlg_right_left,
        (trace_mulOp_adjoint_eq_zero_of_pos_derivation
          hD_symm hD_der hev_pos_lam (hcomm' B').1 X).1,
        (trace_mulOp_adjoint_eq_zero_of_pos_derivation
          hD_symm hD_der hev_pos_lam (hcomm' B').2 X).2]
      ring
    · rw [inner_momentOp_extAlg_right_right,
        Finset.sum_eq_zero fun i _ ↦ by rw [(hnorm' i).1, sub_self]; simp,
        Finset.sum_eq_zero fun i _ ↦ by rw [(hnorm' i).2, sub_self]; simp,
        mul_zero, add_zero, add_zero, hmom_lam, LinearMap.add_apply, LinearMap.smul_apply,
        one_apply_eq_self, inner_add_left, inner_smul_left, Complex.conj_ofReal]
  have ⟨hμ'_ne, hc'_eq, hcrit'⟩ :=
    hasCriticalType_ext_of_momentOp_eq hd₁ hcrit_lam hk0 hcomm' hmom_eq
  refine ⟨g_mid, hg_mid_hip, ?_, ?_, ?_, ?_⟩
  · change g • extAlg f Lρ Rρ lam ≠ 0; rw [hμ'_eq]; exact hμ'_ne
  · change HasCriticalType (g • extAlg f Lρ Rρ lam) _ _ _; rw [hμ'_eq]; exact hcrit'
  · change critScalar (g • extAlg f Lρ Rρ lam) = _; rw [hμ'_eq]; exact hc'_eq
  · change momentOp (g • extAlg f Lρ Rρ lam) = _; rw [hμ'_eq]; exact hmom_eq

end GeneralExtCore

/-! ### 3. Theorem 4.10 and Remark 4.10.1 -/

section GeneralExtensions

variable {d₁ m r d_h d_z : ℕ}

/-- Remark 4.10.1 for Theorem 4.10: general reductive extension of a left Leibniz
critical point $[\lambda] \in L_m$ of positive type $(k_2 < \dots < k_r; d_2, \dots, d_r)$ by a
reductive Lie algebra $\mathfrak{f} = \mathfrak{h} \oplus \mathfrak{z}$ such that
$\mu = \mathfrak{f} \ltimes_\rho \lambda$ is a left Leibniz algebra with $R_A^\mu \in
\mathrm{Der}(\mu)$ for all $A \in \mathbb{C}^{d_1}$. -/
theorem general_extension_critical_point_of_leibniz (hd₁ : 0 < d₁) {lam : AlgSpace m}
    {k : Fin r → ℤ} {d : Fin r → ℕ} (hcrit_lam : HasCriticalType lam r k d)
    (hk0 : 0 < k ⟨0, hcrit_lam.pos_r⟩)
    {f : AlgSpace d₁} (hf_lie : IsLieAlg f)
    {h z : Submodule ℂ (Cn d₁)}
    (hh_perfect : ∀ A ∈ h, A ∈ Submodule.span ℂ { C : Cn d₁ | ∃ X ∈ h, ∃ Y ∈ h, C = f X Y })
    (hz_central : ∀ Z ∈ z, ∀ A : Cn d₁, f Z A = 0)
    (hhz_disj : Disjoint h z)
    (Lρ Rρ : Cn d₁ →ₗ[ℂ] Module.End ℂ (Cn m))
    (hμ_leib : IsLeibnizAlg (extAlg f Lρ Rρ lam))
    (hR_der : ∀ A : Cn d₁,
      rightMulOp (extAlg f Lρ Rρ lam) (splitEquiv d₁ m (A, 0)) ∈
        derivationSubalgebra (extAlg f Lρ Rρ lam))
    (hcomm : ∀ A : Cn d₁, critDeriv lam * Lρ A = Lρ A * critDeriv lam ∧
      critDeriv lam * Rρ A = Rρ A * critDeriv lam)
    (hnorm_z : ∀ Z ∈ z,
      Lρ Z * LinearMap.adjoint (Lρ Z) = LinearMap.adjoint (Lρ Z) * Lρ Z ∧
      Rρ Z * LinearMap.adjoint (Rρ Z) = LinearMap.adjoint (Rρ Z) * Rρ Z)
    (hnz_z : ∀ Z ∈ z, Z ≠ 0 → Lρ Z ≠ 0 ∨ Rρ Z ≠ 0)
    (hip₁ : HermitianInnerProduct d₁)
    (b : Module.Basis (Fin d_h ⊕ Fin d_z) ℂ (Cn d₁))
    (hb_orth : ∀ i j, hip₁.form (b i) (b j) = if i = j then 1 else 0)
    (hb_h : ∀ i : Fin d_h, b (Sum.inl i) ∈ h)
    (hb_z : ∀ j : Fin d_z, b (Sum.inr j) ∈ z)
    (hskew : ∀ i : Fin d_h,
      hipAdjoint hip₁ (leftMulOp f (b (Sum.inl i))) = -leftMulOp f (b (Sum.inl i)) ∧
      LinearMap.adjoint (Lρ (b (Sum.inl i))) = -Lρ (b (Sum.inl i)) ∧
      LinearMap.adjoint (Rρ (b (Sum.inl i))) = -Rρ (b (Sum.inl i))) :
    ∃ g₁ : LinearMap.GeneralLinearGroup ℂ (Cn d₁),
      let hnz := genExtMetric_hnz_of_reductive hf_lie hh_perfect hz_central hhz_disj hnz_z
        b hb_h hb_z (fun i ↦ (hskew i).1)
      let hip := genExtMetric (critScalar_neg hcrit_lam.ne_zero) f hip₁ Lρ Rρ hnz
      let μ := extAlg f Lρ Rρ lam
      let μ' := blockGL g₁ (1 : LinearMap.GeneralLinearGroup ℂ (Cn m)) • μ
      AreIsometric μ (extMetric hip m) μ' (stdHermitianInner (d₁ + m)) ∧
      IsLeibnizAlg μ' ∧
      μ' ≠ 0 ∧ HasCriticalType μ' (r + 1) (Fin.cons 0 k) (Fin.cons d₁ d) ∧
      critScalar μ' = critScalar lam ∧
      momentOp μ' = (critScalar lam : ℂ) • (1 : Module.End ℂ (Cn (d₁ + m))) +
        blockEnd 0 (critDeriv lam) := by
  have hd_eq : d_h + d_z = d₁ := by
    have hc := Module.finrank_eq_card_basis b
    rw [finrank_euclideanSpace_fin, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hc
    exact hc.symm
  let e_idx : Fin d_h ⊕ Fin d_z ≃ Fin d₁ := finSumFinEquiv.trans (finCongr hd_eq)
  -- Construct U₀ ∈ GL(d₁, ℂ) mapping b i ↦ stdBasis d₁ (e_idx i), so U₀ • hip₁ = stdHermitianInner
  let U₀_equiv : Cn d₁ ≃ₗ[ℂ] Cn d₁ := b.equiv (stdBasis d₁).toBasis e_idx
  let U₀ : LinearMap.GeneralLinearGroup ℂ (Cn d₁) :=
    LinearMap.GeneralLinearGroup.ofLinearEquiv U₀_equiv
  have hU₀_b (i : Fin d_h ⊕ Fin d_z) : U₀.toLinearEquiv (b i) = stdBasis d₁ (e_idx i) := by
    change U₀_equiv (b i) = (stdBasis d₁).toBasis (e_idx i)
    simp [U₀_equiv]
  have hU₀_inv_std (i : Fin d_h ⊕ Fin d_z) :
      U₀.toLinearEquiv.symm (stdBasis d₁ (e_idx i)) = b i := by
    rw [← hU₀_b i, LinearEquiv.symm_apply_apply]
  have hU₀_hip₁ : U₀ • hip₁ = stdHermitianInner d₁ := by
    ext x y
    simp only [gl_smul_hermitianInnerProduct_form_apply, stdHermitianInner_form_apply]
    rw [← (stdBasis d₁).sum_repr' x, ← (stdBasis d₁).sum_repr' y,
      ← Equiv.sum_comp e_idx, ← Equiv.sum_comp e_idx]
    rw [map_sum, map_sum, map_sum, LinearMap.sum_apply, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, map_smulₛₗ, LinearMap.smul_apply, map_sum, inner_sum]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, map_smul, inner_smul_left, inner_smul_right, hU₀_inv_std i, hU₀_inv_std j,
      hb_orth i j, orthonormal_iff_ite.mp (stdBasis d₁).orthonormal]
    simp only [smul_eq_mul, EmbeddingLike.apply_eq_iff_eq]
  let f₀ := U₀ • f
  let Lρ₀ := Lρ.comp U₀.toLinearEquiv.symm.toLinearMap
  let Rρ₀ := Rρ.comp U₀.toLinearEquiv.symm.toLinearMap
  let h₀ := h.map U₀.toLinearEquiv.toLinearMap
  let z₀ := z.map U₀.toLinearEquiv.toLinearMap
  have hμ₀_eq : blockGL U₀ (1 : LinearMap.GeneralLinearGroup ℂ (Cn m)) • extAlg f Lρ Rρ lam =
      extAlg f₀ Lρ₀ Rρ₀ lam := by
    simpa [f₀, Lρ₀, Rρ₀] using blockGL_smul_extAlg U₀ f Lρ Rρ lam
  have hnz := genExtMetric_hnz_of_reductive hf_lie hh_perfect hz_central hhz_disj hnz_z
    b hb_h hb_z (fun i ↦ (hskew i).1)
  have hnz₀ : ∀ A : Cn d₁, A ≠ 0 → leftMulOp f₀ A ≠ 0 ∨ Lρ₀ A ≠ 0 ∨ Rρ₀ A ≠ 0 := by
    intro A hA
    have hA' : U₀.toLinearEquiv.symm A ≠ 0 := fun h0 ↦
      hA (U₀.toLinearEquiv.symm.injective (by simpa using h0))
    rcases hnz _ hA' with hf' | hL' | hR'
    · left; intro h0; apply hf'
      rw [leftMulOp_gl_smul] at h0
      calc leftMulOp f (U₀.toLinearEquiv.symm A)
          = (U₀.inv * U₀.1) * leftMulOp f (U₀.toLinearEquiv.symm A) * (U₀.inv * U₀.1) := by
            rw [U₀.inv_val, one_mul, mul_one]
        _ = U₀.inv * (U₀.1 * leftMulOp f (U₀.toLinearEquiv.symm A) * U₀.inv) * U₀.1 := by
            noncomm_ring
        _ = 0 := by rw [h0, mul_zero, zero_mul]
    · exact Or.inr (Or.inl hL')
    · exact Or.inr (Or.inr hR')
  have hU₀_hip : U₀ • genExtMetric (critScalar_neg hcrit_lam.ne_zero) f hip₁ Lρ Rρ hnz =
      genExtMetric (critScalar_neg hcrit_lam.ne_zero) f₀ (stdHermitianInner d₁) Lρ₀ Rρ₀ hnz₀ := by
    ext A B
    simp only [gl_smul_hermitianInnerProduct_form_apply, genExtMetric_form_apply,
      hipAdjoint_stdHermitianInner, Lρ₀, Rρ₀, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [trace_hipAdjoint_mul_conj_eq hip₁ hU₀_hip₁, ← leftMulOp_gl_smul U₀ f A,
      ← leftMulOp_gl_smul U₀ f B]
  have hh₀_perfect : ∀ A ∈ h₀,
      A ∈ Submodule.span ℂ { C : Cn d₁ | ∃ X ∈ h₀, ∃ Y ∈ h₀, C = f₀ X Y } := by
    have hspan_map : ∀ C ∈ Submodule.span ℂ { C : Cn d₁ | ∃ X ∈ h, ∃ Y ∈ h, C = f X Y },
        U₀.toLinearEquiv C ∈ Submodule.span ℂ { C : Cn d₁ | ∃ X ∈ h₀, ∃ Y ∈ h₀, C = f₀ X Y } := by
      intro C hC
      induction hC using Submodule.span_induction with
      | mem _ hC' =>
        rcases hC' with ⟨X, hX, Y, hY, rfl⟩
        refine Submodule.subset_span ⟨U₀.toLinearEquiv X, ⟨X, hX, rfl⟩,
          U₀.toLinearEquiv Y, ⟨Y, hY, rfl⟩, ?_⟩
        simp only [f₀, gl_smul_algSpace_apply, LinearEquiv.symm_apply_apply]
      | zero => simp
      | add x₁ x₂ _ _ ih₁ ih₂ => rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂
      | smul c x _ ih => rw [map_smul]; exact Submodule.smul_mem _ c ih
    rintro _ ⟨A, hA, rfl⟩
    exact hspan_map A (hh_perfect A hA)
  have hz₀_central : ∀ Z ∈ z₀, ∀ A : Cn d₁, f₀ Z A = 0 := by
    rintro _ ⟨Z, hZ, rfl⟩ A
    simp only [f₀, gl_smul_algSpace_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply]
    change U₀.toLinearEquiv (f Z (U₀.toLinearEquiv.symm A)) = 0
    rw [hz_central Z hZ, map_zero]
  have hhz₀_disj : Disjoint h₀ z₀ := by
    rw [Submodule.disjoint_def]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have hxy' : x = y := U₀.toLinearEquiv.injective hxy.symm
    subst hxy'
    have hx0 : x = 0 := (Submodule.mem_bot ℂ).mp ((Submodule.disjoint_def.mp hhz_disj) _ hx hy)
    simp [hx0]
  have hR₀_der : ∀ A : Cn d₁,
      rightMulOp (extAlg f₀ Lρ₀ Rρ₀ lam) (splitEquiv d₁ m (A, 0)) ∈
        derivationSubalgebra (extAlg f₀ Lρ₀ Rρ₀ lam) := fun A ↦ by
    let g₀ := blockGL U₀ (1 : LinearMap.GeneralLinearGroup ℂ (Cn m))
    have hconj := conj_mem_derivationSubalgebra_gl_smul g₀ (hR_der (U₀.toLinearEquiv.symm A))
    have hrm : rightMulOp (g₀ • extAlg f Lρ Rρ lam) (splitEquiv d₁ m (A, 0)) =
        g₀.1 * rightMulOp (extAlg f Lρ Rρ lam)
          (splitEquiv d₁ m (U₀.toLinearEquiv.symm A, 0)) * g₀.inv := by
      rw [rightMulOp_gl_smul, blockGL_symm_apply]; rfl
    rw [← hrm, hμ₀_eq] at hconj
    exact hconj
  have hskew₀ : ∀ i : Fin d_h,
      LinearMap.adjoint (leftMulOp f₀ (stdBasis d₁ (e_idx (Sum.inl i)))) =
        -leftMulOp f₀ (stdBasis d₁ (e_idx (Sum.inl i))) ∧
      LinearMap.adjoint (Lρ₀ (stdBasis d₁ (e_idx (Sum.inl i)))) =
        -Lρ₀ (stdBasis d₁ (e_idx (Sum.inl i))) ∧
      LinearMap.adjoint (Rρ₀ (stdBasis d₁ (e_idx (Sum.inl i)))) =
        -Rρ₀ (stdBasis d₁ (e_idx (Sum.inl i))) := fun i ↦ by
    refine ⟨?_, ?_, ?_⟩
    · rw [leftMulOp_gl_smul, hU₀_inv_std, ← hipAdjoint_stdHermitianInner, ← hU₀_hip₁,
        hipAdjoint_gl_smul, (hskew i).1, mul_neg, neg_mul]
    · simp only [Lρ₀, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hU₀_inv_std]
      exact (hskew i).2.1
    · simp only [Rρ₀, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hU₀_inv_std]
      exact (hskew i).2.2
  obtain ⟨g_mid, hg_mid_hip, hμ'_ne, hcrit', hc'_eq, hmom'⟩ :=
    general_extension_std_metric_core hd₁ hcrit_lam hk0 (hf_lie.gl_smul U₀)
      hh₀_perfect hz₀_central hhz₀_disj
      (hμ₀_eq ▸ hμ_leib.gl_smul (blockGL U₀ 1)) hR₀_der
      (fun A ↦ hcomm (U₀.toLinearEquiv.symm A))
      (by
        rintro _ ⟨Z, hZ, rfl⟩
        simp only [Lρ₀, Rρ₀, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          LinearEquiv.symm_apply_apply]
        exact hnorm_z Z hZ)
      hnz₀ e_idx
      (fun i ↦ ⟨b (Sum.inl i), hb_h i, hU₀_b (Sum.inl i)⟩)
      (fun j ↦ ⟨b (Sum.inr j), hb_z j, hU₀_b (Sum.inr j)⟩)
      hskew₀
  let g₁ := g_mid * U₀
  have hg₁_hip : g₁ • genExtMetric (critScalar_neg hcrit_lam.ne_zero) f hip₁ Lρ Rρ hnz =
      stdHermitianInner d₁ := by
    rw [mul_smul, hU₀_hip, hg_mid_hip]
  have hblock_eq : blockGL g₁ (1 : LinearMap.GeneralLinearGroup ℂ (Cn m)) • extAlg f Lρ Rρ lam =
      blockGL g_mid (1 : LinearMap.GeneralLinearGroup ℂ (Cn m)) • extAlg f₀ Lρ₀ Rρ₀ lam := by
    calc blockGL (g_mid * U₀) (1 * 1 : LinearMap.GeneralLinearGroup ℂ (Cn m)) • extAlg f Lρ Rρ lam
        = (blockGL g_mid 1 * blockGL U₀ 1) • extAlg f Lρ Rρ lam := by rw [blockGL_mul]
      _ = blockGL g_mid 1 • extAlg f₀ Lρ₀ Rρ₀ lam := by rw [mul_smul, hμ₀_eq]
  refine ⟨g₁, areIsometric_extMetric_blockGL hg₁_hip _, hμ_leib.gl_smul _, ?_, ?_, ?_, ?_⟩
  · rw [hblock_eq]; exact hμ'_ne
  · rw [hblock_eq]; exact hcrit'
  · rw [hblock_eq]; exact hc'_eq
  · rw [hblock_eq]; exact hmom'

/-- Theorem 4.10 (General extension): extending a symmetric Leibniz critical
point $[\lambda] \in S_m$ of positive type $(k_2 < \dots < k_r; d_2, \dots, d_r)$ by a reductive
Lie algebra $\mathfrak{f} = \mathfrak{h} \oplus \mathfrak{z}$ of dimension $d_1$ yields a
symmetric Leibniz critical point $[\mu] \in S_{d_1 + m}$ of type
$(0 < k_2 < \dots < k_r; d_1, d_2, \dots, d_r)$. -/
theorem general_extension_critical_point (hd₁ : 0 < d₁) {lam : AlgSpace m}
    {k : Fin r → ℤ} {d : Fin r → ℕ} (hcrit_lam : HasCriticalType lam r k d)
    (hk0 : 0 < k ⟨0, hcrit_lam.pos_r⟩)
    {f : AlgSpace d₁} (hf_lie : IsLieAlg f)
    {h z : Submodule ℂ (Cn d₁)}
    (hh_perfect : ∀ A ∈ h, A ∈ Submodule.span ℂ { C : Cn d₁ | ∃ X ∈ h, ∃ Y ∈ h, C = f X Y })
    (hz_central : ∀ Z ∈ z, ∀ A : Cn d₁, f Z A = 0)
    (hhz_disj : Disjoint h z)
    (Lρ Rρ : Cn d₁ →ₗ[ℂ] Module.End ℂ (Cn m))
    (hμ_sym : IsSymLeibnizAlg (extAlg f Lρ Rρ lam))
    (hcomm : ∀ A : Cn d₁, critDeriv lam * Lρ A = Lρ A * critDeriv lam ∧
      critDeriv lam * Rρ A = Rρ A * critDeriv lam)
    (hnorm_z : ∀ Z ∈ z,
      Lρ Z * LinearMap.adjoint (Lρ Z) = LinearMap.adjoint (Lρ Z) * Lρ Z ∧
      Rρ Z * LinearMap.adjoint (Rρ Z) = LinearMap.adjoint (Rρ Z) * Rρ Z)
    (hnz_z : ∀ Z ∈ z, Z ≠ 0 → Lρ Z ≠ 0 ∨ Rρ Z ≠ 0)
    (hip₁ : HermitianInnerProduct d₁)
    (b : Module.Basis (Fin d_h ⊕ Fin d_z) ℂ (Cn d₁))
    (hb_orth : ∀ i j, hip₁.form (b i) (b j) = if i = j then 1 else 0)
    (hb_h : ∀ i : Fin d_h, b (Sum.inl i) ∈ h)
    (hb_z : ∀ j : Fin d_z, b (Sum.inr j) ∈ z)
    (hskew : ∀ i : Fin d_h,
      hipAdjoint hip₁ (leftMulOp f (b (Sum.inl i))) = -leftMulOp f (b (Sum.inl i)) ∧
      LinearMap.adjoint (Lρ (b (Sum.inl i))) = -Lρ (b (Sum.inl i)) ∧
      LinearMap.adjoint (Rρ (b (Sum.inl i))) = -Rρ (b (Sum.inl i))) :
    ∃ g₁ : LinearMap.GeneralLinearGroup ℂ (Cn d₁),
      let hnz := genExtMetric_hnz_of_reductive hf_lie hh_perfect hz_central hhz_disj hnz_z
        b hb_h hb_z (fun i ↦ (hskew i).1)
      let hip := genExtMetric (critScalar_neg hcrit_lam.ne_zero) f hip₁ Lρ Rρ hnz
      let μ := extAlg f Lρ Rρ lam
      let μ' := blockGL g₁ (1 : LinearMap.GeneralLinearGroup ℂ (Cn m)) • μ
      AreIsometric μ (extMetric hip m) μ' (stdHermitianInner (d₁ + m)) ∧
      IsSymLeibnizAlg μ' ∧
      μ' ≠ 0 ∧ HasCriticalType μ' (r + 1) (Fin.cons 0 k) (Fin.cons d₁ d) ∧
      critScalar μ' = critScalar lam ∧
      momentOp μ' = (critScalar lam : ℂ) • (1 : Module.End ℂ (Cn (d₁ + m))) +
        blockEnd 0 (critDeriv lam) := by
  obtain ⟨g₁, hiso, _, hne, hcrit, hc, hmom⟩ :=
    general_extension_critical_point_of_leibniz hd₁ hcrit_lam hk0 hf_lie hh_perfect hz_central
      hhz_disj Lρ Rρ hμ_sym.isLeibnizAlg
      (fun A ↦ rightMulOp_mem_derivationSubalgebra_of_isSymLeibnizAlg hμ_sym _)
      hcomm hnorm_z hnz_z hip₁ b hb_orth hb_h hb_z hskew
  exact ⟨g₁, hiso, hμ_sym.gl_smul _, hne, hcrit, hc, hmom⟩

end GeneralExtensions

/-! ### 4. Concrete $\mathfrak{sl}_2(\mathbb{C}) \oplus \mu_{sy,2}$ Non-Vacuity Witness -/

section ConcreteWitness

/-- The complexified cross-product Lie algebra $\mathfrak{so}(3, \mathbb{C}) \cong
\mathfrak{sl}_2(\mathbb{C})$ on $\mathbb{C}^3$ with cyclic bracket
$[e_0, e_1] = e_2$, $[e_1, e_2] = e_0$, $[e_2, e_0] = e_1$. -/
def sl2CrossAlg : AlgSpace 3 where
  toBilin :=
    LinearMap.mk₂ ℂ
      (fun x y ↦ WithLp.toLp 2 ![
        x.ofLp 1 * y.ofLp 2 - x.ofLp 2 * y.ofLp 1,
        x.ofLp 2 * y.ofLp 0 - x.ofLp 0 * y.ofLp 2,
        x.ofLp 0 * y.ofLp 1 - x.ofLp 1 * y.ofLp 0])
      (fun x₁ x₂ y ↦ by ext i; fin_cases i <;> simp <;> ring)
      (fun c x y ↦ by ext i; fin_cases i <;> simp <;> ring)
      (fun x y₁ y₂ ↦ by ext i; fin_cases i <;> simp <;> ring)
      (fun c x y ↦ by ext i; fin_cases i <;> simp <;> ring)

@[simp]
theorem sl2CrossAlg_apply_ofLp (x y : Cn 3) :
    (sl2CrossAlg x y).ofLp 0 = x.ofLp 1 * y.ofLp 2 - x.ofLp 2 * y.ofLp 1 ∧
    (sl2CrossAlg x y).ofLp 1 = x.ofLp 2 * y.ofLp 0 - x.ofLp 0 * y.ofLp 2 ∧
    (sl2CrossAlg x y).ofLp 2 = x.ofLp 0 * y.ofLp 1 - x.ofLp 1 * y.ofLp 0 := by
  exact ⟨rfl, rfl, rfl⟩

theorem sl2CrossAlg_stdBasis :
    sl2CrossAlg (stdBasis 3 0) (stdBasis 3 1) = stdBasis 3 2 ∧
    sl2CrossAlg (stdBasis 3 1) (stdBasis 3 2) = stdBasis 3 0 ∧
    sl2CrossAlg (stdBasis 3 2) (stdBasis 3 0) = stdBasis 3 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> (ext i; fin_cases i <;> simp [sl2CrossAlg, stdBasis_ofLp])

theorem isLieAlg_sl2CrossAlg : IsLieAlg sl2CrossAlg := by
  rw [isLieAlg_iff]
  refine ⟨fun x ↦ ?_, fun x y z ↦ ?_⟩
  · ext i; fin_cases i <;> simp [sl2CrossAlg] <;> ring
  · ext i; fin_cases i <;> simp [sl2CrossAlg] <;> ring

theorem adjoint_leftMulOp_sl2CrossAlg_stdBasis (i : Fin 3) :
    LinearMap.adjoint (leftMulOp sl2CrossAlg (stdBasis 3 i)) =
      -leftMulOp sl2CrossAlg (stdBasis 3 i) := by
  refine LinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_
  rw [LinearMap.adjoint_inner_right, LinearMap.neg_apply, inner_neg_right, leftMulOp_apply,
    leftMulOp_apply, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
  fin_cases i <;> simp [sl2CrossAlg, stdBasis_ofLp]

/-- The 2-dimensional non-Lie symmetric Leibniz algebra $\mu_{sy,2}$ (`[e_0, e_0] = e_1`) has
critical type $(1 < 2; 1, 1)$ and critical scalar $-10$. -/
theorem hasCriticalType_and_critScalar_muSymNonLie_two :
    HasCriticalType (muSymNonLie 2 (by omega)) 2 ![1, 2] ![1, 1] ∧
      critScalar (muSymNonLie 2 (by omega)) = -10 := by
  let lam := muSymNonLie 2 (by omega)
  let D : Module.End ℂ (Cn 2) :=
    { toFun := fun v ↦ WithLp.toLp 2 ![6 * v.ofLp 0, 12 * v.ofLp 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp <;> ring }
  have hD_std (i : Fin 2) :
      D (stdBasis 2 i) = if i = 0 then (6 : ℂ) • stdBasis 2 0 else (12 : ℂ) • stdBasis 2 1 := by
    fin_cases i <;> (ext j; fin_cases j <;> simp [D, stdBasis_ofLp])
  have hD_der : D ∈ derivationSubalgebra lam := by
    rw [mem_derivationSubalgebra_iff, isAlgDerivation_def]
    intro x y
    ext i
    fin_cases i <;> simp [D, lam, muSymNonLie_apply, stdBasis_ofLp]; ring
  have hmom : momentOp lam = ((-10 : ℝ) : ℂ) • (1 : Module.End ℂ (Cn 2)) + D := by
    refine (stdBasis 2).toBasis.ext fun i ↦ ?_
    simp only [OrthonormalBasis.coe_toBasis, LinearMap.add_apply, LinearMap.smul_apply,
      one_apply_eq_self, hD_std]
    fin_cases i
    · have hm := momentOp_muSymNonLie_stdBasis 2 (by omega) 0
      simp only [Fin.zero_eta, ↓reduceIte] at hm ⊢
      rw [hm, Complex.ofReal_neg, Complex.ofReal_ofNat, ← add_smul]; norm_num
    · have hm := momentOp_muSymNonLie_stdBasis 2 (by omega) 1
      simp only [Fin.mk_one, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte] at hm ⊢
      rw [hm, Complex.ofReal_neg, Complex.ofReal_ofNat, ← add_smul]; norm_num
  have hne : lam ≠ 0 := muSymNonLie_ne_zero 2 (by omega)
  have hc_eq : critScalar lam = -10 :=
    (criticalPoint_decomposition_eq hne hD_der hmom).2.1.symm
  refine ⟨?_, hc_eq⟩
  rw [hasCriticalType_def]
  refine ⟨hne, by norm_num, fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all,
    fun i ↦ by fin_cases i <;> norm_num, by rw [Fin.sum_univ_two]; norm_num, Or.inr (by decide),
    (1 / 6 : ℝ), D, by norm_num, hD_der, hc_eq ▸ hmom, fun i ↦ ?_⟩
  have hscale (v : Cn 2) : (((1 / 6 : ℝ) : ℂ) • D) v =
      WithLp.toLp 2 ![v.ofLp 0, 2 * v.ofLp 1] := by
    ext j; fin_cases j <;> simp [D]; ring
  fin_cases i
  · have h1 : (((![1, 2] : Fin 2 → ℤ) ⟨0, by omega⟩ : ℤ) : ℂ) = 1 := by simp
    dsimp only
    rw [congrArg (fun α : ℂ ↦ Module.finrank ℂ
      (Module.End.eigenspace (((1 / 6 : ℝ) : ℂ) • D) α)) h1]
    have heig : Module.End.eigenspace (((1 / 6 : ℝ) : ℂ) • D) 1 =
        Submodule.span ℂ {stdBasis 2 0} := by
      ext v
      rw [Module.End.mem_eigenspace_iff, Submodule.mem_span_singleton]
      constructor
      · intro hv
        refine ⟨v.ofLp 0, ?_⟩
        have h1' := congrArg (fun w : Cn 2 ↦ w.ofLp 1) hv
        rw [hscale] at h1'
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero, one_smul] at h1'
        have hv1 : v.ofLp 1 = 0 := by linear_combination h1'
        ext j; fin_cases j <;> simp [stdBasis_ofLp, hv1]
      · rintro ⟨c, rfl⟩
        rw [map_smul, hscale]
        ext j; fin_cases j <;> simp [stdBasis_ofLp]
    rw [heig, finrank_span_singleton ((stdBasis 2).orthonormal.ne_zero 0)]; rfl
  · have h2 : (((![1, 2] : Fin 2 → ℤ) ⟨1, by omega⟩ : ℤ) : ℂ) = 2 := by simp
    dsimp only
    rw [congrArg (fun α : ℂ ↦ Module.finrank ℂ
      (Module.End.eigenspace (((1 / 6 : ℝ) : ℂ) • D) α)) h2]
    have heig : Module.End.eigenspace (((1 / 6 : ℝ) : ℂ) • D) 2 =
        Submodule.span ℂ {stdBasis 2 1} := by
      ext v
      rw [Module.End.mem_eigenspace_iff, Submodule.mem_span_singleton]
      constructor
      · intro hv
        refine ⟨v.ofLp 1, ?_⟩
        have h0' := congrArg (fun w : Cn 2 ↦ w.ofLp 0) hv
        rw [hscale] at h0'
        simp only [Matrix.cons_val_zero, PiLp.smul_apply, smul_eq_mul] at h0'
        have hv0 : v.ofLp 0 = 0 := by linear_combination -h0'
        ext j; fin_cases j <;> simp [stdBasis_ofLp, hv0]
      · rintro ⟨c, rfl⟩
        rw [map_smul, hscale]
        ext j; fin_cases j <;> simp [stdBasis_ofLp]; ring
    rw [heig, finrank_span_singleton ((stdBasis 2).orthonormal.ne_zero 1)]; rfl

/-- Concrete non-vacuity witness for Theorem 4.10 (`general_extension_critical_point`):
the 5-dimensional direct sum $\mathfrak{sl}_2(\mathbb{C}) \oplus \mu_{sy,2}$ yields a non-solvable,
non-Lie symmetric Leibniz critical point of type $(0 < 1 < 2; 3, 1, 1)$ and critical scalar $-10$.
-/
theorem general_extension_sl2_witness :
    ∃ (μ' : AlgSpace (3 + 2)),
      IsSymLeibnizAlg μ' ∧
      ¬ IsLieAlg μ' ∧
      (∀ (hL : IsLeibnizAlg μ'),
        let _ := BracketAlg.toLeftLeibnizRing hL
        let _ := BracketAlg.toLeftLeibnizAlgebra hL
        ¬ IsSolvableLeibniz ℂ (BracketAlg μ')) ∧
      HasCriticalType μ' 3 (Fin.cons 0 ![1, 2]) (Fin.cons 3 ![1, 1]) ∧
      critScalar μ' = -10 := by
  let lam := muSymNonLie 2 (by omega)
  have hcrit_lam : HasCriticalType lam 2 ![1, 2] ![1, 1] :=
    hasCriticalType_and_critScalar_muSymNonLie_two.1
  have hc_lam : critScalar lam = -10 := hasCriticalType_and_critScalar_muSymNonLie_two.2
  let μ := extAlg sl2CrossAlg (0 : Cn 3 →ₗ[ℂ] Module.End ℂ (Cn 2)) 0 lam
  have hμ_sym : IsSymLeibnizAlg μ := by
    rw [isSymLeibnizAlg_iff]
    constructor
    · intro u v w
      obtain ⟨⟨A, X⟩, rfl⟩ := (splitEquiv 3 2).surjective u
      obtain ⟨⟨B, Y⟩, rfl⟩ := (splitEquiv 3 2).surjective v
      obtain ⟨⟨C, Z⟩, rfl⟩ := (splitEquiv 3 2).surjective w
      simp only [μ, extAlg_apply, LinearMap.zero_apply, zero_add]
      rw [← (splitEquiv 3 2).map_add]; congr 1
      exact Prod.ext (isLieAlg_sl2CrossAlg.isLeibnizAlg.left_leibniz A B C)
        ((isSymLeibnizAlg_muSymNonLie 2 (by omega)).isLeibnizAlg.left_leibniz X Y Z)
    · intro u v w
      obtain ⟨⟨A, X⟩, rfl⟩ := (splitEquiv 3 2).surjective u
      obtain ⟨⟨B, Y⟩, rfl⟩ := (splitEquiv 3 2).surjective v
      obtain ⟨⟨C, Z⟩, rfl⟩ := (splitEquiv 3 2).surjective w
      simp only [μ, extAlg_apply, LinearMap.zero_apply, zero_add]
      rw [← (splitEquiv 3 2).map_add]; congr 1
      exact Prod.ext (isLieAlg_sl2CrossAlg.isSymLeibnizAlg.right_leibniz A B C)
        ((isSymLeibnizAlg_muSymNonLie 2 (by omega)).right_leibniz X Y Z)
  have hh_perf : ∀ A ∈ (⊤ : Submodule ℂ (Cn 3)),
      A ∈ Submodule.span ℂ { C : Cn 3 | ∃ X ∈ (⊤ : Submodule ℂ (Cn 3)),
        ∃ Y ∈ (⊤ : Submodule ℂ (Cn 3)), C = sl2CrossAlg X Y } := by
    intro A _
    rw [← (stdBasis 3).sum_repr' A, Fin.sum_univ_three]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨stdBasis 3 1, trivial, stdBasis 3 2, trivial, sl2CrossAlg_stdBasis.2.1.symm⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨stdBasis 3 2, trivial, stdBasis 3 0, trivial, sl2CrossAlg_stdBasis.2.2.symm⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨stdBasis 3 0, trivial, stdBasis 3 1, trivial, sl2CrossAlg_stdBasis.1.symm⟩)
  let e30 : Fin 3 ⊕ Fin 0 ≃ Fin 3 := Equiv.sumEmpty (Fin 3) (Fin 0)
  let b : Module.Basis (Fin 3 ⊕ Fin 0) ℂ (Cn 3) := (stdBasis 3).toBasis.reindex e30.symm
  have hb_inl (i : Fin 3) : b (Sum.inl i) = stdBasis 3 i := by simp [b, e30]
  have hb_orth (i j : Fin 3 ⊕ Fin 0) :
      (stdHermitianInner 3).form (b i) (b j) = if i = j then 1 else 0 := by
    cases i with
    | inl i' =>
      cases j with
      | inl j' =>
        simp only [stdHermitianInner_form_apply, hb_inl,
          orthonormal_iff_ite.mp (stdBasis 3).orthonormal, Sum.inl.injEq]
      | inr j' => exact Fin.elim0 j'
    | inr i' => exact Fin.elim0 i'
  obtain ⟨g₁, _, hsym', _, hcrit', hc', _⟩ :=
    general_extension_critical_point (by omega : 0 < 3) hcrit_lam (by simp)
      isLieAlg_sl2CrossAlg hh_perf (fun Z hZ _ ↦ by rw [(Submodule.mem_bot ℂ).mp hZ]; simp)
      disjoint_bot_right 0 0 hμ_sym
      (fun _ ↦ ⟨by simp, by simp⟩) (fun _ _ ↦ ⟨by simp, by simp⟩)
      (fun Z hZ hne ↦ absurd ((Submodule.mem_bot ℂ).mp hZ) hne)
      (stdHermitianInner 3) b hb_orth (fun _ ↦ trivial) (fun j ↦ Fin.elim0 j)
      (fun i ↦ by
        rw [hb_inl, hipAdjoint_stdHermitianInner]
        exact ⟨adjoint_leftMulOp_sl2CrossAlg_stdBasis i, by simp, by simp⟩)
  let g := blockGL g₁ (1 : LinearMap.GeneralLinearGroup ℂ (Cn 2))
  refine ⟨g • μ, hsym', ?_, ?_, hcrit', hc'.trans hc_lam⟩
  · intro hlie
    have h0 := hlie.mul_self (splitEquiv 3 2 (0, stdBasis 2 0))
    have h1 := congrArg (fun w ↦ ((splitEquiv 3 2).symm w).2) h0
    have h1_id (v : Cn 2) :
        (1 : LinearMap.GeneralLinearGroup ℂ (Cn 2)).toLinearEquiv v = v := rfl
    have h1_symm (v : Cn 2) :
        (1 : LinearMap.GeneralLinearGroup ℂ (Cn 2)).toLinearEquiv.symm v = v := rfl
    simp only [gl_smul_algSpace_apply, g, blockGL_symm_apply, map_zero, h1_symm,
      μ, extAlg_apply, LinearMap.zero_apply, zero_add, blockGL_apply, h1_id,
      LinearEquiv.symm_apply_apply] at h1
    change muSymNonLie 2 (by omega) (stdBasis 2 0) (stdBasis 2 0) = 0 at h1
    rw [muSymNonLie_stdBasis] at h1
    simp only [Fin.zero_eta, and_self, ↓reduceIte] at h1
    exact (stdBasis 2).toBasis.ne_zero 1 h1
  · intro hL
    let _instLLR := BracketAlg.toLeftLeibnizRing hL
    let _instLLA := BracketAlg.toLeftLeibnizAlgebra hL
    dsimp only
    rintro ⟨t, ht⟩
    have hmem : ∀ s : ℕ, ∀ A : Cn 3,
        (⟨splitEquiv 3 2 (g₁.toLinearEquiv A, 0)⟩ : BracketAlg (g • μ)) ∈
          leibnizDerivedSeries ℂ (BracketAlg (g • μ)) s := by
      intro s
      induction s with
      | zero => intro A; rw [leibnizDerivedSeries_zero]; exact Submodule.mem_top
      | succ s ih =>
        intro A
        rw [leibnizDerivedSeries_succ]
        have hstep (X Y : Cn 3) :
            (⟨splitEquiv 3 2 (g₁.toLinearEquiv (sl2CrossAlg X Y), 0)⟩ : BracketAlg (g • μ)) ∈
              leibnizProduct ℂ (leibnizDerivedSeries ℂ (BracketAlg (g • μ)) s)
                (leibnizDerivedSeries ℂ (BracketAlg (g • μ)) s) := by
          have hbr : ⁅(⟨splitEquiv 3 2 (g₁.toLinearEquiv X, 0)⟩ : BracketAlg (g • μ)),
              (⟨splitEquiv 3 2 (g₁.toLinearEquiv Y, 0)⟩ : BracketAlg (g • μ))⁆ =
              (⟨splitEquiv 3 2 (g₁.toLinearEquiv (sl2CrossAlg X Y), 0)⟩ : BracketAlg (g • μ)) := by
            apply BracketAlg.ext
            change (g • μ) (splitEquiv 3 2 (g₁.toLinearEquiv X, 0))
              (splitEquiv 3 2 (g₁.toLinearEquiv Y, 0)) = _
            rw [gl_smul_algSpace_apply]
            have h1_symm : (1 : LinearMap.GeneralLinearGroup ℂ (Cn 2)).toLinearEquiv.symm 0 = 0 :=
              map_zero _
            have h1_id : (1 : LinearMap.GeneralLinearGroup ℂ (Cn 2)).toLinearEquiv 0 = 0 :=
              map_zero _
            simp only [g, μ, blockGL_symm_apply, h1_symm, LinearEquiv.symm_apply_apply,
              extAlg_apply, LinearMap.zero_apply, zero_add, AlgSpace.map_zero_left,
              blockGL_apply, h1_id]
          rw [← hbr]
          exact lie_mem_leibnizProduct (ih X) (ih Y)
        have hspan_mem : ∀ C ∈ Submodule.span ℂ { C : Cn 3 | ∃ X ∈ (⊤ : Submodule ℂ (Cn 3)),
            ∃ Y ∈ (⊤ : Submodule ℂ (Cn 3)), C = sl2CrossAlg X Y },
            (⟨splitEquiv 3 2 (g₁.toLinearEquiv C, 0)⟩ : BracketAlg (g • μ)) ∈
              leibnizProduct ℂ (leibnizDerivedSeries ℂ (BracketAlg (g • μ)) s)
                (leibnizDerivedSeries ℂ (BracketAlg (g • μ)) s) := by
          intro C hC
          induction hC using Submodule.span_induction with
          | mem _ hC' => rcases hC' with ⟨X, _, Y, _, rfl⟩; exact hstep X Y
          | zero =>
            have h0 : (⟨splitEquiv 3 2 (g₁.toLinearEquiv 0, 0)⟩ : BracketAlg (g • μ)) = 0 := by
              apply BracketAlg.ext; simp
            rw [h0]; exact Submodule.zero_mem _
          | add x₁ x₂ _ _ ih₁ ih₂ =>
            have hadd : (⟨splitEquiv 3 2 (g₁.toLinearEquiv (x₁ + x₂), 0)⟩ : BracketAlg (g • μ)) =
                ⟨splitEquiv 3 2 (g₁.toLinearEquiv x₁, 0)⟩ +
                ⟨splitEquiv 3 2 (g₁.toLinearEquiv x₂, 0)⟩ := by
              apply BracketAlg.ext
              change splitEquiv 3 2 (g₁.toLinearEquiv (x₁ + x₂), 0) =
                splitEquiv 3 2 (g₁.toLinearEquiv x₁, 0) + splitEquiv 3 2 (g₁.toLinearEquiv x₂, 0)
              rw [← map_add]; simp
            rw [hadd]; exact Submodule.add_mem _ ih₁ ih₂
          | smul c x _ ihx =>
            have hsmul : (⟨splitEquiv 3 2 (g₁.toLinearEquiv (c • x), 0)⟩ : BracketAlg (g • μ)) =
                c • ⟨splitEquiv 3 2 (g₁.toLinearEquiv x, 0)⟩ := by
              apply BracketAlg.ext
              change splitEquiv 3 2 (g₁.toLinearEquiv (c • x), 0) =
                c • splitEquiv 3 2 (g₁.toLinearEquiv x, 0)
              rw [← map_smul]; simp
            rw [hsmul]; exact Submodule.smul_mem _ c ihx
        exact hspan_mem A (hh_perf A trivial)
    have h0 := (Submodule.mem_bot ℂ).mp (ht ▸ hmem t (stdBasis 3 0))
    have hv := congrArg (fun u : BracketAlg (g • μ) ↦ ((splitEquiv 3 2).symm u.val).1) h0
    simp only [LinearEquiv.symm_apply_apply] at hv
    exact (stdBasis 3).toBasis.ne_zero 0 (g₁.toLinearEquiv.injective (by simpa using hv))

end ConcreteWitness

end

end Papers.arxiv_2301_13203
