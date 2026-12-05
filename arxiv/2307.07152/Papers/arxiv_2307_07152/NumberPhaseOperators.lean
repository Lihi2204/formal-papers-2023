module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yi C. Huang,
"Minimum number-phase uncertainty states via weighted Bergman spaces",
arXiv:2307.07152 (v1), https://arxiv.org/abs/2307.07152.
Original paper copyright (c) 2023 Yi C. Huang, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Analysis.UnboundedOperator.Multiplication

/-!
# Number-Phase Operators and Minimum Uncertainty States on Hilbert Spaces

Hilbert-space theory of the quantum-mechanical number operator $N$, the Dirac–Susskind–Glogower
exponential phase operator $\Phi$ and its isometric adjoint $\Phi^*$, their commutation relations,
and the complete classification of minimum number-phase uncertainty states relative to an arbitrary
orthonormal basis $(|n\rangle)_{n \in \mathbb{N}}$ of a complex Hilbert space $\mathcal{H}$.

Given `b : HilbertBasis ℕ ℂ H`:
1. `bra ψ` realizes Dirac's continuous linear functional $\langle \psi | : \varphi \mapsto
   \langle \psi, \varphi \rangle$.
2. `numberOp b` realizes the unbounded self-adjoint number operator
   $N = \sum_{n=0}^\infty n |n\rangle\langle n|$ on its maximal domain
   $\mathcal{D}(N) = \{f \in \mathcal{H} \mid \sum_{n=0}^\infty n^2 |\langle b_n, f\rangle|^2 <
   \infty\}$ by unitary conjugation of `MeasureTheory.lpDiagonalOp (fun n : ℕ ↦ (n : ℂ))`.
3. `phaseOp b` realizes the bounded backward-shift exponential phase operator
   $\Phi = \sum_{n=0}^\infty |n\rangle\langle n+1|$, whose Hilbert-space adjoint
   `(phaseOp b).adjoint` is the isometric forward shift
   $\Phi^* = \sum_{n=0}^\infty |n+1\rangle\langle n|$ satisfying $\Phi \Phi^* = I$ and
   $\langle 0 | \Phi^* = 0$.
4. Both $\Phi$ and $\Phi^*$ preserve $\mathcal{D}(N)$ and satisfy the commutation relations
   $[\Phi, N] = \Phi$, $[N, \Phi^*] = \Phi^*$, and $N (\Phi^*)^k f = (\Phi^*)^k (N f + k f)$.
5. For any operator $A$ and state $f$, expectations $\langle A \rangle_f = \langle f, A f \rangle$
   and variances $(\Delta_f A)^2 = \langle (A - \langle A \rangle_f)(A - \langle A \rangle_f)^*
   \rangle_f = \|(A^* - \overline{\langle A \rangle_f}) f\|^2$ satisfy the Cauchy–Schwarz
   number-phase uncertainty inequality, and the unit-norm minimum uncertainty states are classified
   bijectively as the normalized shifted coherent states
   $f = c (\Phi^*)^k \sum_{n=0}^\infty \frac{w^n}{n!} |n\rangle$ ($w \in \mathbb{C}$,
   $k \in \mathbb{N}$), satisfying the consistency identity
   $\langle N \rangle_f - w \overline{\langle \Phi \rangle_f} = k$.

## Main declarations

* `Papers.arxiv_2307_07152.bra`: Dirac bra functional $\langle \psi | \in \mathcal{H}^*$.
* `Papers.arxiv_2307_07152.numberOp`, `Papers.arxiv_2307_07152.isSelfAdjoint_numberOp`,
  `Papers.arxiv_2307_07152.isClosed_numberOp`, `Papers.arxiv_2307_07152.dense_numberOp_domain`,
  `Papers.arxiv_2307_07152.mem_numberOp_domain_iff`, `Papers.arxiv_2307_07152.hasSum_numberOp`,
  `Papers.arxiv_2307_07152.inner_numberOp_self_eq_tsum`: self-adjoint unbounded number operator
  $N$ and its norm-convergent spectral expansion.
* `Papers.arxiv_2307_07152.phaseOp`, `Papers.arxiv_2307_07152.hasSum_phaseOp`,
  `Papers.arxiv_2307_07152.hasSum_phaseOp_adjoint`,
  `Papers.arxiv_2307_07152.isometry_phaseOp_adjoint`,
  `Papers.arxiv_2307_07152.phaseOp_comp_adjoint`,
  `Papers.arxiv_2307_07152.bra_zero_comp_phaseOp_adjoint`: exponential phase operator $\Phi$ and
  its isometric adjoint $\Phi^*$.
* `Papers.arxiv_2307_07152.phaseOp_mem_numberOp_domain`,
  `Papers.arxiv_2307_07152.phaseOp_adjoint_mem_numberOp_domain`,
  `Papers.arxiv_2307_07152.phaseOp_numberOp_comm`,
  `Papers.arxiv_2307_07152.numberOp_phaseOp_adjoint_comm`,
  `Papers.arxiv_2307_07152.numberOp_phaseOp_adjoint_pow`: $\mathcal{D}(N)$-invariance and
  number-phase commutation identities.
* `Papers.arxiv_2307_07152.expectationBounded`, `Papers.arxiv_2307_07152.varianceBounded`,
  `Papers.arxiv_2307_07152.expectationUnbounded`, `Papers.arxiv_2307_07152.varianceUnbounded`,
  `Papers.arxiv_2307_07152.varianceBounded_phaseOp_pos`,
  `Papers.arxiv_2307_07152.uncertainty_numberOp_phaseOp_ge`: expectations, variances, strict
  positivity of $(\Delta_f \Phi)^2$ on unit vectors, and the number-phase uncertainty inequality.
* `Papers.arxiv_2307_07152.IsMinUncertaintyState`,
  `Papers.arxiv_2307_07152.isMinUncertaintyState_iff_exists_smul`,
  `Papers.arxiv_2307_07152.isMinUncertaintyState_iff_exists_eq`,
  `Papers.arxiv_2307_07152.coherentBaseVec`,
  `Papers.arxiv_2307_07152.numberOp_eq_smul_phaseOp_adjoint_iff`,
  `Papers.arxiv_2307_07152.shiftedCoherentState`,
  `Papers.arxiv_2307_07152.isMinUncertaintyState_iff_shiftedCoherentState`,
  `Papers.arxiv_2307_07152.expectation_shiftedCoherentState_sub`: minimum uncertainty states,
  operational eigenstate equation $N g = w \Phi^* g$, shifted coherent states, complete
  classification, and consistency equation.

## Source correspondence

* `arXiv:2307.07152v1`, Section 1 (Introduction):
  * Dirac bra functional $\langle \psi | : \varphi \mapsto \langle \psi | \varphi \rangle$: `bra`,
    `bra_apply`.
  * Number operator $N = \sum_{n=0}^\infty n |n\rangle\langle n|$: `numberOp`,
    `isSelfAdjoint_numberOp`, `numberOp_basis`, `hasSum_numberOp`.
  * Exponential phase operator $\Phi = \sum_{n=0}^\infty |n\rangle\langle n+1|$, adjoint
    $\Phi^* = \sum_{n=0}^\infty |n+1\rangle\langle n|$, and $\langle 0 | \Phi^* = 0$: `phaseOp`,
    `phaseOp_basis_zero`, `phaseOp_basis_succ`, `hasSum_phaseOp`, `hasSum_phaseOp_adjoint`,
    `bra_zero_comp_phaseOp_adjoint`, `inner_basis_zero_phaseOp_adjoint`.
  * Equation `\label{e:leib}` ($[\Phi, N] = \Phi$): `phaseOp_numberOp_comm`,
    `numberOp_phaseOp_adjoint_comm`, `numberOp_phaseOp_adjoint_pow`.
  * Expectation $\langle A \rangle_f$, variance $(\Delta_f A)^2$, and minimum uncertainty states:
    `expectationBounded`, `varianceBounded`, `expectationUnbounded`, `varianceUnbounded`,
    `IsMinUncertaintyState`.
* `arXiv:2307.07152v1`, Section 2 (Hilbert-space derivation of minimum uncertainty states):
  * Cauchy–Schwarz number-phase inequality and equality condition:
    `uncertainty_numberOp_phaseOp_ge`, `isMinUncertaintyState_iff_exists_smul`.
  * Equation `\label{e:f}` ($N f = w \Phi^* f + k f$): `eq_expectation_sub_of_numberOp_eq`,
    `isMinUncertaintyState_iff_exists_eq`.
  * Operational equation $N g = w \Phi^* g$ and base coherent series: `coherentBaseVec`,
    `numberOp_eq_smul_phaseOp_adjoint_iff`.
  * Shifted coherent state parametrization, normalization, and consistency equation:
    `shiftedCoherentState`, `norm_sq_shiftedCoherentState`,
    `isMinUncertaintyState_iff_shiftedCoherentState`, `expectation_shiftedCoherentState_sub`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2307_07152

open InnerProductSpace
open scoped ENNReal InnerProductSpace LinearPMap Topology

/-! ### 1. Dirac Bra Functional -/

section Bra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Dirac's bra continuous linear functional `⟨ψ| : φ ↦ ⟪ψ, φ⟫_ℂ` on a complex inner product
space `H`. -/
def bra (ψ : H) : H →L[ℂ] ℂ := innerSL ℂ ψ

theorem bra_def (ψ : H) : bra ψ = innerSL ℂ ψ := rfl

@[simp, grind =] theorem bra_apply (ψ φ : H) : bra ψ φ = ⟪ψ, φ⟫_ℂ := rfl

end Bra

/-! ### 2. Unbounded Self-Adjoint Number Operator $N$ -/

section NumberOperator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The unbounded number operator `N = ∑_{n=0}^∞ n |b_n⟩⟨b_n|` associated with a Hilbert basis
`b : HilbertBasis ℕ ℂ H`, defined on its maximal domain by conjugating the diagonal operator
`n ↦ (n : ℂ)` on `ℓ²(ℕ, ℂ)` along `b.repr.symm`. -/
def numberOp (b : HilbertBasis ℕ ℂ H) : H →ₗ.[ℂ] H :=
  LinearPMap.unitaryConj b.repr.symm (MeasureTheory.lpDiagonalOp (fun n : ℕ ↦ (n : ℂ)))

theorem numberOp_def (b : HilbertBasis ℕ ℂ H) :
    numberOp b =
      LinearPMap.unitaryConj b.repr.symm (MeasureTheory.lpDiagonalOp (fun n : ℕ ↦ (n : ℂ))) := rfl

/-- The maximal domain of `numberOp b` is dense in `H`. -/
theorem dense_numberOp_domain (b : HilbertBasis ℕ ℂ H) : Dense ((numberOp b).domain : Set H) :=
  LinearPMap.dense_unitaryConj_domain b.repr.symm _ (MeasureTheory.lpDiagonalOp_denseDomain _)

/-- Summability characterization of membership in the maximal domain of `numberOp b`:
`f ∈ D(N)` if and only if `∑_n (n ‖⟪b n, f⟫_ℂ‖)² < ∞`. -/
theorem mem_numberOp_domain_iff (b : HilbertBasis ℕ ℂ H) (f : H) :
    f ∈ (numberOp b).domain ↔ Summable (fun n : ℕ ↦ ((n : ℝ) * ‖⟪b n, f⟫_ℂ‖) ^ 2) := by
  rw [numberOp_def, LinearPMap.mem_unitaryConj_domain_iff, LinearIsometryEquiv.symm_symm,
    MeasureTheory.lpDiagonalOp_domain, MeasureTheory.mem_lpDiagonalOpDomain_iff_summable]
  exact summable_congr fun n ↦ by rw [b.repr_apply_apply, Complex.norm_natCast, mul_pow]

/-- Every basis vector `b n` belongs to the domain of `numberOp b`. -/
theorem basis_mem_numberOp_domain (b : HilbertBasis ℕ ℂ H) (n : ℕ) :
    b n ∈ (numberOp b).domain := by
  rw [numberOp_def, LinearPMap.mem_unitaryConj_domain_iff, LinearIsometryEquiv.symm_symm,
    b.repr_self]
  exact MeasureTheory.lpDiagonalOp_single_mem _ n 1

@[simp, grind =]
theorem repr_numberOp (b : HilbertBasis ℕ ℂ H) {f : H} (hf : f ∈ (numberOp b).domain) (n : ℕ) :
    b.repr (numberOp b ⟨f, hf⟩) n = (n : ℂ) * b.repr f n := by
  change b.repr (LinearPMap.unitaryConj b.repr.symm
    (MeasureTheory.lpDiagonalOp (fun k : ℕ ↦ (k : ℂ))) ⟨f, hf⟩) n = (n : ℂ) * b.repr f n
  rw [LinearPMap.unitaryConj_apply, LinearIsometryEquiv.apply_symm_apply,
    MeasureTheory.lpDiagonalOp_apply]
  rfl

@[simp, grind =]
theorem inner_basis_numberOp (b : HilbertBasis ℕ ℂ H) {f : H} (hf : f ∈ (numberOp b).domain)
    (n : ℕ) : ⟪b n, numberOp b ⟨f, hf⟩⟫_ℂ = (n : ℂ) * ⟪b n, f⟫_ℂ := by
  simpa only [b.repr_apply_apply] using repr_numberOp b hf n

@[simp, grind =]
theorem numberOp_basis (b : HilbertBasis ℕ ℂ H) (n : ℕ) :
    numberOp b ⟨b n, basis_mem_numberOp_domain b n⟩ = (n : ℂ) • b n := by
  apply b.repr.injective; ext k
  rw [repr_numberOp, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, b.repr_self,
    lp.single_apply]
  by_cases h : k = n
  · subst h; simp
  · simp [h]

/-- Norm-convergent eigenstate expansion `N f = ∑_{n=0}^∞ (n ⟪b n, f⟫_ℂ) • b n` for every
`f ∈ D(N)`. -/
theorem hasSum_numberOp (b : HilbertBasis ℕ ℂ H) {f : H} (hf : f ∈ (numberOp b).domain) :
    HasSum (fun n : ℕ ↦ ((n : ℂ) * ⟪b n, f⟫_ℂ) • b n) (numberOp b ⟨f, hf⟩) := by
  simpa only [b.repr_apply_apply, inner_basis_numberOp] using b.hasSum_repr (numberOp b ⟨f, hf⟩)

/-- For every `f ∈ D(N)`, the weighted norm-square series `∑_n n ‖⟪b n, f⟫_ℂ‖²` is summable. -/
theorem summable_nat_mul_norm_inner_sq (b : HilbertBasis ℕ ℂ H) {f : H}
    (hf : f ∈ (numberOp b).domain) : Summable (fun n : ℕ ↦ (n : ℝ) * ‖⟪b n, f⟫_ℂ‖ ^ 2) := by
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
    ((mem_numberOp_domain_iff b f).mp hf)
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  simpa only [sq, Nat.cast_mul] using (Nat.cast_le (α := ℝ)).mpr (Nat.le_mul_self n)

/-- Quadratic-form expansion `⟪f, N f⟫_ℂ = ∑'_{n=0}^∞ n ‖⟪b n, f⟫_ℂ‖²` for `f ∈ D(N)`. -/
theorem inner_numberOp_self_eq_tsum (b : HilbertBasis ℕ ℂ H) {f : H}
    (hf : f ∈ (numberOp b).domain) :
    ⟪f, numberOp b ⟨f, hf⟩⟫_ℂ = ∑' n : ℕ, (n : ℂ) * (‖⟪b n, f⟫_ℂ‖ ^ 2 : ℝ) := by
  rw [← b.tsum_inner_mul_inner f (numberOp b ⟨f, hf⟩)]
  refine tsum_congr fun n ↦ ?_
  rw [inner_basis_numberOp, ← inner_conj_symm f (b n)]
  calc
    starRingEnd ℂ ⟪b n, f⟫_ℂ * ((n : ℂ) * ⟪b n, f⟫_ℂ) =
        (n : ℂ) * (⟪b n, f⟫_ℂ * starRingEnd ℂ ⟪b n, f⟫_ℂ) := by ring
    _ = (n : ℂ) * (‖⟪b n, f⟫_ℂ‖ ^ 2 : ℝ) := by rw [Complex.mul_conj', Complex.ofReal_pow]

section Complete

variable [CompleteSpace H]

/-- The number operator `numberOp b` is self-adjoint on `H`. -/
theorem isSelfAdjoint_numberOp (b : HilbertBasis ℕ ℂ H) : IsSelfAdjoint (numberOp b) :=
  LinearPMap.isSelfAdjoint_unitaryConj MeasureTheory.isSelfAdjoint_lpDiagonalOp_nat

/-- The number operator `numberOp b` is a closed operator on `H`. -/
theorem isClosed_numberOp (b : HilbertBasis ℕ ℂ H) : (numberOp b).IsClosed :=
  (isSelfAdjoint_numberOp b).isClosed

end Complete

end NumberOperator

/-! ### 3. Exponential Phase Operator $\Phi$ and Its Adjoint $\Phi^*$ -/

section PhaseOperator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma clm_pow_succ_apply (A : H →L[ℂ] H) (k : ℕ) (x : H) :
    (A ^ (k + 1)) x = A ((A ^ k) x) := by
  rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]

private lemma clm_pow_succ'_apply (A : H →L[ℂ] H) (k : ℕ) (x : H) :
    (A ^ (k + 1)) x = (A ^ k) (A x) := by
  rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]

/-- The bounded exponential phase operator `Φ = ∑_{n=0}^∞ |b_n⟩⟨b_{n+1}|` associated with a
Hilbert basis `b : HilbertBasis ℕ ℂ H`, obtained by conjugating the backward shift
`x ↦ (fun n ↦ x (n + 1))` on `ℓ²(ℕ, ℂ)` via `b.repr`. -/
def phaseOp (b : HilbertBasis ℕ ℂ H) : H →L[ℂ] H :=
  b.repr.symm.toLinearIsometry.toContinuousLinearMap.comp <|
    (LinearMap.mkContinuous
      ({ toFun := fun x ↦
           ⟨fun n ↦ x (n + 1), by
             change Memℓp (fun n : ℕ ↦ x (n + 1)) 2
             rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
             exact (summable_nat_add_iff 1).mpr
               ((lp.memℓp x).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal))⟩
         map_add' := fun x y ↦ by ext n; rfl
         map_smul' := fun c x ↦ by ext n; rfl } :
        lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
      1 fun x ↦ by
        have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
        have hmem : Memℓp (fun n : ℕ ↦ x (n + 1)) 2 := by
          rw [memℓp_gen_iff hp]
          exact (summable_nat_add_iff 1).mpr ((lp.memℓp x).summable hp)
        rw [one_mul]
        refine nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) ?_
        have h1 := lp.norm_rpow_eq_tsum hp
          (⟨fun n : ℕ ↦ x (n + 1), hmem⟩ : lp (fun _ : ℕ ↦ ℂ) 2)
        have h2 := lp.norm_rpow_eq_tsum hp x
        simp only [ENNReal.toReal_ofNat, Real.rpow_two, sq] at h1 h2 ⊢
        have hsum : Summable (fun n : ℕ ↦ ‖x n‖ * ‖x n‖) := by
          simpa only [ENNReal.toReal_ofNat, Real.rpow_two, sq] using (lp.memℓp x).summable hp
        change ‖(⟨fun n : ℕ ↦ x (n + 1), hmem⟩ : lp (fun _ : ℕ ↦ ℂ) 2)‖ *
            ‖(⟨fun n : ℕ ↦ x (n + 1), hmem⟩ : lp (fun _ : ℕ ↦ ℂ) 2)‖ ≤ ‖x‖ * ‖x‖
        rw [h1, h2, hsum.tsum_eq_zero_add]
        exact le_add_of_nonneg_left (mul_self_nonneg _)).comp
      b.repr.toLinearIsometry.toContinuousLinearMap

@[simp, grind =]
theorem repr_phaseOp (b : HilbertBasis ℕ ℂ H) (f : H) (n : ℕ) :
    b.repr (phaseOp b f) n = b.repr f (n + 1) := by simp [phaseOp]

@[simp, grind =]
theorem inner_basis_phaseOp (b : HilbertBasis ℕ ℂ H) (f : H) (n : ℕ) :
    ⟪b n, phaseOp b f⟫_ℂ = ⟪b (n + 1), f⟫_ℂ := by
  simpa only [b.repr_apply_apply] using repr_phaseOp b f n

/-- Norm-convergent basis expansion `Φ f = ∑_{n=0}^∞ ⟪b (n + 1), f⟫_ℂ • b n`. -/
theorem hasSum_phaseOp (b : HilbertBasis ℕ ℂ H) (f : H) :
    HasSum (fun n : ℕ ↦ ⟪b (n + 1), f⟫_ℂ • b n) (phaseOp b f) := by
  simpa only [b.repr_apply_apply, inner_basis_phaseOp] using b.hasSum_repr (phaseOp b f)

theorem phaseOp_def (b : HilbertBasis ℕ ℂ H) (f : H) :
    phaseOp b f = ∑' n : ℕ, ⟪b (n + 1), f⟫_ℂ • b n :=
  (hasSum_phaseOp b f).tsum_eq.symm

@[simp, grind =]
theorem phaseOp_basis_zero (b : HilbertBasis ℕ ℂ H) : phaseOp b (b 0) = 0 := by
  apply b.repr.injective; ext n
  rw [repr_phaseOp, b.repr_self, lp.single_apply, Pi.single_eq_of_ne (Nat.succ_ne_zero n), map_zero]
  rfl

@[simp, grind =]
theorem phaseOp_basis_succ (b : HilbertBasis ℕ ℂ H) (n : ℕ) : phaseOp b (b (n + 1)) = b n := by
  apply b.repr.injective; ext m
  rw [repr_phaseOp, b.repr_self, b.repr_self, lp.single_apply, lp.single_apply]
  by_cases h : m = n
  · subst h; simp
  · simp [h]

@[simp]
theorem repr_phaseOp_pow (b : HilbertBasis ℕ ℂ H) (k : ℕ) (f : H) (n : ℕ) :
    b.repr (((phaseOp b) ^ k) f) n = b.repr f (n + k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [clm_pow_succ_apply, repr_phaseOp, ih (n + 1)]
    exact congrArg (b.repr f) (by omega)

section Adjoint

variable [CompleteSpace H]

@[simp, grind =]
theorem repr_phaseOp_adjoint_zero (b : HilbertBasis ℕ ℂ H) (f : H) :
    b.repr ((phaseOp b).adjoint f) 0 = 0 := by
  rw [b.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right, phaseOp_basis_zero,
    inner_zero_left]

@[simp, grind =]
theorem repr_phaseOp_adjoint_succ (b : HilbertBasis ℕ ℂ H) (f : H) (n : ℕ) :
    b.repr ((phaseOp b).adjoint f) (n + 1) = b.repr f n := by
  rw [b.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right, phaseOp_basis_succ,
    b.repr_apply_apply]

@[simp, grind =]
theorem phaseOp_adjoint_basis (b : HilbertBasis ℕ ℂ H) (n : ℕ) :
    (phaseOp b).adjoint (b n) = b (n + 1) := by
  apply b.repr.injective; ext m
  rcases m with _ | m
  · rw [repr_phaseOp_adjoint_zero, b.repr_self, lp.single_apply,
      Pi.single_eq_of_ne (Nat.succ_ne_zero n).symm]
  · rw [repr_phaseOp_adjoint_succ, b.repr_self, b.repr_self, lp.single_apply, lp.single_apply]
    by_cases h : m = n
    · subst h; simp
    · simp [h]

/-- Norm-convergent basis expansion `Φ* f = ∑_{n=0}^∞ ⟪b n, f⟫_ℂ • b (n + 1)`. -/
theorem hasSum_phaseOp_adjoint (b : HilbertBasis ℕ ℂ H) (f : H) :
    HasSum (fun n : ℕ ↦ ⟪b n, f⟫_ℂ • b (n + 1)) ((phaseOp b).adjoint f) := by
  simpa only [map_smul, phaseOp_adjoint_basis, b.repr_apply_apply] using
    ((phaseOp b).adjoint : H →L[ℂ] H).hasSum (b.hasSum_repr f)

@[simp]
theorem phaseOp_comp_adjoint (b : HilbertBasis ℕ ℂ H) :
    (phaseOp b).comp (phaseOp b).adjoint = ContinuousLinearMap.id ℂ H := by
  ext f; apply b.repr.injective; ext n
  rw [ContinuousLinearMap.comp_apply, repr_phaseOp, repr_phaseOp_adjoint_succ,
    ContinuousLinearMap.id_apply]

@[simp]
theorem norm_phaseOp_adjoint_apply (b : HilbertBasis ℕ ℂ H) (f : H) :
    ‖(phaseOp b).adjoint f‖ = ‖f‖ := by
  have hinner : ⟪(phaseOp b).adjoint f, (phaseOp b).adjoint f⟫_ℂ = ⟪f, f⟫_ℂ := by
    rw [ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.comp_apply,
      phaseOp_comp_adjoint, ContinuousLinearMap.id_apply]
  have hsq : ‖(phaseOp b).adjoint f‖ ^ 2 = ‖f‖ ^ 2 := by
    simpa only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, ← Complex.ofReal_pow,
      Complex.ofReal_inj] using hinner
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- The adjoint `(phaseOp b).adjoint` of the exponential phase operator is a Hilbert-space
isometry. -/
theorem isometry_phaseOp_adjoint (b : HilbertBasis ℕ ℂ H) : Isometry (phaseOp b).adjoint :=
  AddMonoidHomClass.isometry_of_norm (phaseOp b).adjoint (norm_phaseOp_adjoint_apply b)

@[simp]
theorem inner_basis_zero_phaseOp_adjoint (b : HilbertBasis ℕ ℂ H) (f : H) :
    ⟪b 0, (phaseOp b).adjoint f⟫_ℂ = 0 := by
  simpa only [b.repr_apply_apply] using repr_phaseOp_adjoint_zero b f

/-- Operator identity `⟨0| Φ* = 0` on `H`. -/
theorem bra_zero_comp_phaseOp_adjoint (b : HilbertBasis ℕ ℂ H) :
    (bra (b 0)).comp (phaseOp b).adjoint = 0 := by ext f; simp

@[simp]
theorem phaseOp_adjoint_pow_basis (b : HilbertBasis ℕ ℂ H) (k n : ℕ) :
    (((phaseOp b).adjoint) ^ k) (b n) = b (n + k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [clm_pow_succ_apply, ih, phaseOp_adjoint_basis, Nat.add_assoc]

@[simp]
theorem norm_phaseOp_adjoint_pow_apply (b : HilbertBasis ℕ ℂ H) (k : ℕ) (f : H) :
    ‖(((phaseOp b).adjoint) ^ k) f‖ = ‖f‖ := by
  induction k with
  | zero => simp
  | succ k ih => rw [clm_pow_succ_apply, norm_phaseOp_adjoint_apply, ih]

@[simp]
theorem repr_phaseOp_adjoint_pow_of_lt (b : HilbertBasis ℕ ℂ H) {k m : ℕ} (h : m < k) (f : H) :
    b.repr ((((phaseOp b).adjoint) ^ k) f) m = 0 := by
  induction k generalizing m with
  | zero => omega
  | succ k ih =>
    rw [clm_pow_succ_apply]
    rcases m with _ | m
    · exact repr_phaseOp_adjoint_zero b _
    · rw [repr_phaseOp_adjoint_succ]; exact ih (by omega)

@[simp]
theorem repr_phaseOp_adjoint_pow_add (b : HilbertBasis ℕ ℂ H) (k n : ℕ) (f : H) :
    b.repr ((((phaseOp b).adjoint) ^ k) f) (n + k) = b.repr f n := by
  induction k with
  | zero => simp
  | succ k ih => rw [clm_pow_succ_apply, ← Nat.add_assoc, repr_phaseOp_adjoint_succ, ih]

end Adjoint

end PhaseOperator

/-! ### 4. Domain Invariance and Commutation Relations -/

section Commutation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The exponential phase operator `phaseOp b` maps `(numberOp b).domain` into itself. -/
theorem phaseOp_mem_numberOp_domain (b : HilbertBasis ℕ ℂ H) {f : H}
    (hf : f ∈ (numberOp b).domain) : phaseOp b f ∈ (numberOp b).domain := by
  rw [mem_numberOp_domain_iff] at hf ⊢
  refine Summable.of_nonneg_of_le (fun n ↦ sq_nonneg _) (fun n ↦ ?_)
    ((summable_nat_add_iff 1).mpr hf)
  rw [inner_basis_phaseOp]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) (norm_nonneg _)) 2

/-- Iterates `(phaseOp b) ^ k` preserve `(numberOp b).domain`. -/
theorem phaseOp_pow_mem_numberOp_domain (b : HilbertBasis ℕ ℂ H) (k : ℕ) {f : H}
    (hf : f ∈ (numberOp b).domain) : ((phaseOp b) ^ k) f ∈ (numberOp b).domain := by
  induction k with
  | zero => simpa using hf
  | succ k ih => rw [clm_pow_succ_apply]; exact phaseOp_mem_numberOp_domain b ih

/-- **Number-phase commutation relation** `[\Phi, N] = \Phi` on `(numberOp b).domain`:
`Φ (N f) - N (Φ f) = Φ f`. -/
theorem phaseOp_numberOp_comm (b : HilbertBasis ℕ ℂ H) {f : H} (hf : f ∈ (numberOp b).domain) :
    phaseOp b (numberOp b ⟨f, hf⟩) -
        numberOp b ⟨phaseOp b f, phaseOp_mem_numberOp_domain b hf⟩ = phaseOp b f := by
  apply b.repr.injective; ext n
  rw [map_sub, lp.coeFn_sub, Pi.sub_apply, repr_phaseOp, repr_numberOp, repr_numberOp, repr_phaseOp]
  push_cast; ring

section AdjointCommutation

variable [CompleteSpace H]

/-- The adjoint `(phaseOp b).adjoint` maps `(numberOp b).domain` into itself. -/
theorem phaseOp_adjoint_mem_numberOp_domain (b : HilbertBasis ℕ ℂ H) {f : H}
    (hf : f ∈ (numberOp b).domain) : (phaseOp b).adjoint f ∈ (numberOp b).domain := by
  rw [mem_numberOp_domain_iff] at hf ⊢
  rw [← summable_nat_add_iff 1]
  have hf_l2 : Summable (fun n : ℕ ↦ ‖⟪b n, f⟫_ℂ‖ ^ 2) := by
    have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, b.repr_apply_apply] using
      (lp.memℓp (b.repr f)).summable hp
  refine Summable.of_nonneg_of_le (fun n ↦ sq_nonneg _) (fun n ↦ ?_)
    ((hf.mul_left 2).add (hf_l2.mul_left 2))
  have hcoord : ⟪b (n + 1), (phaseOp b).adjoint f⟫_ℂ = ⟪b n, f⟫_ℂ := by
    simpa only [b.repr_apply_apply] using repr_phaseOp_adjoint_succ b f n
  rw [hcoord, Nat.cast_add, Nat.cast_one]
  set a : ℝ := (n : ℝ) * ‖⟪b n, f⟫_ℂ‖
  set c : ℝ := ‖⟪b n, f⟫_ℂ‖
  have hring : (((n : ℝ) + 1) * c) ^ 2 = (a + c) ^ 2 := by dsimp [a, c]; ring
  rw [hring]
  nlinarith [sq_nonneg (a - c)]

/-- Every power `(((phaseOp b).adjoint) ^ k)` maps `(numberOp b).domain` into itself. -/
theorem phaseOp_adjoint_pow_mem_numberOp_domain (b : HilbertBasis ℕ ℂ H) (k : ℕ) {f : H}
    (hf : f ∈ (numberOp b).domain) : (((phaseOp b).adjoint) ^ k) f ∈ (numberOp b).domain := by
  induction k with
  | zero => simpa using hf
  | succ k ih => rw [clm_pow_succ_apply]; exact phaseOp_adjoint_mem_numberOp_domain b ih

/-- Adjoint number-phase commutation relation `[N, \Phi^*] = \Phi^*` on `(numberOp b).domain`:
`N (Φ* f) - Φ* (N f) = Φ* f`. -/
theorem numberOp_phaseOp_adjoint_comm (b : HilbertBasis ℕ ℂ H) {f : H}
    (hf : f ∈ (numberOp b).domain) :
    numberOp b ⟨(phaseOp b).adjoint f, phaseOp_adjoint_mem_numberOp_domain b hf⟩ -
        (phaseOp b).adjoint (numberOp b ⟨f, hf⟩) = (phaseOp b).adjoint f := by
  apply b.repr.injective; ext m
  rw [map_sub, lp.coeFn_sub, Pi.sub_apply, repr_numberOp]
  rcases m with _ | n
  · simp
  · rw [repr_phaseOp_adjoint_succ, repr_phaseOp_adjoint_succ, repr_numberOp]
    push_cast; ring

/-- Intertwining identity `N ((Φ*)^k f) = (Φ*)^k (N f + k • f)` for every `k : ℕ` and
`f ∈ (numberOp b).domain`. -/
theorem numberOp_phaseOp_adjoint_pow (b : HilbertBasis ℕ ℂ H) (k : ℕ) {f : H}
    (hf : f ∈ (numberOp b).domain) :
    numberOp b ⟨(((phaseOp b).adjoint) ^ k) f, phaseOp_adjoint_pow_mem_numberOp_domain b k hf⟩ =
      (((phaseOp b).adjoint) ^ k) (numberOp b ⟨f, hf⟩ + (k : ℂ) • f) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep :
        numberOp b ⟨(((phaseOp b).adjoint) ^ (k + 1)) f,
            phaseOp_adjoint_pow_mem_numberOp_domain b (k + 1) hf⟩ =
          (phaseOp b).adjoint
            (numberOp b ⟨(((phaseOp b).adjoint) ^ k) f,
              phaseOp_adjoint_pow_mem_numberOp_domain b k hf⟩) +
            (phaseOp b).adjoint ((((phaseOp b).adjoint) ^ k) f) := by
      have hcomm :=
        numberOp_phaseOp_adjoint_comm b (phaseOp_adjoint_pow_mem_numberOp_domain b k hf)
      have heq :
          (⟨(phaseOp b).adjoint ((((phaseOp b).adjoint) ^ k) f),
              phaseOp_adjoint_mem_numberOp_domain b
                (phaseOp_adjoint_pow_mem_numberOp_domain b k hf)⟩ : (numberOp b).domain) =
            ⟨(((phaseOp b).adjoint) ^ (k + 1)) f,
              phaseOp_adjoint_pow_mem_numberOp_domain b (k + 1) hf⟩ :=
        Subtype.ext (clm_pow_succ_apply ((phaseOp b).adjoint) k f).symm
      rw [← congrArg (numberOp b) heq]
      exact sub_eq_iff_eq_add'.mp hcomm
    rw [hstep, ih, clm_pow_succ_apply, ← map_add ((phaseOp b).adjoint),
      ← map_add (((phaseOp b).adjoint) ^ k)]
    congr 2
    rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul, add_assoc]

end AdjointCommutation

end Commutation

/-! ### 5. Expectation, Variance, Uncertainty Inequality, and Classification -/

section ExpectationVariance

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Expectation `⟨A⟩_f = ⟪f, A f⟫_ℂ` of a bounded linear operator `A : H →L[ℂ] H` in state `f`. -/
def expectationBounded (A : H →L[ℂ] H) (f : H) : ℂ := ⟪f, A f⟫_ℂ

theorem expectationBounded_def (A : H →L[ℂ] H) (f : H) : expectationBounded A f = ⟪f, A f⟫_ℂ := rfl

/-- Expectation `⟨T⟩_f = ⟪f, T f⟫_ℂ` of an unbounded operator `T : H →ₗ.[ℂ] H` in a domain state
`f ∈ T.domain`. -/
def expectationUnbounded (T : H →ₗ.[ℂ] H) (f : H) (hf : f ∈ T.domain) : ℂ := ⟪f, T ⟨f, hf⟩⟫_ℂ

theorem expectationUnbounded_def (T : H →ₗ.[ℂ] H) (f : H) (hf : f ∈ T.domain) :
    expectationUnbounded T f hf = ⟪f, T ⟨f, hf⟩⟫_ℂ := rfl

/-- Every symmetric (`T.IsFormalAdjoint T`) unbounded operator has real expectation values on its
domain. -/
theorem im_expectationUnbounded_eq_zero {T : H →ₗ.[ℂ] H} (hT : T.IsFormalAdjoint T) (f : H)
    (hf : f ∈ T.domain) : (expectationUnbounded T f hf).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  rw [expectationUnbounded_def, inner_conj_symm]
  exact hT ⟨f, hf⟩ ⟨f, hf⟩

/-- Variance `(Δ_f T)² = ‖T f - ⟨T⟩_f • f‖²` of an unbounded operator `T` in a domain state
`f ∈ T.domain`. -/
def varianceUnbounded (T : H →ₗ.[ℂ] H) (f : H) (hf : f ∈ T.domain) : ℝ :=
  ‖T ⟨f, hf⟩ - expectationUnbounded T f hf • f‖ ^ 2

theorem varianceUnbounded_def (T : H →ₗ.[ℂ] H) (f : H) (hf : f ∈ T.domain) :
    varianceUnbounded T f hf = ‖T ⟨f, hf⟩ - expectationUnbounded T f hf • f‖ ^ 2 := rfl

/-- When `T` is symmetric (`T.IsFormalAdjoint T`) and `T f ∈ T.domain`, the variance
`varianceUnbounded T f hf` equals `⟪f, (T - ⟨T⟩_f)² f⟫_ℂ`. -/
theorem ofReal_varianceUnbounded_eq_inner_sq {T : H →ₗ.[ℂ] H} (hT : T.IsFormalAdjoint T) {f : H}
    (hf : f ∈ T.domain) (hf2 : T ⟨f, hf⟩ ∈ T.domain) :
    (varianceUnbounded T f hf : ℂ) =
      ⟪f, T ⟨T ⟨f, hf⟩ - expectationUnbounded T f hf • f,
          Submodule.sub_mem _ hf2 (Submodule.smul_mem _ _ hf)⟩ -
        expectationUnbounded T f hf • (T ⟨f, hf⟩ - expectationUnbounded T f hf • f)⟫_ℂ := by
  set μ : ℂ := expectationUnbounded T f hf
  set u : H := T ⟨f, hf⟩ - μ • f
  have hconj : starRingEnd ℂ μ = μ :=
    Complex.conj_eq_iff_im.mpr (im_expectationUnbounded_eq_zero hT f hf)
  have hu_dom : u ∈ T.domain := Submodule.sub_mem _ hf2 (Submodule.smul_mem _ _ hf)
  rw [inner_sub_right, inner_smul_right, ← hT ⟨f, hf⟩ ⟨u, hu_dom⟩]
  have hsmul : μ * ⟪f, u⟫_ℂ = ⟪μ • f, u⟫_ℂ := by rw [inner_smul_left, hconj]
  rw [hsmul, ← inner_sub_left, show T ⟨f, hf⟩ - μ • f = u from rfl, inner_self_eq_norm_sq_to_K,
    varianceUnbounded_def]
  simp only [Complex.coe_algebraMap, Complex.ofReal_pow]; rfl

section Complete

variable [CompleteSpace H]

/-- Variance `(Δ_f A)² = Re ⟪f, (A - ⟨A⟩_f I)(A - ⟨A⟩_f I)* f⟫_ℂ` of a bounded operator
`A : H →L[ℂ] H` (not necessarily Hermitian) in state `f`. -/
def varianceBounded (A : H →L[ℂ] H) (f : H) : ℝ :=
  (⟪f, ((A - expectationBounded A f • ContinuousLinearMap.id ℂ H).comp
    (A - expectationBounded A f • ContinuousLinearMap.id ℂ H).adjoint) f⟫_ℂ).re

theorem varianceBounded_def (A : H →L[ℂ] H) (f : H) :
    varianceBounded A f =
      (⟪f, ((A - expectationBounded A f • ContinuousLinearMap.id ℂ H).comp
        (A - expectationBounded A f • ContinuousLinearMap.id ℂ H).adjoint) f⟫_ℂ).re := rfl

private lemma inner_sub_comp_adjoint_eq_norm_sq (A : H →L[ℂ] H) (f : H) :
    ⟪f, ((A - expectationBounded A f • ContinuousLinearMap.id ℂ H).comp
        (A - expectationBounded A f • ContinuousLinearMap.id ℂ H).adjoint) f⟫_ℂ =
      ((‖A.adjoint f - starRingEnd ℂ (expectationBounded A f) • f‖ ^ 2 : ℝ) : ℂ) := by
  set B : H →L[ℂ] H := A - expectationBounded A f • ContinuousLinearMap.id ℂ H
  have hBadj : B.adjoint f = A.adjoint f - starRingEnd ℂ (expectationBounded A f) • f := by
    apply ext_inner_left ℂ fun v ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right, inner_sub_right,
      ContinuousLinearMap.adjoint_inner_right, inner_smul_right]
    simp [B, inner_sub_left, inner_smul_left]
  rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left, hBadj,
    inner_self_eq_norm_sq_to_K]
  simp only [Complex.coe_algebraMap, Complex.ofReal_pow]

/-- Norm-square representation `(Δ_f A)² = ‖A* f - conj(⟨A⟩_f) • f‖²` of the variance of a bounded
operator `A`. -/
theorem varianceBounded_eq_norm_sq (A : H →L[ℂ] H) (f : H) :
    varianceBounded A f = ‖A.adjoint f - starRingEnd ℂ (expectationBounded A f) • f‖ ^ 2 := by
  rw [varianceBounded_def, inner_sub_comp_adjoint_eq_norm_sq, Complex.ofReal_re]

/-- The inner product `⟪f, (A - ⟨A⟩_f I)(A - ⟨A⟩_f I)* f⟫_ℂ` is real and equals
`(varianceBounded A f : ℂ)`. -/
theorem ofReal_varianceBounded_eq_inner (A : H →L[ℂ] H) (f : H) :
    (varianceBounded A f : ℂ) =
      ⟪f, ((A - expectationBounded A f • ContinuousLinearMap.id ℂ H).comp
        (A - expectationBounded A f • ContinuousLinearMap.id ℂ H).adjoint) f⟫_ℂ := by
  rw [varianceBounded_eq_norm_sq, inner_sub_comp_adjoint_eq_norm_sq]

/-- The isometric forward shift `(phaseOp b).adjoint` has no eigenvalues: for every nonzero
`f : H` and `μ : ℂ`, `(phaseOp b).adjoint f - μ • f ≠ 0`. -/
theorem phaseOp_adjoint_sub_smul_ne_zero (b : HilbertBasis ℕ ℂ H) {f : H} (hf : f ≠ 0) (μ : ℂ) :
    (phaseOp b).adjoint f - μ • f ≠ 0 := by
  intro hzero
  have heq : (phaseOp b).adjoint f = μ • f := sub_eq_zero.mp hzero
  rcases eq_or_ne μ 0 with rfl | hμ
  · rw [zero_smul] at heq
    exact hf (norm_eq_zero.mp (by rw [← norm_phaseOp_adjoint_apply b f, heq, norm_zero]))
  · apply hf; apply b.repr.injective; ext n
    rw [map_zero, lp.coeFn_zero, Pi.zero_apply]
    induction n with
    | zero =>
      have h0 := congrArg (fun u : H ↦ b.repr u 0) heq
      rw [repr_phaseOp_adjoint_zero, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at h0
      exact (mul_eq_zero.mp h0.symm).resolve_left hμ
    | succ n ih =>
      have hn := congrArg (fun u : H ↦ b.repr u (n + 1)) heq
      rw [repr_phaseOp_adjoint_succ, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ih] at hn
      exact (mul_eq_zero.mp hn.symm).resolve_left hμ

/-- On any unit-norm state `‖f‖ = 1`, the phase variance simplifies to
`(Δ_f Φ)² = 1 - ‖⟨Φ⟩_f‖²`. -/
theorem varianceBounded_phaseOp_of_norm_eq_one (b : HilbertBasis ℕ ℂ H) {f : H} (hf : ‖f‖ = 1) :
    varianceBounded (phaseOp b) f = 1 - ‖expectationBounded (phaseOp b) f‖ ^ 2 := by
  rw [varianceBounded_eq_norm_sq]
  set μ : ℂ := expectationBounded (phaseOp b) f
  set u : H := (phaseOp b).adjoint f
  have hu_norm : ‖u‖ = 1 := by rw [norm_phaseOp_adjoint_apply, hf]
  have huf : ⟪u, f⟫_ℂ = μ := by rw [ContinuousLinearMap.adjoint_inner_left]; rfl
  have hfu : ⟪f, u⟫_ℂ = starRingEnd ℂ μ := by rw [← inner_conj_symm, huf]
  have h1 : ⟪u - starRingEnd ℂ μ • f, u - starRingEnd ℂ μ • f⟫_ℂ =
      ((‖u - starRingEnd ℂ μ • f‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    simp only [Complex.coe_algebraMap, Complex.ofReal_pow]
  have h2 : ⟪u - starRingEnd ℂ μ • f, u - starRingEnd ℂ μ • f⟫_ℂ =
      ((1 - ‖μ‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_left,
      inner_smul_left, inner_smul_right, RingHomCompTriple.comp_apply, RingHom.id_apply, huf, hfu,
      inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hu_norm, hf]
    simp only [Complex.coe_algebraMap, Complex.ofReal_one, Complex.ofReal_sub, Complex.ofReal_pow,
      ← Complex.mul_conj']
    ring
  exact Complex.ofReal_inj.mp (h1.symm.trans h2)

/-- For every unit-norm state `‖f‖ = 1`, the phase variance `varianceBounded (phaseOp b) f` is
strictly positive. -/
theorem varianceBounded_phaseOp_pos (b : HilbertBasis ℕ ℂ H) {f : H} (hf : ‖f‖ = 1) :
    0 < varianceBounded (phaseOp b) f := by
  rw [varianceBounded_eq_norm_sq]
  have hf_ne : f ≠ 0 := norm_ne_zero_iff.mp (by rw [hf]; exact one_ne_zero)
  exact sq_pos_of_pos (norm_pos_iff.mpr (phaseOp_adjoint_sub_smul_ne_zero b hf_ne _))

/-- **Number-phase Cauchy–Schwarz uncertainty inequality.** For every `f ∈ (numberOp b).domain`,
`‖⟪(N - ⟨N⟩_f) f, (Φ* - conj(⟨Φ⟩_f)) f⟫_ℂ‖² ≤ (Δ_f N)² (Δ_f Φ)²`. -/
theorem uncertainty_numberOp_phaseOp_ge (b : HilbertBasis ℕ ℂ H) {f : H}
    (hf : f ∈ (numberOp b).domain) :
    ‖⟪numberOp b ⟨f, hf⟩ - expectationUnbounded (numberOp b) f hf • f,
        (phaseOp b).adjoint f - starRingEnd ℂ (expectationBounded (phaseOp b) f) • f⟫_ℂ‖ ^ 2 ≤
      varianceUnbounded (numberOp b) f hf * varianceBounded (phaseOp b) f := by
  rw [varianceUnbounded_def, varianceBounded_eq_norm_sq, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2

/-- A vector `f : H` is a minimum uncertainty state for the number-phase pair `(numberOp b,
phaseOp b)` if `‖f‖ = 1`, `f ∈ (numberOp b).domain`, and equality holds in the Cauchy–Schwarz
number-phase uncertainty inequality. -/
def IsMinUncertaintyState (b : HilbertBasis ℕ ℂ H) (f : H) : Prop :=
  ‖f‖ = 1 ∧ ∃ hf : f ∈ (numberOp b).domain,
    varianceUnbounded (numberOp b) f hf * varianceBounded (phaseOp b) f =
      ‖⟪numberOp b ⟨f, hf⟩ - expectationUnbounded (numberOp b) f hf • f,
          (phaseOp b).adjoint f - starRingEnd ℂ (expectationBounded (phaseOp b) f) • f⟫_ℂ‖ ^ 2

theorem isMinUncertaintyState_def (b : HilbertBasis ℕ ℂ H) (f : H) :
    IsMinUncertaintyState b f =
      (‖f‖ = 1 ∧ ∃ hf : f ∈ (numberOp b).domain,
        varianceUnbounded (numberOp b) f hf * varianceBounded (phaseOp b) f =
          ‖⟪numberOp b ⟨f, hf⟩ - expectationUnbounded (numberOp b) f hf • f,
              (phaseOp b).adjoint f -
                starRingEnd ℂ (expectationBounded (phaseOp b) f) • f⟫_ℂ‖ ^ 2) := rfl

@[simp, grind =]
theorem isMinUncertaintyState_iff (b : HilbertBasis ℕ ℂ H) (f : H) :
    IsMinUncertaintyState b f ↔
      ‖f‖ = 1 ∧ ∃ hf : f ∈ (numberOp b).domain,
        varianceUnbounded (numberOp b) f hf * varianceBounded (phaseOp b) f =
          ‖⟪numberOp b ⟨f, hf⟩ - expectationUnbounded (numberOp b) f hf • f,
              (phaseOp b).adjoint f -
                starRingEnd ℂ (expectationBounded (phaseOp b) f) • f⟫_ℂ‖ ^ 2 := Iff.rfl

/-- Cauchy–Schwarz collinearity characterization of minimum number-phase uncertainty states:
`IsMinUncertaintyState b f` holds iff `‖f‖ = 1`, `f ∈ D(N)`, and
`(N - ⟨N⟩_f) f = w • (Φ* - conj(⟨Φ⟩_f)) f` for some `w : ℂ`. -/
theorem isMinUncertaintyState_iff_exists_smul (b : HilbertBasis ℕ ℂ H) (f : H) :
    IsMinUncertaintyState b f ↔
      ‖f‖ = 1 ∧ ∃ (hf : f ∈ (numberOp b).domain) (w : ℂ),
        numberOp b ⟨f, hf⟩ - expectationUnbounded (numberOp b) f hf • f =
          w • ((phaseOp b).adjoint f - starRingEnd ℂ (expectationBounded (phaseOp b) f) • f) := by
  rw [isMinUncertaintyState_iff]
  refine and_congr_right fun hf_norm ↦ exists_congr fun hf ↦ ?_
  set x : H := numberOp b ⟨f, hf⟩ - expectationUnbounded (numberOp b) f hf • f
  set y : H := (phaseOp b).adjoint f - starRingEnd ℂ (expectationBounded (phaseOp b) f) • f
  have hf_ne : f ≠ 0 := norm_ne_zero_iff.mp (by rw [hf_norm]; exact one_ne_zero)
  have hy_ne : y ≠ 0 := phaseOp_adjoint_sub_smul_ne_zero b hf_ne _
  have htfae : (‖⟪y, x⟫_ℂ‖ = ‖y‖ * ‖x‖) ↔ (y = 0 ∨ ∃ w : ℂ, x = w • y) :=
    (norm_inner_eq_norm_tfae ℂ y x).out 1 3
  rw [varianceUnbounded_def, varianceBounded_eq_norm_sq, ← mul_pow, eq_comm,
    sq_eq_sq₀ (norm_nonneg _) (by positivity), ← norm_inner_symm y x, mul_comm ‖x‖ ‖y‖, htfae,
    or_iff_right hy_ne]

/-- Whenever `‖f‖ = 1`, `f ∈ D(N)`, and `N f = w • Φ* f + k • f`, the scalar `k` is uniquely
determined as `⟨N⟩_f - w * conj(⟨Φ⟩_f)`. -/
theorem eq_expectation_sub_of_numberOp_eq (b : HilbertBasis ℕ ℂ H) {f : H} (hf_norm : ‖f‖ = 1)
    (hf : f ∈ (numberOp b).domain) {w k : ℂ}
    (heq : numberOp b ⟨f, hf⟩ = w • (phaseOp b).adjoint f + k • f) :
    k = expectationUnbounded (numberOp b) f hf -
      w * starRingEnd ℂ (expectationBounded (phaseOp b) f) := by
  have hinner := congrArg (fun u : H ↦ ⟪f, u⟫_ℂ) heq
  have hff : ⟪f, f⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hf_norm]; simp
  have hadj : ⟪f, (phaseOp b).adjoint f⟫_ℂ = starRingEnd ℂ (expectationBounded (phaseOp b) f) := by
    rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, expectationBounded_def]
  rw [← expectationUnbounded_def, inner_add_right, inner_smul_right, inner_smul_right, hadj, hff,
    mul_one] at hinner
  linear_combination -hinner

/-- Eigenvalue-shift characterization of minimum number-phase uncertainty states:
`IsMinUncertaintyState b f` holds iff `‖f‖ = 1`, `f ∈ D(N)`, and `N f = w • Φ* f + k • f` for some
`w k : ℂ`. -/
theorem isMinUncertaintyState_iff_exists_eq (b : HilbertBasis ℕ ℂ H) (f : H) :
    IsMinUncertaintyState b f ↔
      ‖f‖ = 1 ∧ ∃ (hf : f ∈ (numberOp b).domain) (w k : ℂ),
        numberOp b ⟨f, hf⟩ = w • (phaseOp b).adjoint f + k • f := by
  rw [isMinUncertaintyState_iff_exists_smul]
  refine and_congr_right fun hf_norm ↦ exists_congr fun hf ↦ exists_congr fun w ↦ ?_
  constructor
  · intro hsmul
    refine ⟨expectationUnbounded (numberOp b) f hf -
      w * starRingEnd ℂ (expectationBounded (phaseOp b) f), ?_⟩
    rw [sub_eq_iff_eq_add.mp hsmul]; module
  · rintro ⟨k, heq⟩
    have hk := eq_expectation_sub_of_numberOp_eq b hf_norm hf heq
    subst hk; rw [heq]; module

end Complete

end ExpectationVariance

/-! ### 6. Coherent Base Vectors, Shifted Coherent States, and Complete Classification -/

section CoherentClassification

private lemma summable_norm_pow_two_mul_div_factorial_sq (w : ℂ) :
    Summable (fun n : ℕ ↦ ‖w‖ ^ (2 * n) / (n.factorial : ℝ) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
    (Real.summable_pow_div_factorial (‖w‖ ^ 2))
  rw [pow_mul]
  have hfac1 : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)

private lemma memℓp_coherentSeq (w : ℂ) :
    Memℓp (fun n : ℕ ↦ w ^ n / (n.factorial : ℂ)) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  refine (summable_norm_pow_two_mul_div_factorial_sq w).congr fun n ↦ ?_
  rw [ENNReal.toReal_ofNat, Real.rpow_two, norm_div, norm_pow, Complex.norm_natCast, div_pow,
    ← pow_mul, mul_comm n 2]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The unnormalized base coherent vector `∑'_{n=0}^∞ (w^n / n!) • b n` in `H` associated with a
Hilbert basis `b : HilbertBasis ℕ ℂ H` and complex parameter `w : ℂ`. -/
def coherentBaseVec (b : HilbertBasis ℕ ℂ H) (w : ℂ) : H :=
  ∑' n : ℕ, (w ^ n / (n.factorial : ℂ)) • b n

theorem coherentBaseVec_def (b : HilbertBasis ℕ ℂ H) (w : ℂ) :
    coherentBaseVec b w = ∑' n : ℕ, (w ^ n / (n.factorial : ℂ)) • b n := rfl

/-- Norm-convergent series `∑_{n=0}^∞ (w^n / n!) • b n` for `coherentBaseVec b w`. -/
theorem hasSum_coherentBaseVec (b : HilbertBasis ℕ ℂ H) (w : ℂ) :
    HasSum (fun n : ℕ ↦ (w ^ n / (n.factorial : ℂ)) • b n) (coherentBaseVec b w) := by
  have h := b.hasSum_repr_symm ⟨fun n : ℕ ↦ w ^ n / (n.factorial : ℂ), memℓp_coherentSeq w⟩
  change HasSum (fun n : ℕ ↦ (w ^ n / (n.factorial : ℂ)) • b n) _ at h
  rwa [coherentBaseVec_def, h.tsum_eq]

@[simp]
theorem repr_coherentBaseVec (b : HilbertBasis ℕ ℂ H) (w : ℂ) (n : ℕ) :
    b.repr (coherentBaseVec b w) n = w ^ n / (n.factorial : ℂ) := by
  have h := b.hasSum_repr_symm ⟨fun k : ℕ ↦ w ^ k / (k.factorial : ℂ), memℓp_coherentSeq w⟩
  change HasSum (fun k : ℕ ↦ (w ^ k / (k.factorial : ℂ)) • b k) _ at h
  have heq : coherentBaseVec b w =
      b.repr.symm ⟨fun k : ℕ ↦ w ^ k / (k.factorial : ℂ), memℓp_coherentSeq w⟩ := by
    rw [coherentBaseVec_def, h.tsum_eq]
  rw [heq, LinearIsometryEquiv.apply_symm_apply]

/-- Every base coherent vector `coherentBaseVec b w` belongs to `(numberOp b).domain`. -/
theorem coherentBaseVec_mem_numberOp_domain (b : HilbertBasis ℕ ℂ H) (w : ℂ) :
    coherentBaseVec b w ∈ (numberOp b).domain := by
  rw [mem_numberOp_domain_iff, ← summable_nat_add_iff 1]
  refine ((summable_norm_pow_two_mul_div_factorial_sq w).mul_left (‖w‖ ^ 2)).congr fun n ↦ ?_
  have hinner : ⟪b (n + 1), coherentBaseVec b w⟫_ℂ = w ^ (n + 1) / ((n + 1).factorial : ℂ) := by
    simpa only [b.repr_apply_apply] using repr_coherentBaseVec b w (n + 1)
  rw [hinner, norm_div, norm_pow, Complex.norm_natCast, Nat.factorial_succ, Nat.cast_mul]
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hcancel :
      ((n + 1 : ℕ) : ℝ) * (‖w‖ ^ (n + 1) / (((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ))) =
        ‖w‖ * (‖w‖ ^ n / (n.factorial : ℝ)) := by rw [pow_succ']; field_simp [hn1]
  rw [hcancel, mul_pow, div_pow, ← pow_mul, mul_comm n 2]

/-- Squared norm formula `‖coherentBaseVec b w‖² = ∑'_{n=0}^∞ ‖w‖^(2n) / (n!)²`. -/
theorem norm_sq_coherentBaseVec (b : HilbertBasis ℕ ℂ H) (w : ℂ) :
    ‖coherentBaseVec b w‖ ^ 2 = ∑' n : ℕ, ‖w‖ ^ (2 * n) / (n.factorial : ℝ) ^ 2 := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hnorm := lp.norm_rpow_eq_tsum hp (b.repr (coherentBaseVec b w))
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] at hnorm
  rw [hnorm]
  exact tsum_congr fun n ↦ by
    rw [repr_coherentBaseVec, norm_div, norm_pow, Complex.norm_natCast, div_pow, ← pow_mul,
      mul_comm n 2]

section Complete

variable [CompleteSpace H]

/-- Every `coherentBaseVec b w` solves the operational equation `N g = w • Φ* g`. -/
theorem numberOp_coherentBaseVec (b : HilbertBasis ℕ ℂ H) (w : ℂ) :
    numberOp b ⟨coherentBaseVec b w, coherentBaseVec_mem_numberOp_domain b w⟩ =
      w • (phaseOp b).adjoint (coherentBaseVec b w) := by
  apply b.repr.injective; ext m
  rw [repr_numberOp, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  rcases m with _ | n
  · simp
  · rw [repr_coherentBaseVec, repr_phaseOp_adjoint_succ, repr_coherentBaseVec, Nat.factorial_succ,
      Nat.cast_mul, pow_succ']
    have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    field_simp [hn1]

/-- **Solution of the operational equation `N g = w • Φ* g`.** A vector `g : H` lies in
`(numberOp b).domain` and satisfies `N g = w • Φ* g` if and only if
`g = ⟪b 0, g⟫_ℂ • coherentBaseVec b w`. -/
theorem numberOp_eq_smul_phaseOp_adjoint_iff (b : HilbertBasis ℕ ℂ H) (w : ℂ) (g : H) :
    (∃ hg : g ∈ (numberOp b).domain, numberOp b ⟨g, hg⟩ = w • (phaseOp b).adjoint g) ↔
      g = ⟪b 0, g⟫_ℂ • coherentBaseVec b w := by
  constructor
  · rintro ⟨hg, heq⟩
    apply b.repr.injective; ext n
    rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, repr_coherentBaseVec]
    induction n with
    | zero => simp [b.repr_apply_apply]
    | succ n ih =>
      have hcoord := congrArg (fun u : H ↦ b.repr u (n + 1)) heq
      rw [repr_numberOp, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        repr_phaseOp_adjoint_succ, ih] at hcoord
      have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      apply mul_left_cancel₀ hn1
      rw [hcoord, Nat.factorial_succ, Nat.cast_mul, pow_succ']
      field_simp [hn1]
  · intro hg
    have hmem : g ∈ (numberOp b).domain :=
      hg ▸ Submodule.smul_mem _ _ (coherentBaseVec_mem_numberOp_domain b w)
    refine ⟨hmem, ?_⟩
    have hsub :
        (⟨g, hmem⟩ : (numberOp b).domain) =
          ⟪b 0, g⟫_ℂ • ⟨coherentBaseVec b w, coherentBaseVec_mem_numberOp_domain b w⟩ :=
      Subtype.ext hg
    rw [congrArg (numberOp b) hsub, LinearPMap.map_smul, numberOp_coherentBaseVec, smul_comm,
      ← map_smul, ← hg]

/-- The shifted coherent state `c • ((Φ*)^k (coherentBaseVec b w))` in `H` parametrized by
`w : ℂ`, shift order `k : ℕ`, and scalar `c : ℂ`. -/
def shiftedCoherentState (b : HilbertBasis ℕ ℂ H) (w : ℂ) (k : ℕ) (c : ℂ) : H :=
  c • (((phaseOp b).adjoint) ^ k) (coherentBaseVec b w)

theorem shiftedCoherentState_def (b : HilbertBasis ℕ ℂ H) (w : ℂ) (k : ℕ) (c : ℂ) :
    shiftedCoherentState b w k c = c • (((phaseOp b).adjoint) ^ k) (coherentBaseVec b w) := rfl

/-- Norm-convergent basis expansion
`shiftedCoherentState b w k c = ∑_{n=0}^∞ (c * (w^n / n!)) • b (n + k)`. -/
theorem hasSum_shiftedCoherentState (b : HilbertBasis ℕ ℂ H) (w : ℂ) (k : ℕ) (c : ℂ) :
    HasSum (fun n : ℕ ↦ (c * (w ^ n / (n.factorial : ℂ))) • b (n + k))
      (shiftedCoherentState b w k c) := by
  simpa only [map_smul, phaseOp_adjoint_pow_basis, smul_smul, ← shiftedCoherentState_def] using
    ((((phaseOp b).adjoint) ^ k).hasSum (hasSum_coherentBaseVec b w)).const_smul c

/-- Every shifted coherent state belongs to `(numberOp b).domain`. -/
theorem shiftedCoherentState_mem_numberOp_domain (b : HilbertBasis ℕ ℂ H) (w : ℂ) (k : ℕ)
    (c : ℂ) : shiftedCoherentState b w k c ∈ (numberOp b).domain :=
  Submodule.smul_mem _ c
    (phaseOp_adjoint_pow_mem_numberOp_domain b k (coherentBaseVec_mem_numberOp_domain b w))

/-- Squared norm formula
`‖shiftedCoherentState b w k c‖² = ‖c‖² * ∑'_{n=0}^∞ ‖w‖^(2n) / (n!)²`. -/
theorem norm_sq_shiftedCoherentState (b : HilbertBasis ℕ ℂ H) (w : ℂ) (k : ℕ) (c : ℂ) :
    ‖shiftedCoherentState b w k c‖ ^ 2 =
      ‖c‖ ^ 2 * ∑' n : ℕ, ‖w‖ ^ (2 * n) / (n.factorial : ℝ) ^ 2 := by
  rw [shiftedCoherentState_def, norm_smul, mul_pow, norm_phaseOp_adjoint_pow_apply,
    norm_sq_coherentBaseVec]

/-- Every shifted coherent state `f = shiftedCoherentState b w k c` satisfies the eigenvalue-shift
equation `N f = w • Φ* f + (k : ℂ) • f`. -/
theorem numberOp_shiftedCoherentState (b : HilbertBasis ℕ ℂ H) (w : ℂ) (k : ℕ) (c : ℂ) :
    numberOp b ⟨shiftedCoherentState b w k c, shiftedCoherentState_mem_numberOp_domain b w k c⟩ =
      w • (phaseOp b).adjoint (shiftedCoherentState b w k c) +
        (k : ℂ) • shiftedCoherentState b w k c := by
  have hsub :
      (⟨shiftedCoherentState b w k c,
          shiftedCoherentState_mem_numberOp_domain b w k c⟩ : (numberOp b).domain) =
        c • ⟨(((phaseOp b).adjoint) ^ k) (coherentBaseVec b w),
          phaseOp_adjoint_pow_mem_numberOp_domain b k (coherentBaseVec_mem_numberOp_domain b w)⟩ :=
    rfl
  have hcomm_pow :
      (((phaseOp b).adjoint) ^ k) ((phaseOp b).adjoint (coherentBaseVec b w)) =
        (phaseOp b).adjoint ((((phaseOp b).adjoint) ^ k) (coherentBaseVec b w)) := by
    rw [← clm_pow_succ'_apply, clm_pow_succ_apply]
  rw [congrArg (numberOp b) hsub, LinearPMap.map_smul,
    numberOp_phaseOp_adjoint_pow b k (coherentBaseVec_mem_numberOp_domain b w),
    numberOp_coherentBaseVec, map_add, map_smul, map_smul, hcomm_pow, smul_add, smul_comm c w,
    ← map_smul, smul_comm c (k : ℂ), shiftedCoherentState_def]

private lemma exists_nat_eq_of_numberOp_eq (b : HilbertBasis ℕ ℂ H) {f : H} (hf_ne : f ≠ 0)
    (hf : f ∈ (numberOp b).domain) {w κ : ℂ}
    (heq : numberOp b ⟨f, hf⟩ = w • (phaseOp b).adjoint f + κ • f) :
    ∃ k : ℕ, κ = (k : ℂ) := by
  by_contra hnot; push Not at hnot
  apply hf_ne; apply b.repr.injective; ext m
  rw [map_zero, lp.coeFn_zero, Pi.zero_apply]
  induction m with
  | zero =>
    have h0 := congrArg (fun u : H ↦ b.repr u 0) heq
    simp only [repr_numberOp, Nat.cast_zero, zero_mul, map_add, map_smul, lp.coeFn_add,
      lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, repr_phaseOp_adjoint_zero, mul_zero,
      zero_add] at h0
    exact (mul_eq_zero.mp h0.symm).resolve_left (by simpa using hnot 0)
  | succ m ih =>
    have hm := congrArg (fun u : H ↦ b.repr u (m + 1)) heq
    simp only [repr_numberOp, map_add, map_smul, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, repr_phaseOp_adjoint_succ, ih, mul_zero, zero_add] at hm
    have hsub : (((m + 1 : ℕ) : ℂ) - κ) * b.repr f (m + 1) = 0 := by linear_combination hm
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (hnot (m + 1)).symm)

private lemma repr_eq_zero_of_lt_of_numberOp_eq (b : HilbertBasis ℕ ℂ H) {f : H}
    (hf : f ∈ (numberOp b).domain) {w : ℂ} {k : ℕ}
    (heq : numberOp b ⟨f, hf⟩ = w • (phaseOp b).adjoint f + (k : ℂ) • f) :
    ∀ m < k, b.repr f m = 0 := by
  intro m; induction m with
  | zero =>
    intro hk
    have h0 := congrArg (fun u : H ↦ b.repr u 0) heq
    simp only [repr_numberOp, Nat.cast_zero, zero_mul, map_add, map_smul, lp.coeFn_add,
      lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, repr_phaseOp_adjoint_zero, mul_zero,
      zero_add] at h0
    exact (mul_eq_zero.mp h0.symm).resolve_left (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk))
  | succ m ih =>
    intro hmk
    have hm0 : b.repr f m = 0 := ih (Nat.lt_of_succ_lt hmk)
    have hm := congrArg (fun u : H ↦ b.repr u (m + 1)) heq
    simp only [repr_numberOp, map_add, map_smul, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, repr_phaseOp_adjoint_succ, hm0, mul_zero, zero_add] at hm
    have hsub : (((m + 1 : ℕ) : ℂ) - (k : ℂ)) * b.repr f (m + 1) = 0 := by linear_combination hm
    have hne : ((m + 1 : ℕ) : ℂ) - (k : ℂ) ≠ 0 := by
      rw [sub_ne_zero]; exact_mod_cast Nat.ne_of_lt hmk
    exact (mul_eq_zero.mp hsub).resolve_left hne

/-- **Complete classification of minimum number-phase uncertainty states.** A vector `f : H` is a
minimum uncertainty state for `(numberOp b, phaseOp b)` if and only if there exist `w : ℂ`,
`k : ℕ`, and `c : ℂ` satisfying the unit-norm normalization
`‖c‖² * ∑'_{n=0}^∞ ‖w‖^(2n) / (n!)² = 1` such that `f = shiftedCoherentState b w k c`. -/
theorem isMinUncertaintyState_iff_shiftedCoherentState (b : HilbertBasis ℕ ℂ H) (f : H) :
    IsMinUncertaintyState b f ↔
      ∃ (w : ℂ) (k : ℕ) (c : ℂ),
        ‖c‖ ^ 2 * (∑' n : ℕ, ‖w‖ ^ (2 * n) / (n.factorial : ℝ) ^ 2) = 1 ∧
          f = shiftedCoherentState b w k c := by
  rw [isMinUncertaintyState_iff_exists_eq]
  constructor
  · rintro ⟨hf_norm, hf, w, κ, heq⟩
    have hf_ne : f ≠ 0 := norm_ne_zero_iff.mp (by rw [hf_norm]; exact one_ne_zero)
    obtain ⟨k, rfl⟩ := exists_nat_eq_of_numberOp_eq b hf_ne hf heq
    have hvanish := repr_eq_zero_of_lt_of_numberOp_eq b hf heq
    set g : H := ((phaseOp b) ^ k) f
    have hg_dom : g ∈ (numberOp b).domain := phaseOp_pow_mem_numberOp_domain b k hf
    have hfg : f = (((phaseOp b).adjoint) ^ k) g := by
      apply b.repr.injective; ext m
      by_cases hmk : m < k
      · rw [hvanish m hmk, repr_phaseOp_adjoint_pow_of_lt b hmk]
      · rw [(Nat.sub_add_cancel (Nat.le_of_not_lt hmk)).symm, repr_phaseOp_adjoint_pow_add,
          repr_phaseOp_pow]
    have hNg : numberOp b ⟨g, hg_dom⟩ = w • (phaseOp b).adjoint g := by
      have hsub_eq :
          (⟨f, hf⟩ : (numberOp b).domain) =
            ⟨(((phaseOp b).adjoint) ^ k) g, phaseOp_adjoint_pow_mem_numberOp_domain b k hg_dom⟩ :=
        Subtype.ext hfg
      have hpow_comm :
          (phaseOp b).adjoint ((((phaseOp b).adjoint) ^ k) g) =
            (((phaseOp b).adjoint) ^ k) ((phaseOp b).adjoint g) := by
        rw [← clm_pow_succ_apply, clm_pow_succ'_apply]
      have hlhs :
          (((phaseOp b).adjoint) ^ k) (numberOp b ⟨g, hg_dom⟩ + (k : ℂ) • g) =
            (((phaseOp b).adjoint) ^ k) (w • (phaseOp b).adjoint g + (k : ℂ) • g) := by
        calc
          (((phaseOp b).adjoint) ^ k) (numberOp b ⟨g, hg_dom⟩ + (k : ℂ) • g) =
              numberOp b ⟨f, hf⟩ := by rw [hsub_eq, numberOp_phaseOp_adjoint_pow]
          _ = w • (phaseOp b).adjoint f + (k : ℂ) • f := heq
          _ = w • (phaseOp b).adjoint ((((phaseOp b).adjoint) ^ k) g) +
                (k : ℂ) • (((phaseOp b).adjoint) ^ k) g := by rw [← hfg]
          _ = (((phaseOp b).adjoint) ^ k) (w • (phaseOp b).adjoint g + (k : ℂ) • g) := by
                rw [hpow_comm, map_add, map_smul, map_smul]
      have hinj : Function.Injective (((phaseOp b).adjoint) ^ k) := fun u v huv ↦ by
        have h0 : ‖(((phaseOp b).adjoint) ^ k) (u - v)‖ = 0 := by
          rw [map_sub, huv, sub_self, norm_zero]
        rwa [norm_phaseOp_adjoint_pow_apply, norm_eq_zero, sub_eq_zero] at h0
      exact add_right_cancel (hinj hlhs)
    have hg_eq : g = ⟪b 0, g⟫_ℂ • coherentBaseVec b w :=
      (numberOp_eq_smul_phaseOp_adjoint_iff b w g).mp ⟨hg_dom, hNg⟩
    set c : ℂ := ⟪b 0, g⟫_ℂ
    have hf_shifted : f = shiftedCoherentState b w k c := by
      rw [hfg, hg_eq, map_smul, shiftedCoherentState_def]
    refine ⟨w, k, c, ?_, hf_shifted⟩
    rw [← norm_sq_shiftedCoherentState b w k c, ← hf_shifted, hf_norm, one_pow]
  · rintro ⟨w, k, c, hc, rfl⟩
    have hnorm : ‖shiftedCoherentState b w k c‖ = 1 :=
      (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
        (by rw [norm_sq_shiftedCoherentState, hc, one_pow])
    exact ⟨hnorm, shiftedCoherentState_mem_numberOp_domain b w k c, w, (k : ℂ),
      numberOp_shiftedCoherentState b w k c⟩

/-- **Consistency identity** `⟨N⟩_f - w * conj(⟨Φ⟩_f) = k` for every unit-norm shifted coherent
state `f = shiftedCoherentState b w k c`. -/
theorem expectation_shiftedCoherentState_sub (b : HilbertBasis ℕ ℂ H) (w : ℂ) (k : ℕ) {c : ℂ}
    (hc : ‖c‖ ^ 2 * (∑' n : ℕ, ‖w‖ ^ (2 * n) / (n.factorial : ℝ) ^ 2) = 1) :
    expectationUnbounded (numberOp b) (shiftedCoherentState b w k c)
        (shiftedCoherentState_mem_numberOp_domain b w k c) -
      w * starRingEnd ℂ (expectationBounded (phaseOp b) (shiftedCoherentState b w k c)) =
      (k : ℂ) := by
  have hnorm : ‖shiftedCoherentState b w k c‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [norm_sq_shiftedCoherentState, hc, one_pow])
  exact (eq_expectation_sub_of_numberOp_eq b hnorm
    (shiftedCoherentState_mem_numberOp_domain b w k c)
    (numberOp_shiftedCoherentState b w k c)).symm

end Complete

end CoherentClassification

end Papers.arxiv_2307_07152

end
