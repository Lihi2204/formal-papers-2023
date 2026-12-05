module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giancarlo Benettin, Giuseppe Orsatti,
   Antonio Ponno, "On the role of the Integrable Toda model in one-dimensional molecular
   dynamics", arXiv:2307.00596 (v1), https://arxiv.org/abs/2307.00596v1, DOI:
   https://doi.org/10.1007/s10955-023-03147-x. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00596.Defs
public import Papers.arxiv_2307_00596.SymplecticValence

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Dynamics.Flow.Variational

/-!
# Fixed-Ends Nearest-Neighbor Particle Chains and Two-Step Canonical Normalization

Formalization of the fixed-ends nearest-neighbor particle chain Hamiltonian on
`ChainPhaseSpace N` and its two-step canonical normalization (crystal-displacement/time rescaling
followed by amplitude rescaling to `lambdaNormalForm`), including both global and collision-free
bond-wise trajectory equivalences, from Giancarlo Benettin, Giuseppe Orsatti, and Antonio Ponno,
*On the role of the integrable Toda model in one-dimensional molecular dynamics*
(`arXiv:2307.00596v1`), Section 2.3.

## Main declarations

- **Chain phase space and Hamiltonians**: `ChainPhaseSpace`, `fixedEndsRawHamiltonian`,
  `extendZeroEnds`, `extendFixedEndsPos`, `fixedEndsChainHamiltonian`,
  `normalizedChainHamiltonian`, `differentiable_fixedEndsChainHamiltonian`,
  `differentiableAt_fixedEndsChainHamiltonian_of_bonds`,
  `differentiableAt_normalizedChainHamiltonian_of_bonds`.
- **Two-step canonical normalization**: `chainStep1Map`, `chainStep2Map`,
  `isCanonicalWithValence_chainStep1Map`, `fixedEndsChainHamiltonian_chainStep1Map`,
  `hasDerivAt_chainStep1Map_iff`, `isCanonicalWithValence_chainStep2Map`,
  `normalizedChainHamiltonian_chainStep2Map`, `hasDerivAt_chainStep2Map_iff`,
  `isCanonicalWithValence_chainStep1Map_comp_chainStep2Map`,
  `fixedEndsChainHamiltonian_chainStep1Map_chainStep2Map`,
  `hasDerivAt_chainStep1Map_chainStep2Map_iff`,
  `fixedEndsChainHamiltonian_canonical_lambdaNormalForm`,
  `hasDerivAt_chainNormalization_lambdaNormalForm_iff`.
- **Pairwise-to-chain uniform bounds**: `abs_normalizedChainHamiltonian_sub_le`,
  `isBounded_bondStrains_of_isBounded`.

## Source correspondence (`role_of_toda.tex`, `arXiv:2307.00596v1`)

- Section 2.3 (, , lines 495–545): fixed-ends chain
  Hamiltonian `H(x, p)`, Step 1 canonical transformation to `K(Q, P)` with valence
  `a^2 \sqrt{m \Phi''(a)}`, and Step 2 canonical transformation to `\mathcal{H}(\zeta, \eta)`
  with valence `w^2`.

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology
open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2307_00596

section FixedEndsChain

/-- Interior phase space `(Q, P)` of a nearest-neighbor chain of `N` bonds (`N - 1` movable
interior particles with fixed endpoints `0` and `N`). -/
abbrev ChainPhaseSpace (N : ℕ) : Type :=
  EuclideanSpace ℝ (Fin (N - 1)) × EuclideanSpace ℝ (Fin (N - 1))

/-- Raw `(N + 1)`-particle nearest-neighbor chain Hamiltonian
`H(x, p) = ∑_{i = 0}^{N - 1} (p_i² / (2m) + f(x_{i + 1} - x_i))`. -/
noncomputable def fixedEndsRawHamiltonian (mass : ℝ) (f : ℝ → ℝ) (N : ℕ)
    (x p : Fin (N + 1) → ℝ) : ℝ :=
  ∑ i : Fin N, ((p i.castSucc) ^ 2 / (2 * mass) + f (x i.succ - x i.castSucc))

theorem fixedEndsRawHamiltonian_def (mass : ℝ) (f : ℝ → ℝ) (N : ℕ)
    (x p : Fin (N + 1) → ℝ) :
    fixedEndsRawHamiltonian mass f N x p =
      ∑ i : Fin N, ((p i.castSucc) ^ 2 / (2 * mass) + f (x i.succ - x i.castSucc)) := by rfl

/-- Extend an interior vector `Q ∈ ℝ^{N - 1}` by `0` at both endpoints `i = 0` and `i = N`. -/
def extendZeroEnds (N : ℕ) (Q : EuclideanSpace ℝ (Fin (N - 1))) (i : Fin (N + 1)) : ℝ :=
  if h0 : (i : ℕ) = 0 then 0
  else if hN : (i : ℕ) = N then 0
  else Q.ofLp ⟨(i : ℕ) - 1, by omega⟩

theorem extendZeroEnds_def (N : ℕ) (Q : EuclideanSpace ℝ (Fin (N - 1))) (i : Fin (N + 1)) :
    extendZeroEnds N Q i =
      if h0 : (i : ℕ) = 0 then 0
      else if hN : (i : ℕ) = N then 0
      else Q.ofLp ⟨(i : ℕ) - 1, by omega⟩ := by rfl

@[simp]
theorem extendZeroEnds_zero (N : ℕ) (Q : EuclideanSpace ℝ (Fin (N - 1))) :
    extendZeroEnds N Q 0 = 0 := by simp [extendZeroEnds]

@[simp]
theorem extendZeroEnds_last (N : ℕ) (Q : EuclideanSpace ℝ (Fin (N - 1))) :
    extendZeroEnds N Q (Fin.last N) = 0 := by
  by_cases h0 : N = 0 <;> simp [extendZeroEnds, h0]

@[simp]
theorem extendZeroEnds_smul (N : ℕ) (c : ℝ) (Q : EuclideanSpace ℝ (Fin (N - 1)))
    (i : Fin (N + 1)) :
    extendZeroEnds N (c • Q) i = c * extendZeroEnds N Q i := by
  unfold extendZeroEnds
  split_ifs <;> simp

/-- Extend interior particle positions `xInt ∈ ℝ^{N - 1}` by fixed zero-pressure boundary values
`x_0 = 0` and `x_N = N * a`. -/
def extendFixedEndsPos (a : ℝ) (N : ℕ) (xInt : EuclideanSpace ℝ (Fin (N - 1)))
    (i : Fin (N + 1)) : ℝ :=
  if h0 : (i : ℕ) = 0 then 0
  else if hN : (i : ℕ) = N then (N : ℝ) * a
  else xInt.ofLp ⟨(i : ℕ) - 1, by omega⟩

theorem extendFixedEndsPos_def (a : ℝ) (N : ℕ) (xInt : EuclideanSpace ℝ (Fin (N - 1)))
    (i : Fin (N + 1)) :
    extendFixedEndsPos a N xInt i =
      if h0 : (i : ℕ) = 0 then 0
      else if hN : (i : ℕ) = N then (N : ℝ) * a
      else xInt.ofLp ⟨(i : ℕ) - 1, by omega⟩ := by rfl

@[simp]
theorem extendFixedEndsPos_zero (a : ℝ) (N : ℕ) (xInt : EuclideanSpace ℝ (Fin (N - 1))) :
    extendFixedEndsPos a N xInt 0 = 0 := by simp [extendFixedEndsPos]

@[simp]
theorem extendFixedEndsPos_last (a : ℝ) {N : ℕ} (hN : 1 ≤ N)
    (xInt : EuclideanSpace ℝ (Fin (N - 1))) :
    extendFixedEndsPos a N xInt (Fin.last N) = (N : ℝ) * a := by
  have h0 : N ≠ 0 := by omega
  simp [extendFixedEndsPos, h0]

/-- Extending the crystal-displaced interior coordinates `a * ((k + 1) + Q_k)` by fixed endpoints
`x_0 = 0` and `x_N = N * a` recovers `a * (i + Q_i)` across all `i = 0, ..., N`. -/
theorem extendFixedEndsPos_affine_eq (a : ℝ) (N : ℕ)
    (Q : EuclideanSpace ℝ (Fin (N - 1))) (i : Fin (N + 1)) :
    extendFixedEndsPos a N
        (WithLp.toLp 2 fun k : Fin (N - 1) ↦ a * (((k : ℕ) + 1 : ℝ) + Q.ofLp k)) i =
      a * ((i : ℕ) + extendZeroEnds N Q i) := by
  unfold extendFixedEndsPos extendZeroEnds
  split_ifs with h0 hN'
  · simp [h0]
  · simp [hN', mul_comm]
  · have hi1 : ((i : ℕ) - 1 : ℕ) + 1 = (i : ℕ) := by omega
    have hcast : (((i : ℕ) - 1 : ℕ) : ℝ) + 1 = (i : ℕ) := by exact_mod_cast hi1
    simp [hcast]

/-- Reduced Hamiltonian on `ChainPhaseSpace N` for a fixed-ends chain of `N` bonds with particle
mass `mass`, lattice spacing `a` (`L = N * a`), and pair potential `f`. -/
noncomputable def fixedEndsChainHamiltonian (mass a : ℝ) (f : ℝ → ℝ) (N : ℕ)
    (z : ChainPhaseSpace N) : ℝ :=
  fixedEndsRawHamiltonian mass f N (extendFixedEndsPos a N z.1) (extendZeroEnds N z.2)

theorem fixedEndsChainHamiltonian_def (mass a : ℝ) (f : ℝ → ℝ) (N : ℕ) (z : ChainPhaseSpace N) :
    fixedEndsChainHamiltonian mass a f N z =
      fixedEndsRawHamiltonian mass f N (extendFixedEndsPos a N z.1) (extendZeroEnds N z.2) := by rfl

/-- Dimensionless normalized chain Hamiltonian on `ChainPhaseSpace N` with unit mass and zero
boundary conditions `Q_0 = Q_N = 0`, `P_0 = P_N = 0`. -/
noncomputable def normalizedChainHamiltonian (V : ℝ → ℝ) (N : ℕ) (z : ChainPhaseSpace N) : ℝ :=
  fixedEndsRawHamiltonian 1 V N (extendZeroEnds N z.1) (extendZeroEnds N z.2)

theorem normalizedChainHamiltonian_def (V : ℝ → ℝ) (N : ℕ) (z : ChainPhaseSpace N) :
    normalizedChainHamiltonian V N z =
      fixedEndsRawHamiltonian 1 V N (extendZeroEnds N z.1) (extendZeroEnds N z.2) := by rfl

private lemma differentiable_extendZeroEnds (N : ℕ) (i : Fin (N + 1)) :
    Differentiable ℝ (fun Q : EuclideanSpace ℝ (Fin (N - 1)) ↦ extendZeroEnds N Q i) := by
  unfold extendZeroEnds
  split_ifs
  · exact differentiable_const 0
  · exact differentiable_const 0
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (⟨(i : ℕ) - 1, by omega⟩ : Fin (N - 1))).differentiable

private lemma differentiable_extendFixedEndsPos (a : ℝ) (N : ℕ) (i : Fin (N + 1)) :
    Differentiable ℝ (fun xInt : EuclideanSpace ℝ (Fin (N - 1)) ↦
      extendFixedEndsPos a N xInt i) := by
  unfold extendFixedEndsPos
  split_ifs
  · exact differentiable_const 0
  · exact differentiable_const ((N : ℝ) * a)
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (⟨(i : ℕ) - 1, by omega⟩ : Fin (N - 1))).differentiable

/-- If the pair potential `f` is differentiable, then `fixedEndsChainHamiltonian mass a f N` is
differentiable on `ChainPhaseSpace N`. -/
theorem differentiable_fixedEndsChainHamiltonian (mass a : ℝ) {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) (N : ℕ) :
    Differentiable ℝ (fixedEndsChainHamiltonian mass a f N) := by
  unfold fixedEndsChainHamiltonian fixedEndsRawHamiltonian
  refine Differentiable.fun_sum fun i _ ↦ ?_
  have hg : Differentiable ℝ (fun z : ChainPhaseSpace N ↦ extendZeroEnds N z.2 i.castSucc) :=
    (differentiable_extendZeroEnds N i.castSucc).comp (differentiable_snd (𝕜 := ℝ))
  have hp : Differentiable ℝ (fun z : ChainPhaseSpace N ↦
      (extendZeroEnds N z.2 i.castSucc) ^ 2 / (2 * mass)) := by
    simpa [div_eq_inv_mul] using (hg.pow 2).const_mul (2 * mass)⁻¹
  have hx : Differentiable ℝ (fun z : ChainPhaseSpace N ↦
      f (extendFixedEndsPos a N z.1 i.succ - extendFixedEndsPos a N z.1 i.castSucc)) :=
    hf.comp (((differentiable_extendFixedEndsPos a N i.succ).comp
      (differentiable_fst (𝕜 := ℝ))).sub
      ((differentiable_extendFixedEndsPos a N i.castSucc).comp (differentiable_fst (𝕜 := ℝ))))
  exact hp.add hx

/-- If the normalized pair potential `V` is differentiable, then `normalizedChainHamiltonian V N`
is differentiable on `ChainPhaseSpace N`. -/
theorem differentiable_normalizedChainHamiltonian {V : ℝ → ℝ} (hV : Differentiable ℝ V) (N : ℕ) :
    Differentiable ℝ (normalizedChainHamiltonian V N) := by
  have heq : normalizedChainHamiltonian V N = fixedEndsChainHamiltonian 1 0 V N := by
    ext z
    have h0 : extendFixedEndsPos 0 N z.1 = extendZeroEnds N z.1 := by
      ext i
      simp [extendFixedEndsPos, extendZeroEnds]
    simp [normalizedChainHamiltonian, fixedEndsChainHamiltonian, h0]
  rw [heq]
  exact differentiable_fixedEndsChainHamiltonian 1 0 hV N

/-- **Step 1 affine map** sending dimensionless displacements and momenta `(Q, P)` to physical
interior coordinates `x_k = a * ((k + 1) + Q_k)` and `p_k = a * √(mass * f2) * P_k`. -/
noncomputable def chainStep1Map (mass a f2 : ℝ) (N : ℕ) (z : ChainPhaseSpace N) :
    ChainPhaseSpace N :=
  (WithLp.toLp 2 (fun k : Fin (N - 1) ↦ a * ((k : ℕ) + 1 : ℝ)) + a • z.1,
    (a * Real.sqrt (mass * f2)) • z.2)

theorem chainStep1Map_def (mass a f2 : ℝ) (N : ℕ) (z : ChainPhaseSpace N) :
    chainStep1Map mass a f2 N z =
      (WithLp.toLp 2 (fun k : Fin (N - 1) ↦ a * ((k : ℕ) + 1 : ℝ)) + a • z.1,
        (a * Real.sqrt (mass * f2)) • z.2) := by rfl

@[simp]
theorem chainStep1Map_fst_ofLp (mass a f2 : ℝ) (N : ℕ) (z : ChainPhaseSpace N)
    (k : Fin (N - 1)) :
    (chainStep1Map mass a f2 N z).1.ofLp k = a * (((k : ℕ) + 1 : ℝ) + z.1.ofLp k) := by
  simp [chainStep1Map, mul_add]

@[simp]
theorem chainStep1Map_snd_ofLp (mass a f2 : ℝ) (N : ℕ) (z : ChainPhaseSpace N)
    (k : Fin (N - 1)) :
    (chainStep1Map mass a f2 N z).2.ofLp k = a * Real.sqrt (mass * f2) * z.2.ofLp k := by
  simp [chainStep1Map]

/-- **Step 2 linear rescaling map** sending `(ζ, η)` to `(w • ζ, w • η)`. -/
def chainStep2Map (w : ℝ) (N : ℕ) (z : ChainPhaseSpace N) : ChainPhaseSpace N :=
  (w • z.1, w • z.2)

theorem chainStep2Map_def (w : ℝ) (N : ℕ) (z : ChainPhaseSpace N) :
    chainStep2Map w N z = (w • z.1, w • z.2) := by rfl

@[simp]
theorem chainStep2Map_fst (w : ℝ) (N : ℕ) (z : ChainPhaseSpace N) :
    (chainStep2Map w N z).1 = w • z.1 := by rfl

@[simp]
theorem chainStep2Map_snd (w : ℝ) (N : ℕ) (z : ChainPhaseSpace N) :
    (chainStep2Map w N z).2 = w • z.2 := by rfl

/-- Step 1 of the chain normalization is canonical with valence `a ^ 2 * √(mass * f2)`. -/
theorem isCanonicalWithValence_chainStep1Map (mass a f2 : ℝ) (N : ℕ) :
    IsCanonicalWithValence TauCeti.stdSymplecticForm TauCeti.stdSymplecticForm
      (a ^ 2 * Real.sqrt (mass * f2)) (chainStep1Map mass a f2 N) := by
  have h := isCanonicalWithValence_affineRescale (V := EuclideanSpace ℝ (Fin (N - 1)))
    (WithLp.toLp 2 (fun k : Fin (N - 1) ↦ a * ((k : ℕ) + 1 : ℝ))) 0 a (a * Real.sqrt (mass * f2))
  have heq : (fun z : ChainPhaseSpace N ↦
      (WithLp.toLp 2 (fun k : Fin (N - 1) ↦ a * ((k : ℕ) + 1 : ℝ)) + a • z.1,
        0 + (a * Real.sqrt (mass * f2)) • z.2)) = chainStep1Map mass a f2 N := by
    ext z <;> simp [chainStep1Map]
  have hval : a * (a * Real.sqrt (mass * f2)) = a ^ 2 * Real.sqrt (mass * f2) := by ring
  rwa [heq, hval] at h

/-- **Step 1 Energy Identity.** Under `chainStep1Map`, the physical fixed-ends chain Hamiltonian
equals `a² f2 * K(Q, P) + N * f(a)`. -/
theorem fixedEndsChainHamiltonian_chainStep1Map {mass a f2 : ℝ} (f : ℝ → ℝ) (N : ℕ)
    (hmass : 0 < mass) (ha : a ≠ 0) (hf2 : 0 < f2) (z : ChainPhaseSpace N) :
    fixedEndsChainHamiltonian mass a f N (chainStep1Map mass a f2 N z) =
      a ^ 2 * f2 *
        normalizedChainHamiltonian (fun δ ↦ (f (a * (1 + δ)) - f a) / (a ^ 2 * f2)) N z +
      (N : ℝ) * f a := by
  have hsq : Real.sqrt (mass * f2) ^ 2 = mass * f2 := Real.sq_sqrt (mul_nonneg hmass.le hf2.le)
  have hm0 : mass ≠ 0 := hmass.ne'
  have haf2 : a ^ 2 * f2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 ha) hf2.ne'
  have hx_eq : extendFixedEndsPos a N (chainStep1Map mass a f2 N z).1 =
      fun i : Fin (N + 1) ↦ a * ((i : ℕ) + extendZeroEnds N z.1 i) := by
    ext i
    have hfst : (chainStep1Map mass a f2 N z).1 =
        WithLp.toLp 2 (fun k : Fin (N - 1) ↦ a * (((k : ℕ) + 1 : ℝ) + z.1.ofLp k)) := by
      ext k
      simp [chainStep1Map, mul_add]
    rw [hfst, extendFixedEndsPos_affine_eq a N z.1 i]
  unfold fixedEndsChainHamiltonian normalizedChainHamiltonian fixedEndsRawHamiltonian
  rw [hx_eq, chainStep1Map_def, Finset.mul_sum]
  have hconst : (N : ℝ) * f a = ∑ _i : Fin N, f a := by simp
  rw [hconst, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [extendZeroEnds_smul]
  have hsucc : ((i.succ : ℕ) : ℝ) = (i : ℕ) + 1 := by simp
  have hcast : ((i.castSucc : ℕ) : ℝ) = (i : ℕ) := by simp
  have hbond : a * (((i.succ : ℕ) : ℝ) + extendZeroEnds N z.1 i.succ) -
      a * (((i.castSucc : ℕ) : ℝ) + extendZeroEnds N z.1 i.castSucc) =
      a * (1 + (extendZeroEnds N z.1 i.succ - extendZeroEnds N z.1 i.castSucc)) := by
    rw [hsucc, hcast]; ring
  have hkin : (a * Real.sqrt (mass * f2) * extendZeroEnds N z.2 i.castSucc) ^ 2 / (2 * mass) =
      a ^ 2 * f2 * (extendZeroEnds N z.2 i.castSucc ^ 2 / (2 * 1)) := by
    calc
      (a * Real.sqrt (mass * f2) * extendZeroEnds N z.2 i.castSucc) ^ 2 / (2 * mass)
        = a ^ 2 * Real.sqrt (mass * f2) ^ 2 * extendZeroEnds N z.2 i.castSucc ^ 2 /
            (2 * mass) := by ring
      _ = a ^ 2 * (mass * f2) * extendZeroEnds N z.2 i.castSucc ^ 2 / (2 * mass) := by rw [hsq]
      _ = a ^ 2 * f2 * (extendZeroEnds N z.2 i.castSucc ^ 2 / (2 * 1)) := by field_simp
  rw [hbond, hkin]
  field_simp
  ring

private noncomputable def chainStep1Inv (mass a f2 : ℝ) (N : ℕ) (z : ChainPhaseSpace N) :
    ChainPhaseSpace N :=
  (a⁻¹ • (z.1 - WithLp.toLp 2 (fun k : Fin (N - 1) ↦ a * ((k : ℕ) + 1 : ℝ))),
    (a * Real.sqrt (mass * f2))⁻¹ • z.2)

private lemma differentiable_chainStep1Inv (mass a f2 : ℝ) (N : ℕ) :
    Differentiable ℝ (chainStep1Inv mass a f2 N) := by
  have h1 : Differentiable ℝ (fun z : ChainPhaseSpace N ↦ z.1) := differentiable_fst
  have h2 : Differentiable ℝ (fun z : ChainPhaseSpace N ↦ z.2) := differentiable_snd
  exact ((h1.sub_const _).const_smul a⁻¹).prodMk
    (h2.const_smul (a * Real.sqrt (mass * f2))⁻¹)

private lemma leftInverse_chainStep1Inv {mass a f2 : ℝ} (hmass : 0 < mass) (ha : a ≠ 0)
    (hf2 : 0 < f2) (N : ℕ) :
    Function.LeftInverse (chainStep1Inv mass a f2 N) (chainStep1Map mass a f2 N) := by
  have hsmf : Real.sqrt (mass * f2) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hmass hf2)).ne'
  intro z
  ext k
  · simp only [chainStep1Inv, chainStep1Map, WithLp.ofLp_smul, WithLp.ofLp_sub, WithLp.ofLp_add,
      Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
    field_simp
    ring
  · simp only [chainStep1Inv, chainStep1Map, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    field_simp

/-- **Step 1 Hamilton's Equations Equivalence.** Under `t = √(mass / f2) * τ`, `γ` solves
Hamilton's equations for the Step 1 normalized chain `K` if and only if
`t ↦ chainStep1Map mass a f2 N (γ (t / √(mass / f2)))` solves Hamilton's equations for
`fixedEndsChainHamiltonian mass a f N`. -/
theorem hasDerivAt_chainStep1Map_iff {mass a f2 : ℝ} {f : ℝ → ℝ} (N : ℕ)
    (hf : Differentiable ℝ f) (hmass : 0 < mass) (ha : a ≠ 0) (hf2 : 0 < f2)
    (γ : ℝ → ChainPhaseSpace N) :
    (∀ τ, HasDerivAt γ
        (TauCeti.stdSymplecticForm.hamiltonianVectorField
          (normalizedChainHamiltonian (fun δ ↦ (f (a * (1 + δ)) - f a) / (a ^ 2 * f2)) N)
          (γ τ)) τ) ↔
      (∀ t, HasDerivAt (fun t ↦ chainStep1Map mass a f2 N (γ (t / Real.sqrt (mass / f2))))
        (TauCeti.stdSymplecticForm.hamiltonianVectorField (fixedEndsChainHamiltonian mass a f N)
          (chainStep1Map mass a f2 N (γ (t / Real.sqrt (mass / f2))))) t) := by
  have hν : a ^ 2 * Real.sqrt (mass * f2) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 ha) (Real.sqrt_pos.mpr (mul_pos hmass hf2)).ne'
  have hσμ : Real.sqrt (mass / f2) * (a ^ 2 * f2) = a ^ 2 * Real.sqrt (mass * f2) := by
    rw [Real.sqrt_div hmass.le, Real.sqrt_mul hmass.le]
    have hsf2 : Real.sqrt f2 ≠ 0 := (Real.sqrt_pos.mpr hf2).ne'
    have hsqf2 : Real.sqrt f2 ^ 2 = f2 := Real.sq_sqrt hf2.le
    calc
      Real.sqrt mass / Real.sqrt f2 * (a ^ 2 * f2)
        = Real.sqrt mass / Real.sqrt f2 * (a ^ 2 * Real.sqrt f2 ^ 2) := by rw [hsqf2]
      _ = a ^ 2 * (Real.sqrt mass * Real.sqrt f2) := by field_simp
  exact (isCanonicalWithValence_chainStep1Map mass a f2 N).hasDerivAt_iff_of_leftInverse
    hν rfl (differentiable_chainStep1Inv mass a f2 N)
    (leftInverse_chainStep1Inv hmass ha hf2 N)
    (differentiable_fixedEndsChainHamiltonian mass a hf N)
    (fixedEndsChainHamiltonian_chainStep1Map f N hmass ha hf2) hσμ

/-- Step 2 of the chain normalization is canonical with valence `w ^ 2`. -/
theorem isCanonicalWithValence_chainStep2Map (w : ℝ) (N : ℕ) :
    IsCanonicalWithValence TauCeti.stdSymplecticForm TauCeti.stdSymplecticForm
      (w ^ 2) (chainStep2Map w N) := by
  have h := isCanonicalWithValence_affineRescale (V := EuclideanSpace ℝ (Fin (N - 1))) 0 0 w w
  have heq : (fun z : ChainPhaseSpace N ↦ (0 + w • z.1, 0 + w • z.2)) = chainStep2Map w N := by
    ext z <;> simp [chainStep2Map]
  have hval : w * w = w ^ 2 := by ring
  rwa [heq, hval] at h

/-- **Step 2 Energy Identity.** Rescaling `(Q, P)` by `w = lam * a⁻¹ * f2 / f3` transforms the
Step 1 Hamiltonian `K` into `w ^ 2` times the `λ`-normal form chain Hamiltonian. -/
theorem normalizedChainHamiltonian_chainStep2Map {a f2 f3 lam : ℝ} (f : ℝ → ℝ) (N : ℕ)
    (ha : a ≠ 0) (hf2 : f2 ≠ 0) (hf3 : f3 ≠ 0) (hlam : lam ≠ 0) (z : ChainPhaseSpace N) :
    normalizedChainHamiltonian (fun δ ↦ (f (a * (1 + δ)) - f a) / (a ^ 2 * f2)) N
        (chainStep2Map (lam * a⁻¹ * f2 / f3) N z) =
      (lam * a⁻¹ * f2 / f3) ^ 2 *
        normalizedChainHamiltonian
          (fun ξ ↦ (f (a + lam * f2 * ξ / f3) - f a) / (lam ^ 2 * f2 ^ 3 / f3 ^ 2)) N z := by
  set w := lam * a⁻¹ * f2 / f3
  unfold normalizedChainHamiltonian fixedEndsRawHamiltonian
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [chainStep2Map_fst, chainStep2Map_snd, extendZeroEnds_smul]
  set ξ := extendZeroEnds N z.1 i.succ - extendZeroEnds N z.1 i.castSucc
  have harg : a * (1 + (w * extendZeroEnds N z.1 i.succ - w * extendZeroEnds N z.1 i.castSucc)) =
      a + lam * f2 * ξ / f3 := by
    have hξ : w * extendZeroEnds N z.1 i.succ - w * extendZeroEnds N z.1 i.castSucc = w * ξ := by
      ring
    rw [hξ]; dsimp [w]; field_simp
  rw [harg]; dsimp [w]; field_simp

/-- **Step 2 Hamilton's Equations Equivalence.** Because both the valence and energy scale factor
of `chainStep2Map w N` equal `w ^ 2`, Hamilton's equations are intertwined in the same
dimensionless time `τ` (`σ = 1`). -/
theorem hasDerivAt_chainStep2Map_iff {a f2 f3 lam : ℝ} {f : ℝ → ℝ} (N : ℕ)
    (hf : Differentiable ℝ f) (ha : a ≠ 0) (hf2 : f2 ≠ 0) (hf3 : f3 ≠ 0) (hlam : lam ≠ 0)
    (γ : ℝ → ChainPhaseSpace N) :
    (∀ τ, HasDerivAt γ
        (TauCeti.stdSymplecticForm.hamiltonianVectorField
          (normalizedChainHamiltonian
            (fun ξ ↦ (f (a + lam * f2 * ξ / f3) - f a) / (lam ^ 2 * f2 ^ 3 / f3 ^ 2)) N)
          (γ τ)) τ) ↔
      (∀ τ, HasDerivAt (fun τ ↦ chainStep2Map (lam * a⁻¹ * f2 / f3) N (γ τ))
        (TauCeti.stdSymplecticForm.hamiltonianVectorField
          (normalizedChainHamiltonian (fun δ ↦ (f (a * (1 + δ)) - f a) / (a ^ 2 * f2)) N)
          (chainStep2Map (lam * a⁻¹ * f2 / f3) N (γ τ))) τ) := by
  set w := lam * a⁻¹ * f2 / f3
  have hw : w ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero hlam (inv_ne_zero ha)) hf2) hf3
  have hK_diff : Differentiable ℝ
      (normalizedChainHamiltonian (fun δ ↦ (f (a * (1 + δ)) - f a) / (a ^ 2 * f2)) N) := by
    refine differentiable_normalizedChainHamiltonian ?_ N
    have hg : Differentiable ℝ (fun δ : ℝ ↦ f (a * (1 + δ)) - f a) :=
      (hf.comp (((differentiable_const (1 : ℝ)).add differentiable_id).const_mul a)).sub_const (f a)
    rw [show (fun δ ↦ (f (a * (1 + δ)) - f a) / (a ^ 2 * f2)) =
        fun δ ↦ (f (a * (1 + δ)) - f a) * (a ^ 2 * f2)⁻¹ from funext fun _ ↦ div_eq_mul_inv _ _]
    exact hg.mul_const _
  have hleft : Function.LeftInverse (chainStep2Map w⁻¹ N) (chainStep2Map w N) := by
    intro z; ext k <;> simp [chainStep2Map, hw]
  have h1 : Differentiable ℝ (fun z : ChainPhaseSpace N ↦ z.1) := differentiable_fst
  have h2 : Differentiable ℝ (fun z : ChainPhaseSpace N ↦ z.2) := differentiable_snd
  have hiff := (isCanonicalWithValence_chainStep2Map w N).hasDerivAt_iff_of_leftInverse
    (σ := 1) (μ := w ^ 2) (c₀ := 0) (pow_ne_zero 2 hw) rfl
    ((h1.const_smul w⁻¹).prodMk (h2.const_smul w⁻¹)) hleft hK_diff
    (fun z ↦ by rw [add_zero]; exact normalizedChainHamiltonian_chainStep2Map f N ha hf2 hf3 hlam z)
    (one_mul (w ^ 2)) (γ := γ)
  simpa [div_one] using hiff

/-- The composite two-step chain transformation `(chainStep1Map mass a f2 N) ∘ (chainStep2Map w N)`
is canonical with valence `w ^ 2 * (a ^ 2 * √(mass * f2))`. -/
theorem isCanonicalWithValence_chainStep1Map_comp_chainStep2Map (mass a f2 w : ℝ) (N : ℕ) :
    IsCanonicalWithValence TauCeti.stdSymplecticForm TauCeti.stdSymplecticForm
      (w ^ 2 * (a ^ 2 * Real.sqrt (mass * f2)))
      (chainStep1Map mass a f2 N ∘ chainStep2Map w N) := by
  have h := (isCanonicalWithValence_chainStep1Map mass a f2 N).comp
    (isCanonicalWithValence_chainStep2Map w N)
  rwa [mul_comm] at h

/-- **Combined Two-Step Chain Energy Identity.** Composing Step 1 and Step 2 expresses the physical
fixed-ends chain Hamiltonian directly in terms of the `λ`-normal form chain Hamiltonian. -/
theorem fixedEndsChainHamiltonian_chainStep1Map_chainStep2Map {mass a f2 f3 lam : ℝ}
    (f : ℝ → ℝ) (N : ℕ) (hmass : 0 < mass) (ha : a ≠ 0) (hf2 : 0 < f2) (hf3 : f3 ≠ 0)
    (hlam : lam ≠ 0) (z : ChainPhaseSpace N) :
    fixedEndsChainHamiltonian mass a f N
        (chainStep1Map mass a f2 N (chainStep2Map (lam * a⁻¹ * f2 / f3) N z)) =
      a ^ 2 * f2 * (lam * a⁻¹ * f2 / f3) ^ 2 *
        normalizedChainHamiltonian
          (fun ξ ↦ (f (a + lam * f2 * ξ / f3) - f a) / (lam ^ 2 * f2 ^ 3 / f3 ^ 2)) N z +
      (N : ℝ) * f a := by
  rw [fixedEndsChainHamiltonian_chainStep1Map f N hmass ha hf2,
    normalizedChainHamiltonian_chainStep2Map f N ha hf2.ne' hf3 hlam z]
  ring

/-- **Combined Two-Step Chain Hamilton's Equations Equivalence.** Trajectory equivalence between
the `λ`-normal form chain Hamiltonian in time `τ` and the physical fixed-ends chain Hamiltonian in
time `t = √(mass / f2) * τ`. -/
theorem hasDerivAt_chainStep1Map_chainStep2Map_iff {mass a f2 f3 lam : ℝ} {f : ℝ → ℝ} (N : ℕ)
    (hf : Differentiable ℝ f) (hmass : 0 < mass) (ha : a ≠ 0) (hf2 : 0 < f2) (hf3 : f3 ≠ 0)
    (hlam : lam ≠ 0) (γ : ℝ → ChainPhaseSpace N) :
    (∀ τ, HasDerivAt γ
        (TauCeti.stdSymplecticForm.hamiltonianVectorField
          (normalizedChainHamiltonian
            (fun ξ ↦ (f (a + lam * f2 * ξ / f3) - f a) / (lam ^ 2 * f2 ^ 3 / f3 ^ 2)) N)
          (γ τ)) τ) ↔
      (∀ t, HasDerivAt
        (fun t ↦ chainStep1Map mass a f2 N
          (chainStep2Map (lam * a⁻¹ * f2 / f3) N (γ (t / Real.sqrt (mass / f2)))))
        (TauCeti.stdSymplecticForm.hamiltonianVectorField (fixedEndsChainHamiltonian mass a f N)
          (chainStep1Map mass a f2 N
            (chainStep2Map (lam * a⁻¹ * f2 / f3) N (γ (t / Real.sqrt (mass / f2)))))) t) :=
  (hasDerivAt_chainStep2Map_iff N hf ha hf2.ne' hf3 hlam γ).trans
    (hasDerivAt_chainStep1Map_iff N hf hmass ha hf2
      (fun τ ↦ chainStep2Map (lam * a⁻¹ * f2 / f3) N (γ τ)))

/-- **Pairwise-to-Chain Uniform Approximation Bound.** If two normalized pair potentials `V₁` and
`V₂` differ by at most `ε` on `I`, then at any phase-space configuration `z` whose `N` bond strains
lie in `I`, their chain Hamiltonians differ by at most `N * ε`. -/
theorem abs_normalizedChainHamiltonian_sub_le {V₁ V₂ : ℝ → ℝ} {I : Set ℝ} {ε : ℝ} {N : ℕ}
    (hV : ∀ ξ ∈ I, |V₁ ξ - V₂ ξ| ≤ ε) {z : ChainPhaseSpace N}
    (hbonds : ∀ i : Fin N, extendZeroEnds N z.1 i.succ - extendZeroEnds N z.1 i.castSucc ∈ I) :
    |normalizedChainHamiltonian V₁ N z - normalizedChainHamiltonian V₂ N z| ≤ (N : ℝ) * ε := by
  unfold normalizedChainHamiltonian fixedEndsRawHamiltonian
  rw [← Finset.sum_sub_distrib]
  have hsub : (∑ i : Fin N,
      ((extendZeroEnds N z.2 i.castSucc ^ 2 / (2 * 1) +
          V₁ (extendZeroEnds N z.1 i.succ - extendZeroEnds N z.1 i.castSucc)) -
        (extendZeroEnds N z.2 i.castSucc ^ 2 / (2 * 1) +
          V₂ (extendZeroEnds N z.1 i.succ - extendZeroEnds N z.1 i.castSucc)))) =
      ∑ i : Fin N, (V₁ (extendZeroEnds N z.1 i.succ - extendZeroEnds N z.1 i.castSucc) -
        V₂ (extendZeroEnds N z.1 i.succ - extendZeroEnds N z.1 i.castSucc)) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsub]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i _ ↦ hV _ (hbonds i)).trans (by simp))


private lemma differentiableAt_extendFixedEndsPos_local (a : ℝ) (N : ℕ) (i : Fin (N + 1))
    (xInt : EuclideanSpace ℝ (Fin (N - 1))) :
    DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin (N - 1)) ↦
      extendFixedEndsPos a N x i) xInt := by
  rw [show (fun x : EuclideanSpace ℝ (Fin (N - 1)) ↦ extendFixedEndsPos a N x i) =
    if h0 : (i : ℕ) = 0 then fun _ ↦ 0 else if hN : (i : ℕ) = N then fun _ ↦ (N : ℝ) * a
    else fun x ↦ x.ofLp ⟨(i : ℕ) - 1, by omega⟩ by
      ext x; rw [extendFixedEndsPos_def]; split_ifs <;> rfl]
  split_ifs
  · exact differentiableAt_const 0
  · exact differentiableAt_const ((N : ℝ) * a)
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (⟨(i : ℕ) - 1, by omega⟩ : Fin (N - 1))).differentiableAt

private lemma extendFixedEndsPos_zero_eq_local (N : ℕ) (x : EuclideanSpace ℝ (Fin (N - 1))) :
    extendFixedEndsPos 0 N x = extendZeroEnds N x := by
  ext i; rw [extendFixedEndsPos_def, extendZeroEnds_def]; split_ifs <;> simp

/-- **Pointwise Differentiability of `fixedEndsChainHamiltonian` from Bond Lengths.** -/
theorem differentiableAt_fixedEndsChainHamiltonian_of_bonds (mass a : ℝ) {f : ℝ → ℝ} (N : ℕ)
    {z : ChainPhaseSpace N}
    (hf : ∀ i : Fin N, DifferentiableAt ℝ f
      (extendFixedEndsPos a N z.1 i.succ - extendFixedEndsPos a N z.1 i.castSucc)) :
    DifferentiableAt ℝ (fixedEndsChainHamiltonian mass a f N) z := by
  rw [show fixedEndsChainHamiltonian mass a f N = ∑ i : Fin N, (fun w : ChainPhaseSpace N ↦
    (extendZeroEnds N w.2 i.castSucc) ^ 2 / (2 * mass) +
      f (extendFixedEndsPos a N w.1 i.succ - extendFixedEndsPos a N w.1 i.castSucc)) by
    ext w; rw [fixedEndsChainHamiltonian_def, fixedEndsRawHamiltonian_def, Finset.sum_apply]]
  refine DifferentiableAt.sum fun i _ ↦ ?_
  have hg : DifferentiableAt ℝ (fun w : ChainPhaseSpace N ↦ extendZeroEnds N w.2 i.castSucc) z := by
    simp_rw [← extendFixedEndsPos_zero_eq_local]
    exact (differentiableAt_extendFixedEndsPos_local 0 N i.castSucc z.2).comp z differentiableAt_snd
  have hp : DifferentiableAt ℝ (fun w : ChainPhaseSpace N ↦
      (extendZeroEnds N w.2 i.castSucc) ^ 2 / (2 * mass)) z := by
    simpa [div_eq_mul_inv] using (hg.pow 2).mul_const (2 * mass)⁻¹
  exact hp.add ((hf i).comp z
    (((differentiableAt_extendFixedEndsPos_local a N i.succ z.1).comp z differentiableAt_fst).sub
      ((differentiableAt_extendFixedEndsPos_local a N i.castSucc z.1).comp z differentiableAt_fst)))

/-- **Pointwise Differentiability of `normalizedChainHamiltonian` from Bond Strains.** -/
theorem differentiableAt_normalizedChainHamiltonian_of_bonds {V : ℝ → ℝ} (N : ℕ)
    {z : ChainPhaseSpace N}
    (hV : ∀ i : Fin N, DifferentiableAt ℝ V
      (extendZeroEnds N z.1 i.succ - extendZeroEnds N z.1 i.castSucc)) :
    DifferentiableAt ℝ (normalizedChainHamiltonian V N) z := by
  rw [show normalizedChainHamiltonian V N = fixedEndsChainHamiltonian 1 0 V N by
    ext w; rw [normalizedChainHamiltonian_def, fixedEndsChainHamiltonian_def,
      extendFixedEndsPos_zero_eq_local]]
  exact differentiableAt_fixedEndsChainHamiltonian_of_bonds 1 0 N fun i ↦ by
    simpa [extendFixedEndsPos_zero_eq_local] using hV i

/-- **Direct `IsGenericMinimumAt` Two-Step Chain Energy Identity.** -/
theorem fixedEndsChainHamiltonian_canonical_lambdaNormalForm
    {mass a lam : ℝ} {f : ℝ → ℝ} (N : ℕ)
    (hf : IsGenericMinimumAt f a) (hmass : 0 < mass) (ha : a ≠ 0) (hlam : lam ≠ 0)
    (z : ChainPhaseSpace N) :
    fixedEndsChainHamiltonian mass a f N
        (chainStep1Map mass a (iteratedDeriv 2 f a) N
          (chainStep2Map (lam * a⁻¹ * iteratedDeriv 2 f a / iteratedDeriv 3 f a) N z)) =
      a ^ 2 * iteratedDeriv 2 f a *
          (lam * a⁻¹ * iteratedDeriv 2 f a / iteratedDeriv 3 f a) ^ 2 *
        normalizedChainHamiltonian (lambdaNormalForm lam f a) N z +
      (N : ℝ) * f a := by
  have hid := fixedEndsChainHamiltonian_chainStep1Map_chainStep2Map f N hmass ha
    hf.iteratedDeriv_two_pos hf.iteratedDeriv_three_ne_zero hlam z
  rwa [show (fun ξ ↦ (f (a + lam * iteratedDeriv 2 f a * ξ / iteratedDeriv 3 f a) - f a) /
      (lam ^ 2 * (iteratedDeriv 2 f a) ^ 3 / (iteratedDeriv 3 f a) ^ 2)) =
      lambdaNormalForm lam f a from funext fun ξ ↦ (lambdaNormalForm_def lam f a ξ).symm] at hid

/-- **Direct Collision-Free `IsGenericMinimumAt` Chain Dynamics Equivalence.** -/
theorem hasDerivAt_chainNormalization_lambdaNormalForm_iff
    {mass a lam : ℝ} {f : ℝ → ℝ} (N : ℕ)
    (hf : IsGenericMinimumAt f a) (hmass : 0 < mass) (ha : a ≠ 0) (hlam : lam ≠ 0)
    (γ : ℝ → ChainPhaseSpace N)
    (hdiff : ∀ τ (i : Fin N), DifferentiableAt ℝ f
      (a + lam * iteratedDeriv 2 f a *
        (extendZeroEnds N (γ τ).1 i.succ - extendZeroEnds N (γ τ).1 i.castSucc) /
        iteratedDeriv 3 f a)) :
    (∀ τ, HasDerivAt γ
        (TauCeti.stdSymplecticForm.hamiltonianVectorField
          (normalizedChainHamiltonian (lambdaNormalForm lam f a) N) (γ τ)) τ) ↔
      (∀ t, HasDerivAt
        (fun t ↦ chainStep1Map mass a (iteratedDeriv 2 f a) N
          (chainStep2Map (lam * a⁻¹ * iteratedDeriv 2 f a / iteratedDeriv 3 f a) N
            (γ (t / Real.sqrt (mass / iteratedDeriv 2 f a)))))
        (TauCeti.stdSymplecticForm.hamiltonianVectorField
          (fixedEndsChainHamiltonian mass a f N)
          (chainStep1Map mass a (iteratedDeriv 2 f a) N
            (chainStep2Map (lam * a⁻¹ * iteratedDeriv 2 f a / iteratedDeriv 3 f a) N
              (γ (t / Real.sqrt (mass / iteratedDeriv 2 f a)))))) t) := by
  set f2 := iteratedDeriv 2 f a; set f3 := iteratedDeriv 3 f a; set w := lam * a⁻¹ * f2 / f3
  have hf2_pos : 0 < f2 := hf.iteratedDeriv_two_pos
  have hf3_ne : f3 ≠ 0 := hf.iteratedDeriv_three_ne_zero
  have hw_ne : w ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero hlam (inv_ne_zero ha)) hf2_pos.ne') hf3_ne
  set Φ : ChainPhaseSpace N → ChainPhaseSpace N := chainStep1Map mass a f2 N ∘ chainStep2Map w N
  set Ψ : ChainPhaseSpace N → ChainPhaseSpace N := fun z ↦
    (w⁻¹ • (a⁻¹ • (z.1 - WithLp.toLp 2 (fun k : Fin (N - 1) ↦ a * ((k : ℕ) + 1 : ℝ)))),
      w⁻¹ • ((a * Real.sqrt (mass * f2))⁻¹ • z.2))
  have hΦ_canon := isCanonicalWithValence_chainStep1Map_comp_chainStep2Map mass a f2 w N
  have hsmf_ne : Real.sqrt (mass * f2) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hmass hf2_pos)).ne'
  have hν_ne : w ^ 2 * (a ^ 2 * Real.sqrt (mass * f2)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hw_ne) (mul_ne_zero (pow_ne_zero 2 ha) hsmf_ne)
  have hΨ_diff : Differentiable ℝ Ψ :=
    (((differentiable_fst.sub_const _).const_smul a⁻¹).const_smul w⁻¹).prodMk
      ((differentiable_snd.const_smul (a * Real.sqrt (mass * f2))⁻¹).const_smul w⁻¹)
  have hleft : Function.LeftInverse Ψ Φ := by
    intro z; ext k
    · simp only [Ψ, Φ, Function.comp_apply, chainStep1Map_fst_ofLp, chainStep2Map_fst,
        WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      field_simp [ha, hw_ne]; ring
    · simp only [Ψ, Φ, Function.comp_apply, chainStep1Map_snd_ofLp, chainStep2Map_snd,
        WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      field_simp [ha, hw_ne, hsmf_ne]
  have hH_at : ∀ τ, DifferentiableAt ℝ (fixedEndsChainHamiltonian mass a f N) (Φ (γ τ)) := by
    intro τ; refine differentiableAt_fixedEndsChainHamiltonian_of_bonds mass a N fun i ↦ ?_
    have hfst : (Φ (γ τ)).1 = WithLp.toLp 2 (fun k : Fin (N - 1) ↦
        a * (((k : ℕ) + 1 : ℝ) + (w • (γ τ).1).ofLp k)) := by
      ext k; simp [Φ, Function.comp_apply, chainStep1Map_fst_ofLp, chainStep2Map_fst]
    rw [show extendFixedEndsPos a N (Φ (γ τ)).1 i.succ -
      extendFixedEndsPos a N (Φ (γ τ)).1 i.castSucc =
      a + lam * f2 * (extendZeroEnds N (γ τ).1 i.succ - extendZeroEnds N (γ τ).1 i.castSucc) / f3 by
      rw [hfst, extendFixedEndsPos_affine_eq, extendFixedEndsPos_affine_eq,
        extendZeroEnds_smul, extendZeroEnds_smul]
      simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one, Fin.val_castSucc]
      dsimp [w]; field_simp [ha, hf3_ne]; ring]
    exact hdiff τ i
  have hσμ : Real.sqrt (mass / f2) * (a ^ 2 * f2 * w ^ 2) =
      w ^ 2 * (a ^ 2 * Real.sqrt (mass * f2)) := by
    rw [Real.sqrt_div hmass.le, Real.sqrt_mul hmass.le,
      show a ^ 2 * f2 * w ^ 2 = a ^ 2 * Real.sqrt f2 ^ 2 * w ^ 2 by rw [Real.sq_sqrt hf2_pos.le]]
    have hsf2 : Real.sqrt f2 ≠ 0 := (Real.sqrt_pos.mpr hf2_pos).ne'
    field_simp [hsf2]
  exact hΦ_canon.hasDerivAt_iff_of_leftInverse_at hν_ne rfl hΨ_diff hleft hH_at
    (fixedEndsChainHamiltonian_canonical_lambdaNormalForm N hf hmass ha hlam) hσμ


/-- Boundedness of bond strains over a bounded subset `B : Set (ChainPhaseSpace N)`. -/
theorem isBounded_bondStrains_of_isBounded {N : ℕ} {B : Set (ChainPhaseSpace N)}
    (hB : Bornology.IsBounded B) :
    Bornology.IsBounded
      {ξ : ℝ | ∃ z ∈ B, ∃ i : Fin N,
        ξ = extendZeroEnds N z.1 i.succ - extendZeroEnds N z.1 i.castSucc} := by
  obtain ⟨R, _, hR⟩ := hB.exists_pos_norm_le
  refine Metric.isBounded_iff.mpr ⟨4 * R, fun ξ₁ hξ₁ ξ₂ hξ₂ ↦ ?_⟩
  have hle : ∀ ξ ∈ {ξ : ℝ | ∃ z ∈ B, ∃ i : Fin N,
      ξ = extendZeroEnds N z.1 i.succ - extendZeroEnds N z.1 i.castSucc}, |ξ| ≤ 2 * R := by
    rintro ξ ⟨z, hz, i, rfl⟩
    have hz_norm : ‖z.1‖ ≤ R := (le_max_left ‖z.1‖ ‖z.2‖).trans (hR z hz)
    have hcoord (j : Fin (N + 1)) : |extendZeroEnds N z.1 j| ≤ R := by
      rw [extendZeroEnds_def]; split_ifs
      · simpa using (norm_nonneg z.1).trans hz_norm
      · simpa using (norm_nonneg z.1).trans hz_norm
      · exact (PiLp.norm_apply_le z.1 ⟨(j : ℕ) - 1, by omega⟩).trans hz_norm
    have htri := abs_add_le (extendZeroEnds N z.1 i.succ) (-(extendZeroEnds N z.1 i.castSucc))
    rw [abs_neg, ← sub_eq_add_neg] at htri; linarith [hcoord i.succ, hcoord i.castSucc]
  rw [Real.dist_eq]; have htri := abs_add_le ξ₁ (-ξ₂); rw [abs_neg, ← sub_eq_add_neg] at htri
  linarith [hle ξ₁ hξ₁, hle ξ₂ hξ₂]


end FixedEndsChain

end Papers.arxiv_2307_00596
