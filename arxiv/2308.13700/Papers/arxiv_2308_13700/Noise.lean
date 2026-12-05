module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aniruddha Sen, Kenneth Goodenough, Don
   Towsley, "Multipartite Entanglement Distribution in Quantum Networks using Subgraph
   Complementations", arXiv:2308.13700, https://arxiv.org/abs/2308.13700, DOI:
   https://doi.org/10.22331/q-2025-11-17-1911. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Pauli
public import CslibFrontier.Foundations.Quantum.PauliTwirl
public import Papers.arxiv_2308_13700.Defs
public import Papers.arxiv_2308_13700.GraphStates
public import Papers.arxiv_2308_13700.Entanglement

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Depolarizing Noise and Pauli-to-$Z$-Bitstring Fidelity

Formalizes the analytical noise framework of Section 7 of `arXiv:2308.13700`
(`main.tex:294-306`):

- **Single-qubit Pauli-$Y$ and depolarizing channel (`main.tex:297`)**:
  `pauliY`, `pauliY_isHermitian`, `pauliY_mem_unitaryGroup`, `depolarizingChannel`, and
  `isDensityMatrix_depolarizingChannel`.
- **Pauli-to-$Z$ mapping on graph states (`main.tex:304`)**:
  `pauliX_graphState_eq_pauliZPow` and `pauliY_graphState_eq_pauliZPow`.
- **Orthonormality and exact fidelity (`main.tex:305`)**:
  `orthonormal_pauliZPow_graphState` and `fidelity_pauliZMixture_eq_zero_prob`.
-/

public section

namespace Papers.arxiv_2308_13700

open scoped Matrix ComplexOrder

private lemma zmod2_eq_zero_or_one_noise (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

variable {V : Type*}

/-- Single-qubit Pauli-$Y$ matrix $Y = i X Z = \begin{pmatrix} 0 & -i \\ i & 0 \end{pmatrix}$
on `Matrix Bool Bool ℂ`. -/
noncomputable def pauliY : Matrix Bool Bool ℂ :=
  Complex.I • (Cslib.Quantum.pauliX * Cslib.Quantum.pauliZ)

/-- `pauliY` is Hermitian (`Yᴴ = Y`). -/
theorem pauliY_isHermitian : pauliY.IsHermitian := by
  ext b c
  simp only [Matrix.conjTranspose_apply, pauliY, Matrix.smul_apply, Matrix.mul_apply,
    Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliZ_apply, smul_eq_mul]
  cases b <;> cases c <;> simp

/-- `pauliY` is unitary (`Y ∈ unitaryGroup Bool ℂ`). -/
theorem pauliY_mem_unitaryGroup : pauliY ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, pauliY_isHermitian.eq]
  ext b c
  simp only [pauliY, Matrix.mul_apply, Matrix.smul_apply, Cslib.Quantum.pauliX_apply,
    Cslib.Quantum.pauliZ_apply, Matrix.one_apply, smul_eq_mul]
  cases b <;> cases c <;> simp

/-- Single-qubit depolarizing channel
$\mathcal{E}(\rho) = (1 - p)\rho + \frac{p}{3}(X\rho X + Y\rho Y + Z\rho Z)$
(`main.tex:297`). -/
noncomputable def depolarizingChannel (p : ℝ) (ρ : Matrix Bool Bool ℂ) : Matrix Bool Bool ℂ :=
  (((1 - p : ℝ) : ℂ) • ρ) +
    (((p / 3 : ℝ) : ℂ) •
      (Cslib.Quantum.pauliX * ρ * Cslib.Quantum.pauliX +
       pauliY * ρ * pauliY +
       Cslib.Quantum.pauliZ * ρ * Cslib.Quantum.pauliZ))

/-- For `0 ≤ p ≤ 1`, the depolarizing channel preserves density matrices (completely positive and
trace-preserving). -/
theorem isDensityMatrix_depolarizingChannel {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {ρ : Matrix Bool Bool ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    Cslib.Quantum.IsDensityMatrix (depolarizingChannel p ρ) := by
  have hX : Cslib.Quantum.IsDensityMatrix
      (Cslib.Quantum.pauliX * ρ * Cslib.Quantum.pauliX) := by
    simpa [Cslib.Quantum.pauliX_isHermitian.eq] using
      hρ.conj_unitary Cslib.Quantum.pauliX_mem_unitaryGroup
  have hY : Cslib.Quantum.IsDensityMatrix (pauliY * ρ * pauliY) := by
    simpa [pauliY_isHermitian.eq] using hρ.conj_unitary pauliY_mem_unitaryGroup
  have hZ : Cslib.Quantum.IsDensityMatrix
      (Cslib.Quantum.pauliZ * ρ * Cslib.Quantum.pauliZ) := by
    simpa [Cslib.Quantum.pauliZ_isHermitian.eq] using
      hρ.conj_unitary Cslib.Quantum.pauliZ_mem_unitaryGroup
  have hsmul_psd : ∀ (r : ℝ) (M : Matrix Bool Bool ℂ),
      0 ≤ r → M.PosSemidef → (((r : ℂ) • M)).PosSemidef := by
    intro r M hr hM
    have hEq : ((r : ℂ) • M) = r • M := by
      ext i j; simp [Complex.real_smul]
    rw [hEq]
    exact hM.smul hr
  refine ⟨?_, ?_⟩
  · unfold depolarizingChannel
    have h1 := hsmul_psd (1 - p) ρ (by linarith) hρ.posSemidef
    have h2 := hsmul_psd (p / 3)
      (Cslib.Quantum.pauliX * ρ * Cslib.Quantum.pauliX +
       pauliY * ρ * pauliY +
       Cslib.Quantum.pauliZ * ρ * Cslib.Quantum.pauliZ)
      (by linarith)
      ((hX.posSemidef.add hY.posSemidef).add hZ.posSemidef)
    exact h1.add h2
  · unfold depolarizingChannel
    simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, hρ.trace_eq_one,
      hX.trace_eq_one, hY.trace_eq_one, hZ.trace_eq_one]
    push_cast
    ring

/-- **Pauli-$X$ Action on a Graph State (`main.tex:304`)**:
Applying $X_v$ to $|G\rangle$ equals $Z^{N_G(v)} |G\rangle$. -/
theorem pauliX_graphState_eq_pauliZPow [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    Cslib.Quantum.pauliXPow (Pi.single v true) *ᵥ (graphState G).ofLp =
      Cslib.Quantum.pauliZPow (fun u ↦ decide (G.Adj v u)) *ᵥ (graphState G).ofLp := by
  have h := congrArg (Cslib.Quantum.pauliXPow (Pi.single v true) *ᵥ ·)
    (graphState_stabilizer G v)
  rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Cslib.Quantum.pauliXPow_mul_self,
    Matrix.one_mul] at h
  exact h.symm

/-- **Pauli-$Y$ Action on a Graph State (`main.tex:304`)**:
Applying $Y_v = i X_v Z_v$ to $|G\rangle$ equals $(-i) \cdot Z^{e_v + N_G(v)} |G\rangle$. -/
theorem pauliY_graphState_eq_pauliZPow [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    (Complex.I • (Cslib.Quantum.pauliXPow (Pi.single v true) *
        Cslib.Quantum.pauliZPow (Pi.single v true))) *ᵥ (graphState G).ofLp =
      (-Complex.I) •
        (Cslib.Quantum.pauliZPow (Pi.single v true + fun u ↦ decide (G.Adj v u)) *ᵥ
          (graphState G).ofLp) := by
  have hcomm : Cslib.Quantum.pauliXPow (Pi.single v true) *
      Cslib.Quantum.pauliZPow (Pi.single v true) =
      (-1 : ℂ) • (Cslib.Quantum.pauliZPow (Pi.single v true) *
        Cslib.Quantum.pauliXPow (Pi.single v true)) := by
    have h := Cslib.Quantum.pauliZPow_mul_pauliXPow (Pi.single v true) (Pi.single v true)
    have hdot : (Pi.single v true : V → Bool) ⬝ᵥ (Pi.single v true : V → Bool) = true := by
      rw [dotProduct, Finset.sum_eq_single v]
      · simp only [Pi.single_eq_same]; rfl
      · intro w _ hw; simp [Pi.single_eq_of_ne hw]
      · intro hm; exact (hm (Finset.mem_univ v)).elim
    rw [hdot, Cslib.BitString.signVal_true] at h
    push_cast at h
    rw [h]
    ext a b; simp
  rw [hcomm, smul_smul, mul_neg_one, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    pauliX_graphState_eq_pauliZPow, Matrix.mulVec_mulVec, Cslib.Quantum.pauliZPow_mul]

/-- **Orthonormality of the $2^n$ Graph-State $Z$-Basis (`main.tex:305`)**:
The states $\{Z^b |G\rangle : b \in \{0, 1\}^V\}$ form an orthonormal family in
`EuclideanSpace ℂ (V → Bool)`. -/
theorem orthonormal_pauliZPow_graphState [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    Orthonormal ℂ fun b : V → Bool ↦
      WithLp.toLp 2 (Cslib.Quantum.pauliZPow b *ᵥ (graphState G).ofLp) := by
  rw [orthonormal_iff_ite]
  intro a b
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have hZ : ∀ (c : V → Bool) (x : V → Bool),
      (Cslib.Quantum.pauliZPow c *ᵥ (graphState G).ofLp) x =
        (Cslib.BitString.signVal (c ⬝ᵥ x) : ℂ) * (graphState G).ofLp x := by
    intro c x
    simp only [Matrix.mulVec, dotProduct, Cslib.Quantum.pauliZPow_apply]
    rw [Finset.sum_eq_single x]
    · simp
    · intro w _ hw; simp [hw.symm]
    · intro hm; exact (hm (Finset.mem_univ x)).elim
  have hsum : (star (Cslib.Quantum.pauliZPow a *ᵥ (graphState G).ofLp)) ⬝ᵥ
      (Cslib.Quantum.pauliZPow b *ᵥ (graphState G).ofLp) =
      (((2 : ℝ) ^ Fintype.card V : ℝ) : ℂ)⁻¹ *
        ∑ x : V → Bool, (Cslib.BitString.signVal ((a + b) ⬝ᵥ x) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, hZ, graphState_apply, RCLike.star_def, map_mul,
      Complex.conj_ofReal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hph : starRingEnd ℂ (graphPhase G x) * graphPhase G x = 1 := by
      have := norm_graphPhase G x
      rw [Complex.conj_mul', this]; norm_num
    have hnorm : (((Real.sqrt 2 : ℝ)⁻¹ ^ Fintype.card V : ℝ) : ℂ) *
        (((Real.sqrt 2 : ℝ)⁻¹ ^ Fintype.card V : ℝ) : ℂ) =
        (((2 : ℝ) ^ Fintype.card V : ℝ) : ℂ)⁻¹ := by
      have hreal : ((Real.sqrt 2 : ℝ)⁻¹ ^ Fintype.card V) *
          ((Real.sqrt 2 : ℝ)⁻¹ ^ Fintype.card V) = ((2 : ℝ) ^ Fintype.card V)⁻¹ := by
        rw [← sq, ← pow_mul, mul_comm, pow_mul, inv_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), inv_pow]
      rw [← Complex.ofReal_mul, hreal, Complex.ofReal_inv]
    have hsign : (Cslib.BitString.signVal (a ⬝ᵥ x) : ℂ) *
        (Cslib.BitString.signVal (b ⬝ᵥ x) : ℂ) =
        (Cslib.BitString.signVal ((a + b) ⬝ᵥ x) : ℂ) := by
      rw [add_dotProduct]
      norm_cast
      exact (Cslib.BitString.signVal_xor (a ⬝ᵥ x) (b ⬝ᵥ x)).symm
    calc (Cslib.BitString.signVal (a ⬝ᵥ x) : ℂ) *
          (starRingEnd ℂ (graphPhase G x) * ↑((Real.sqrt 2)⁻¹ ^ Fintype.card V)) *
          ((Cslib.BitString.signVal (b ⬝ᵥ x) : ℂ) *
            (graphPhase G x * ↑((Real.sqrt 2)⁻¹ ^ Fintype.card V)))
        = ((Cslib.BitString.signVal (a ⬝ᵥ x) : ℂ) * (Cslib.BitString.signVal (b ⬝ᵥ x) : ℂ)) *
            (starRingEnd ℂ (graphPhase G x) * graphPhase G x) *
            (↑((Real.sqrt 2)⁻¹ ^ Fintype.card V) * ↑((Real.sqrt 2)⁻¹ ^ Fintype.card V)) := by
          ring
      _ = (Cslib.BitString.signVal ((a + b) ⬝ᵥ x) : ℂ) * 1 *
            (((2 : ℝ) ^ Fintype.card V : ℝ) : ℂ)⁻¹ := by rw [hsign, hph, hnorm]
      _ = (((2 : ℝ) ^ Fintype.card V : ℝ) : ℂ)⁻¹ *
            (Cslib.BitString.signVal ((a + b) ⬝ᵥ x) : ℂ) := by ring
  change (star (Cslib.Quantum.pauliZPow a *ᵥ (graphState G).ofLp)) ⬝ᵥ
      (Cslib.Quantum.pauliZPow b *ᵥ (graphState G).ofLp) = _
  rw [hsum]
  let toZ : (V → Bool) ≃ (V → ZMod 2) :=
    Equiv.piCongrRight fun _ ↦
      { toFun := fun c ↦ if c then 1 else 0
        invFun := fun z ↦ decide (z = 1)
        left_inv := fun c ↦ by cases c <;> rfl
        right_inv := fun z ↦ by fin_cases z <;> rfl }
  have hchar : (∑ x : V → Bool, (Cslib.BitString.signVal ((a + b) ⬝ᵥ x) : ℂ)) =
      ∑ x : V → ZMod 2, (-1 : ℂ) ^ (toZ (a + b) ⬝ᵥ x).val := by
    rw [← Equiv.sum_comp toZ.symm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Cslib.BitString.signVal_eq_neg_one_pow]
    push_cast
    have hdot : ∀ s : Finset V,
        (-1 : ℂ) ^ (∑ i ∈ s, ((a + b) i * toZ.symm x i)).toNat =
          (-1 : ℂ) ^ (∑ i ∈ s, toZ (a + b) i * x i).val := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        change (-1 : ℂ) ^ Bool.toNat false = (-1 : ℂ) ^ (0 : ZMod 2).val
        simp
      | insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi]
        have hxor : ∀ p q : Bool, (p + q) = (p ^^ q) := fun _ _ ↦ rfl
        rw [hxor, Cslib.BitString.neg_one_pow_toNat_xor, ih]
        have hterm : (-1 : ℂ) ^ ((a + b) i * toZ.symm x i).toNat =
            (-1 : ℂ) ^ (toZ (a + b) i * x i).val := by
          have hbmul : ∀ u v : Bool, (u * v).toNat = if u = true ∧ v = true then 1 else 0 := by
            intro u v; cases u <;> cases v <;> rfl
          rw [hbmul]
          cases hc : (a + b) i <;> rcases zmod2_eq_zero_or_one_noise (x i) with hx | hx <;>
            simp [toZ, hc, hx, ZMod.val_one]
        rw [hterm]
        rcases zmod2_eq_zero_or_one_noise (toZ (a + b) i * x i) with hp | hp <;>
          rcases zmod2_eq_zero_or_one_noise (∑ j ∈ s, toZ (a + b) j * x j) with hq | hq <;>
          rw [hp, hq]
        · norm_num [ZMod.val_zero]
        · norm_num [ZMod.val_zero, ZMod.val_one]
        · norm_num [ZMod.val_zero, ZMod.val_one]
        · rw [show (1 + 1 : ZMod 2) = 0 from rfl]
          norm_num [ZMod.val_zero, ZMod.val_one]
    simpa [dotProduct] using hdot Finset.univ
  rw [hchar, sum_zmod2_char]
  have hab_iff : toZ (a + b) = 0 ↔ a = b := by
    constructor
    · intro h
      ext i
      have hi := congrFun h i
      simp only [toZ, Equiv.piCongrRight_apply, Equiv.coe_fn_mk, Pi.zero_apply] at hi
      cases ha : a i <;> cases hb : b i <;> simp_all
    · rintro rfl
      ext i
      simp only [toZ, Equiv.piCongrRight_apply, Equiv.coe_fn_mk, Pi.zero_apply,
        Cslib.BitString.add_self]
      rfl
  by_cases hab : a = b
  · have hab' : toZ (a + b) = 0 := hab_iff.mpr hab
    rw [ite_eq_left_iff.mpr fun h ↦ (h hab').elim, ite_eq_left_iff.mpr fun h ↦ (h hab).elim]
    have hne : ((2 : ℂ) ^ Fintype.card V) ≠ 0 := pow_ne_zero _ (by norm_num)
    push_cast
    exact inv_mul_cancel₀ hne
  · have hab' : toZ (a + b) ≠ 0 := mt hab_iff.mp hab
    simp only [hab, hab', ↓reduceIte, mul_zero]

/-- **Fidelity of a $Z$-Bitstring Mixture (`main.tex:305`)**:
For any weights `w : (V → Bool) → ℝ`, the fidelity of the noisy mixed state
$\rho = \sum_b w_b Z^b |G\rangle\langle G| Z^b$ with the target graph state $|G\rangle$ equals
`w 0`, the probability that the error bitstring is all-zero. -/
theorem fidelity_pauliZMixture_eq_zero_prob [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (w : (V → Bool) → ℝ) :
    star (graphState G).ofLp ⬝ᵥ
        ((∑ b : V → Bool, (w b : ℂ) •
          Cslib.Quantum.pureState
            (WithLp.toLp 2 (Cslib.Quantum.pauliZPow b *ᵥ (graphState G).ofLp))) *ᵥ
          (graphState G).ofLp) =
      (w 0 : ℂ) := by
  let e : (V → Bool) → EuclideanSpace ℂ (V → Bool) := fun b ↦
    WithLp.toLp 2 (Cslib.Quantum.pauliZPow b *ᵥ (graphState G).ofLp)
  have he0 : e 0 = graphState G := by
    ext x; simp [e, Cslib.Quantum.pauliZPow_zero]
  have horth := orthonormal_iff_ite.mp (orthonormal_pauliZPow_graphState G)
  have hpure : ∀ ψ φ : EuclideanSpace ℂ (V → Bool),
      star φ.ofLp ⬝ᵥ (Cslib.Quantum.pureState ψ *ᵥ φ.ofLp) =
        inner ℂ φ ψ * inner ℂ ψ φ := by
    intro ψ φ
    simp only [dotProduct, Matrix.mulVec, Cslib.Quantum.pureState_apply,
      EuclideanSpace.inner_eq_star_dotProduct, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    ring
  rw [Matrix.sum_mulVec, dotProduct_sum]
  rw [Finset.sum_eq_single (0 : V → Bool)]
  · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [hpure (e 0) (graphState G), ← he0, horth 0 0]
    simp
  · intro b _ hb
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [hpure (e b) (graphState G), ← he0, horth b 0]
    simp [hb]
  · intro hm; exact (hm (Finset.mem_univ 0)).elim

end Papers.arxiv_2308_13700
