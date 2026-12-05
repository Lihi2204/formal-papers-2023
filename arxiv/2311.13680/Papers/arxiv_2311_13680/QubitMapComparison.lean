module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Buican, Rajath Radhakrishnan,
   "Qudit Stabilizer Codes, CFTs, and Topological Surfaces", arXiv:2311.13680 (v1),
   https://arxiv.org/abs/2311.13680v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_13680.DualitiesAndComparison

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Comparison with the CFT-to-Qubit Map and $E_2$ vs. $F_2$ Higher Gaugings

Formalization of Appendix B (`Qudit_codes_and_CFTs_arXiv.tex`, lines 1962–2031) of Matthew Buican
and Rajath Radhakrishnan, *Qudit Stabilizer Codes, CFTs, and Topological Surfaces*
(`arXiv:2311.13680v1`), proved from standard Lean axioms:

1. The `buican2021quantum` CFT-to-qubit map `bdr21CodeMap` ($\mathcal{O}_{\vec p, \overline{\vec p
   + \vec g}} \mapsto X^{M \vec g} \circ Z^{A \vec p}$ with $M_{ii} = 2^{r_i - 1}$ and
   $A_{F_{2^t}} \equiv L_{F_{2^t}} \pmod 2 = L_{E_{2^s}}$), its exact agreement with
   `foldedCodeEquiv` when $K \cong \mathbb{Z}_2^\ell$, and its many-to-one collapse on $A_4$.
2. The Remark comparing Toric Code $E_2 = \mathrm{Spin}(16)_1$ and the 3-fermion model
   $F_2 = \mathrm{Spin}(8)_1$: identical modular $S$-matrix and Cardy code, distinct topological
   spins, and explicit $Q_1, Q_2, Q_3$ higher-gauging partition functions and stabilizer codes
   (`≠` on $Q_1, Q_2$, `=` on $Q_3$).
-/

public section

namespace Papers.arxiv_2311_13680

open TauCeti
open scoped Matrix

/-! ### 1. Appendix B: Comparison with the CFT-to-Qubit Map (`buican2021quantum`) -/

section BDR21Comparison

/-- Displayed $L_{E_{2^s}} = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ (`L1977`). -/
def matrixLE : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![0, 1], ![1, 0]]

/-- Displayed $L_{F_{2^t}} = \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$ (`L1983`). -/
def matrixLF : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![2, 1], ![1, 2]]

/-- Displayed $A_{E_{2^s}} = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ (`L1990`). -/
def matrixAE : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![0, 1], ![1, 0]]

/-- Displayed $A_{F_{2^t}} = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ (`L1996`). -/
def matrixAF : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![0, 1], ![1, 0]]

theorem matrixAF_eq_matrixAE_and_mod_two_matrixLF :
    matrixAF = matrixAE ∧ matrixAF = matrixLE ∧
    (∀ i j : Fin 2, (matrixAF i j : ZMod 2) = (matrixLF i j : ZMod 2)) :=
  ⟨rfl, rfl, fun i j ↦ by fin_cases i <;> fin_cases j <;> decide⟩

theorem dyadicF_applyL_mod_two (k : ℕ) (p : (PrimeBlock.dyadicF k).toModule) (i : Fin 2) :
    (((PrimeBlock.dyadicF k).applyL p i).val : ZMod 2) =
      ∑ j : Fin 2, (matrixAF i j : ZMod 2) *
        (((PrimeBlock.dyadicF k).carrierEquiv p j).val : ZMod 2) := by
  let mod2 := ZMod.castHom (dvd_pow_self 2 (Nat.succ_ne_zero k)) (ZMod 2)
  have hmod2 : ∀ x : ZMod (2 ^ (k + 1)), (x.val : ZMod 2) = mod2 x := fun x ↦ by
    have hx : x = ((x.val : ℕ) : ZMod (2 ^ (k + 1))) := (ZMod.natCast_zmod_val x).symm
    conv_rhs => rw [hx, map_natCast]
  have h2z : mod2 (2 : ZMod (2 ^ (k + 1))) = 0 := by
    change mod2 ((2 : ℕ) : ZMod (2 ^ (k + 1))) = 0; rw [map_natCast]; decide
  let p' : ZMod (2 ^ (k + 1)) × ZMod (2 ^ (k + 1)) := p
  have hpC0 : (PrimeBlock.dyadicF k).carrierEquiv p 0 = p'.1 :=
    PrimeBlock.carrierEquiv_dyadicF k p' 0
  have hpC1 : (PrimeBlock.dyadicF k).carrierEquiv p 1 = p'.2 :=
    PrimeBlock.carrierEquiv_dyadicF k p' 1
  rw [Fin.sum_univ_two, hpC0, hpC1]
  fin_cases i
  · have hpL0 : (PrimeBlock.dyadicF k).applyL p 0 = 2 * p'.1 + p'.2 :=
      PrimeBlock.applyL_dyadicF k p' 0
    change (((PrimeBlock.dyadicF k).applyL p 0).val : ZMod 2) =
      (matrixAF 0 0 : ZMod 2) * (p'.1.val : ZMod 2) +
        (matrixAF 0 1 : ZMod 2) * (p'.2.val : ZMod 2)
    rw [hpL0, hmod2, map_add, map_mul, h2z, zero_mul, zero_add]
    dsimp [matrixAF]
    rw [show ((0 : ℤ) : ZMod 2) = 0 from rfl, show ((1 : ℤ) : ZMod 2) = 1 from rfl,
      zero_mul, one_mul, zero_add]
    exact (hmod2 p'.2).symm
  · have hpL1 : (PrimeBlock.dyadicF k).applyL p 1 = p'.1 + 2 * p'.2 :=
      PrimeBlock.applyL_dyadicF k p' 1
    change (((PrimeBlock.dyadicF k).applyL p 1).val : ZMod 2) =
      (matrixAF 1 0 : ZMod 2) * (p'.1.val : ZMod 2) +
        (matrixAF 1 1 : ZMod 2) * (p'.2.val : ZMod 2)
    rw [hpL1, hmod2, map_add, map_mul, h2z, zero_mul, add_zero]
    dsimp [matrixAF]
    rw [show ((0 : ℤ) : ZMod 2) = 0 from rfl, show ((1 : ℤ) : ZMod 2) = 1 from rfl,
      one_mul, zero_mul, add_zero]
    exact (hmod2 p'.1).symm

/-- The `buican2021quantum` CFT-to-qubit stabilizer code map
$\mathcal{O}_{\vec p, \overline{\vec p + \vec g}} \mapsto X^{M \vec g} \circ Z^{A \vec p}$
(`decmap`, `L1969`), with $M_{ii} = \mathrm{quditDims}(i)/2 = 2^{r_i-1}$ and
$A \equiv L \pmod 2$. -/
noncomputable def bdr21CodeMap (β : MTCDecomposition) (pq : foldedBulk β.toModule) :
    AbelianPauli (fun _ : β.quditIdx ↦ 2) :=
  (fun j ↦ ((β.carrierEquiv (pq.2 - pq.1) j).val / (β.quditDims j / 2) : ℕ),
   fun j ↦ ((β.applyL pq.1 j).val : ℕ))

private lemma zmod_val_div_two_eq_castZMod {d : ℕ} (hd : d = 2) (x : ZMod d) :
    ((x.val / (d / 2) : ℕ) : ZMod 2) = castZMod hd x := by
  subst hd; simp

private lemma zmod_val_eq_castZMod {d : ℕ} (hd : d = 2) (x : ZMod d) :
    ((x.val : ℕ) : ZMod 2) = castZMod hd x := by
  subst hd; simp

/-- Both maps agree whenever $K \cong \mathbb{Z}_2^\ell$ (`L2006-L2015`). -/
theorem bdr21CodeMap_eq_foldedCodeEquiv_of_all_two (β : MTCDecomposition)
    (h2 : ∀ j : β.quditIdx, β.quditDims j = 2) (pq : foldedBulk β.toModule) :
    bdr21CodeMap β pq = abelianPauliAddEquiv (Equiv.refl _) h2 (foldedCodeEquiv β pq) := by
  rw [bdr21CodeMap, abelianPauliAddEquiv_apply, foldedCodeEquiv_apply]
  refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
  · dsimp only
    conv_rhs =>
      rw [show j = Equiv.refl _ j from rfl,
        quditBasisAddEquiv_apply_eq (d := fun _ ↦ 2) (Equiv.refl _) h2]
    exact zmod_val_div_two_eq_castZMod (h2 j) _
  · dsimp only
    conv_rhs =>
      rw [show j = Equiv.refl _ j from rfl,
        quditBasisAddEquiv_apply_eq (d := fun _ ↦ 2) (Equiv.refl _) h2]
    exact zmod_val_eq_castZMod (h2 j) _

/-- Beyond $K \cong \mathbb{Z}_2^\ell$, the qubit map `bdr21CodeMap` collapses distinct
primaries and orbifold states of `a4Decomp` ($K \cong \mathbb{Z}_4$, $R = 1$ compact boson) that
`foldedCodeEquiv` keeps distinct. -/
theorem bdr21CodeMap_collapses_a4_while_foldedCodeEquiv_injective :
    let p₁ : a4Decomp.toModule := a4Decomp.carrierEquiv.symm (fun _ ↦ 1)
    let p₃ : a4Decomp.toModule := a4Decomp.carrierEquiv.symm (fun _ ↦ 3)
    bdr21CodeMap a4Decomp (p₁, p₁) = bdr21CodeMap a4Decomp (p₃, p₃) ∧
    foldedCodeEquiv a4Decomp (p₁, p₁) ≠ foldedCodeEquiv a4Decomp (p₃, p₃) ∧
    (p₁, p₃) ∈ orbifoldSubgroup a4Z2Gauging ∧
    (p₃, p₁) ∈ orbifoldSubgroup a4Z2Gauging ∧
    bdr21CodeMap a4Decomp (p₁, p₃) = bdr21CodeMap a4Decomp (p₃, p₁) ∧
    foldedCodeEquiv a4Decomp (p₁, p₃) ≠ foldedCodeEquiv a4Decomp (p₃, p₁) := by
  intro p₁ p₃
  have hp1_c : a4Decomp.carrierEquiv p₁ ⟨0, ()⟩ = 1 :=
    congrFun (a4Decomp.carrierEquiv.apply_symm_apply _) ⟨0, ()⟩
  have hp3_c : a4Decomp.carrierEquiv p₃ ⟨0, ()⟩ = 3 :=
    congrFun (a4Decomp.carrierEquiv.apply_symm_apply _) ⟨0, ()⟩
  have happlyL : ∀ p : a4Decomp.toModule,
      a4Decomp.applyL p ⟨0, ()⟩ = a4Decomp.carrierEquiv p ⟨0, ()⟩ := fun p ↦ by
    rw [MTCDecomposition.applyL_apply, MTCDecomposition.carrierEquiv_apply]
    exact (PrimeBlock.applyL_dyadicA 1 _ ()).trans (PrimeBlock.carrierEquiv_dyadicA 1 _ ()).symm
  have hp1_l : a4Decomp.applyL p₁ ⟨0, ()⟩ = 1 := (happlyL p₁).trans hp1_c
  have hp3_l : a4Decomp.applyL p₃ ⟨0, ()⟩ = 3 := (happlyL p₃).trans hp3_c
  have hdiag : bdr21CodeMap a4Decomp (p₁, p₁) = bdr21CodeMap a4Decomp (p₃, p₃) := by
    refine Prod.ext (funext fun ⟨i, j⟩ ↦ ?_) (funext fun ⟨i, j⟩ ↦ ?_) <;>
      (cases Fin.eq_zero i; cases j; simp only [bdr21CodeMap, sub_self, map_zero])
    rw [hp1_l, hp3_l]; decide
  have hdiag_ne :
      foldedCodeEquiv a4Decomp (p₁, p₁) ≠ foldedCodeEquiv a4Decomp (p₃, p₃) := fun h ↦ by
    have h0 := congrFun (congrArg Prod.snd h) ⟨0, ()⟩
    rw [foldedCodeEquiv_apply, foldedCodeEquiv_apply] at h0
    dsimp only at h0; rw [hp1_l, hp3_l] at h0; revert h0; decide
  obtain ⟨S₁, hSD₁, hSab₁⟩ :=
    exists_selfDualStabilizer_of_isSelfDualSurface a4Decomp (isSelfDualSurface_cardyGauging _)
  obtain ⟨S₂, hSD₂, hSab₂⟩ :=
    exists_selfDualStabilizer_of_isSelfDualSurface a4Decomp a4Z2Gauging_selfDual_and_invertible.1
  rw [isSelfDualStabilizer_def] at hSD₁ hSD₂
  have horb := (a4_r1_r2_codes_and_equivalence hSD₁.1 hSab₁ hSD₂.1 hSab₂).2.2.1
  have h13 : (p₁, p₃) ∈ orbifoldSubgroup a4Z2Gauging := by
    rw [horb]; right; right; left; exact ⟨hp1_c, hp3_c⟩
  have h31 : (p₃, p₁) ∈ orbifoldSubgroup a4Z2Gauging := by
    rw [horb]; right; right; right; exact ⟨hp3_c, hp1_c⟩
  have horb_eq : bdr21CodeMap a4Decomp (p₁, p₃) = bdr21CodeMap a4Decomp (p₃, p₁) := by
    refine Prod.ext (funext fun ⟨i, j⟩ ↦ ?_) (funext fun ⟨i, j⟩ ↦ ?_) <;>
      (cases Fin.eq_zero i; cases j; simp only [bdr21CodeMap])
    · rw [map_sub, Pi.sub_apply, hp3_c, hp1_c, map_sub, Pi.sub_apply, hp1_c, hp3_c]
      change (((3 - 1 : ZMod 4).val / (4 / 2) : ℕ) : ZMod 2) =
        (((1 - 3 : ZMod 4).val / (4 / 2) : ℕ) : ZMod 2)
      decide
    · rw [hp1_l, hp3_l]; decide
  have horb_ne : foldedCodeEquiv a4Decomp (p₁, p₃) ≠ foldedCodeEquiv a4Decomp (p₃, p₁) := fun h ↦ by
    have h0 := congrFun (congrArg Prod.snd h) ⟨0, ()⟩
    rw [foldedCodeEquiv_apply, foldedCodeEquiv_apply] at h0
    dsimp only at h0; rw [hp1_l, hp3_l] at h0; revert h0; decide
  exact ⟨hdiag, hdiag_ne, h13, h31, horb_eq, horb_ne⟩

end BDR21Comparison

/-! ### 2. Remark (`L2018-L2031`): Distinguishing $E_2 = \mathrm{Spin}(16)_1$ and
$F_2 = \mathrm{Spin}(8)_1$ -/

section E2VsF2Remark

/-- Single-block decomposition for the 3-fermion model $F_2 = \mathrm{Spin}(8)_1$ (`dyadicV 1`). -/
abbrev f2Decomp : MTCDecomposition := ⟨1, fun _ ↦ .dyadicF 0⟩

private noncomputable def f2BlockToDyadicV1 :
    FiniteQuadraticModule.Isometry (f2Decomp.blocks 0).toModule
      (FiniteQuadraticModule.dyadicV 1) where
  toLinearEquiv :=
    { toFun := fun x ↦ x, invFun := fun x ↦ x, left_inv := fun _ ↦ rfl,
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  map_app' _ := rfl

/-- Canonical isometry identifying `f2Decomp.toModule` with `dyadicV 1`. -/
noncomputable def f2ToDyadicV1 :
    FiniteQuadraticModule.Isometry f2Decomp.toModule (FiniteQuadraticModule.dyadicV 1) :=
  (fin1BlockIsometry (f2Decomp.blocks 0)).trans f2BlockToDyadicV1

@[simp] theorem f2ToDyadicV1_apply (x : f2Decomp.toModule) : f2ToDyadicV1 x = x 0 := by rfl

private def eFin2Qubits : e2Decomp.quditIdx ≃ Fin 2 where
  toFun j := j.2
  invFun k := ⟨0, k⟩
  left_inv j := by rcases j with ⟨i, j'⟩; cases Fin.eq_zero i; rfl
  right_inv _ := rfl

private theorem hdimE2 (j : e2Decomp.quditIdx) :
    e2Decomp.quditDims j = (fun _ : Fin 2 ↦ 2) (eFin2Qubits j) := by
  rcases j with ⟨i, j'⟩; cases Fin.eq_zero i; fin_cases j' <;> rfl

/-- Canonical additive equivalence putting $E_2$ and $F_2$ Pauli codes into `Fin 2 → ZMod 2`. -/
noncomputable def e2QubitEquiv :
    AbelianPauli e2Decomp.quditDims ≃+ AbelianPauli (fun _ : Fin 2 ↦ 2) :=
  abelianPauliAddEquiv eFin2Qubits hdimE2

private def dyadicU1Equiv : FiniteQuadraticModule.dyadicU 1 ≃+ (ZMod 2 × ZMod 2) where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private def dyadicV1Equiv : FiniteQuadraticModule.dyadicV 1 ≃+ (ZMod 2 × ZMod 2) where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private theorem dyadicU1_pairing (x y : FiniteQuadraticModule.dyadicU 1) :
    (FiniteQuadraticModule.dyadicU 1).toFiniteBilinearModule.pairing x y =
      ZMod.toRatAddCircle 2
        ((dyadicU1Equiv x).1 * (dyadicU1Equiv y).2 +
          (dyadicU1Equiv y).1 * (dyadicU1Equiv x).2) :=
  FiniteQuadraticModule.dyadicU_pairing 1 x y

private theorem dyadicU1_quadratic (x : FiniteQuadraticModule.dyadicU 1) :
    (FiniteQuadraticModule.dyadicU 1).quadratic x =
      ZMod.toRatAddCircle 2 ((dyadicU1Equiv x).1 * (dyadicU1Equiv x).2) :=
  FiniteQuadraticModule.dyadicU_quadratic 1 x

private theorem dyadicV1_pairing (x y : FiniteQuadraticModule.dyadicV 1) :
    (FiniteQuadraticModule.dyadicV 1).toFiniteBilinearModule.pairing x y =
      ZMod.toRatAddCircle 2
        (2 * (dyadicV1Equiv x).1 * (dyadicV1Equiv y).1 +
          (dyadicV1Equiv x).1 * (dyadicV1Equiv y).2 +
          (dyadicV1Equiv y).1 * (dyadicV1Equiv x).2 +
          2 * (dyadicV1Equiv x).2 * (dyadicV1Equiv y).2) :=
  FiniteQuadraticModule.dyadicV_pairing (k := 1) x y

private theorem dyadicV1_quadratic (x : FiniteQuadraticModule.dyadicV 1) :
    (FiniteQuadraticModule.dyadicV 1).quadratic x =
      ZMod.toRatAddCircle 2
        ((dyadicV1Equiv x).1 ^ 2 + (dyadicV1Equiv x).1 * (dyadicV1Equiv x).2 +
          (dyadicV1Equiv x).2 ^ 2) :=
  FiniteQuadraticModule.dyadicV_quadratic (k := 1) x

/-- $E_2$ (`Spin(16)_1`) and $F_2$ (`Spin(8)_1`) share the same unnormalized $S$-matrix yet
differ in topological spins: $E_2$ has two bosons and one fermion (`1, 1, -1`), while $F_2$ has
three fermions (`-1, -1, -1`) (`L2019-L2020`). -/
theorem e2_f2_same_sMatrix_diff_topSpin :
    (∀ x y : ZMod 2 × ZMod 2,
      sMatrix (FiniteQuadraticModule.dyadicU 1) x y =
        sMatrix (FiniteQuadraticModule.dyadicV 1) x y) ∧
    (topSpin (FiniteQuadraticModule.dyadicU 1) (0, 0) = 1 ∧
     topSpin (FiniteQuadraticModule.dyadicU 1) (0, 1) = 1 ∧
     topSpin (FiniteQuadraticModule.dyadicU 1) (1, 0) = 1 ∧
     topSpin (FiniteQuadraticModule.dyadicU 1) (1, 1) = -1) ∧
    (topSpin (FiniteQuadraticModule.dyadicV 1) (0, 0) = 1 ∧
     topSpin (FiniteQuadraticModule.dyadicV 1) (0, 1) = -1 ∧
     topSpin (FiniteQuadraticModule.dyadicV 1) (1, 0) = -1 ∧
     topSpin (FiniteQuadraticModule.dyadicV 1) (1, 1) = -1) ∧
    topSpin (FiniteQuadraticModule.dyadicU 1) (0, 1) ≠
      topSpin (FiniteQuadraticModule.dyadicV 1) (0, 1) := by
  have hS : ∀ x y : ZMod 2 × ZMod 2,
      sMatrix (FiniteQuadraticModule.dyadicU 1) x y =
        sMatrix (FiniteQuadraticModule.dyadicV 1) x y := fun x y ↦ by
    change sMatrix (FiniteQuadraticModule.dyadicU 1)
        (dyadicU1Equiv.symm x) (dyadicU1Equiv.symm y) =
      sMatrix (FiniteQuadraticModule.dyadicV 1)
        (dyadicV1Equiv.symm x) (dyadicV1Equiv.symm y)
    rw [sMatrix_apply, sMatrix_apply, dyadicU1_pairing, dyadicV1_pairing,
      dyadicU1Equiv.apply_symm_apply, dyadicU1Equiv.apply_symm_apply,
      dyadicV1Equiv.apply_symm_apply, dyadicV1Equiv.apply_symm_apply]
    congr 2
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2]; ring
  have hU_eq : ∀ a b : ZMod 2,
      topSpin (FiniteQuadraticModule.dyadicU 1) (a, b) =
        expCircle (ZMod.toRatAddCircle 2 (a * b)) := fun a b ↦ by
    change topSpin (FiniteQuadraticModule.dyadicU 1) (dyadicU1Equiv.symm (a, b)) = _
    rw [topSpin_apply, dyadicU1_quadratic, dyadicU1Equiv.apply_symm_apply]
  have hU01 : topSpin (FiniteQuadraticModule.dyadicU 1) (0, 1) = 1 := by
    rw [hU_eq]; simp
  have hU10 : topSpin (FiniteQuadraticModule.dyadicU 1) (1, 0) = 1 := by
    rw [hU_eq]; simp
  have hU11 : topSpin (FiniteQuadraticModule.dyadicU 1) (1, 1) = -1 := by
    rw [hU_eq]
    have h1 : ((1 : ZMod 2) * 1) = ((1 : ℕ) : ZMod 2) := by decide
    rw [h1, ZMod.toRatAddCircle_natCast]; exact TauCeti.expCircle_one_div_two
  have hV_half : ∀ a b : ZMod 2, a ^ 2 + a * b + b ^ 2 = 1 →
      topSpin (FiniteQuadraticModule.dyadicV 1) (a, b) = -1 := fun a b hab ↦ by
    change topSpin (FiniteQuadraticModule.dyadicV 1) (dyadicV1Equiv.symm (a, b)) = -1
    rw [topSpin_apply, dyadicV1_quadratic, dyadicV1Equiv.apply_symm_apply]
    dsimp only
    rw [hab, show (1 : ZMod 2) = ((1 : ℕ) : ZMod 2) by decide, ZMod.toRatAddCircle_natCast]
    exact TauCeti.expCircle_one_div_two
  have hV01 : topSpin (FiniteQuadraticModule.dyadicV 1) (0, 1) = -1 := hV_half 0 1 (by decide)
  have hV10 : topSpin (FiniteQuadraticModule.dyadicV 1) (1, 0) = -1 := hV_half 1 0 (by decide)
  have hV11 : topSpin (FiniteQuadraticModule.dyadicV 1) (1, 1) = -1 := hV_half 1 1 (by decide)
  refine ⟨hS, ⟨topSpin_zero _, hU01, hU10, hU11⟩, ⟨topSpin_zero _, hV01, hV10, hV11⟩, ?_⟩
  rw [hU01, hV01]; norm_num

/-- Both $E_2$ and $F_2$ give the same Cardy stabilizer code (`pureZSubgroup`) (`L2020`). -/
theorem e2_f2_same_cardy_code :
    codeMapSubgroup e2Decomp (orbifoldSubgroup (cardyGauging e2Decomp.toModule)) =
      codeMapSubgroup f2Decomp (orbifoldSubgroup (cardyGauging f2Decomp.toModule)) := by
  rw [codeMapSubgroup_cardyGauging, codeMapSubgroup_cardyGauging]

/-- Higher gauging of $Q_1 = \langle (0, 1) \rangle$ on $F_2 = \mathrm{dyadicV}\, 1$. -/
noncomputable def f2Q1 : HigherGauging (FiniteQuadraticModule.dyadicV 1) where
  Q := AddSubgroup.zmultiples (dyadicV1Equiv.symm (0, 1))
  ξ := AddMonoidHom.mk' (fun g ↦ AddMonoidHom.mk'
      (fun h ↦ ZMod.toRatAddCircle 2 ((dyadicV1Equiv g.1).2 * (dyadicV1Equiv h.1).2))
      fun h₁ h₂ ↦ by
        rw [← map_add]; congr 1
        simp only [AddSubgroup.coe_add, map_add, Prod.snd_add]; ring)
    fun g₁ g₂ ↦ CharacterModule.ext _ fun h ↦ by
      change ZMod.toRatAddCircle 2 ((dyadicV1Equiv (g₁ + g₂).1).2 * (dyadicV1Equiv h.1).2) =
        ZMod.toRatAddCircle 2 ((dyadicV1Equiv g₁.1).2 * (dyadicV1Equiv h.1).2) +
          ZMod.toRatAddCircle 2 ((dyadicV1Equiv g₂.1).2 * (dyadicV1Equiv h.1).2)
      rw [← map_add]; congr 1
      simp only [AddSubgroup.coe_add, map_add, Prod.snd_add]; ring
  diag_eq g := by
    change ZMod.toRatAddCircle 2 ((dyadicV1Equiv g.1).2 * (dyadicV1Equiv g.1).2) =
      (FiniteQuadraticModule.dyadicV 1).quadratic g.1
    rw [dyadicV1_quadratic]
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp g.2
    have hg1 : (dyadicV1Equiv g.1).1 = 0 := by
      have hk1 := congrArg (fun x ↦ (dyadicV1Equiv x).1) hk
      rw [map_zsmul, dyadicV1Equiv.apply_symm_apply] at hk1
      change k • (0 : ZMod 2) = (dyadicV1Equiv g.1).1 at hk1
      rw [smul_zero] at hk1; exact hk1.symm
    congr 1; rw [hg1]; ring

/-- Higher gauging of $Q_2 = \langle (1, 0) \rangle$ on $F_2 = \mathrm{dyadicV}\, 1$. -/
noncomputable def f2Q2 : HigherGauging (FiniteQuadraticModule.dyadicV 1) where
  Q := AddSubgroup.zmultiples (dyadicV1Equiv.symm (1, 0))
  ξ := AddMonoidHom.mk' (fun g ↦ AddMonoidHom.mk'
      (fun h ↦ ZMod.toRatAddCircle 2 ((dyadicV1Equiv g.1).1 * (dyadicV1Equiv h.1).1))
      fun h₁ h₂ ↦ by
        rw [← map_add]; congr 1
        simp only [AddSubgroup.coe_add, map_add, Prod.fst_add]; ring)
    fun g₁ g₂ ↦ CharacterModule.ext _ fun h ↦ by
      change ZMod.toRatAddCircle 2 ((dyadicV1Equiv (g₁ + g₂).1).1 * (dyadicV1Equiv h.1).1) =
        ZMod.toRatAddCircle 2 ((dyadicV1Equiv g₁.1).1 * (dyadicV1Equiv h.1).1) +
          ZMod.toRatAddCircle 2 ((dyadicV1Equiv g₂.1).1 * (dyadicV1Equiv h.1).1)
      rw [← map_add]; congr 1
      simp only [AddSubgroup.coe_add, map_add, Prod.fst_add]; ring
  diag_eq g := by
    change ZMod.toRatAddCircle 2 ((dyadicV1Equiv g.1).1 * (dyadicV1Equiv g.1).1) =
      (FiniteQuadraticModule.dyadicV 1).quadratic g.1
    rw [dyadicV1_quadratic]
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp g.2
    have hg2 : (dyadicV1Equiv g.1).2 = 0 := by
      have hk2 := congrArg (fun x ↦ (dyadicV1Equiv x).2) hk
      rw [map_zsmul, dyadicV1Equiv.apply_symm_apply] at hk2
      change k • (0 : ZMod 2) = (dyadicV1Equiv g.1).2 at hk2
      rw [smul_zero] at hk2; exact hk2.symm
    congr 1; rw [hg2]; ring

/-- Higher gauging of $Q_3 = \langle (1, 1) \rangle$ on $F_2 = \mathrm{dyadicV}\, 1$. -/
noncomputable def f2Q3 : HigherGauging (FiniteQuadraticModule.dyadicV 1) where
  Q := AddSubgroup.zmultiples (dyadicV1Equiv.symm (1, 1))
  ξ := AddMonoidHom.mk' (fun g ↦ AddMonoidHom.mk'
      (fun h ↦ ZMod.toRatAddCircle 2 ((dyadicV1Equiv g.1).1 * (dyadicV1Equiv h.1).1))
      fun h₁ h₂ ↦ by
        rw [← map_add]; congr 1
        simp only [AddSubgroup.coe_add, map_add, Prod.fst_add]; ring)
    fun g₁ g₂ ↦ CharacterModule.ext _ fun h ↦ by
      change ZMod.toRatAddCircle 2 ((dyadicV1Equiv (g₁ + g₂).1).1 * (dyadicV1Equiv h.1).1) =
        ZMod.toRatAddCircle 2 ((dyadicV1Equiv g₁.1).1 * (dyadicV1Equiv h.1).1) +
          ZMod.toRatAddCircle 2 ((dyadicV1Equiv g₂.1).1 * (dyadicV1Equiv h.1).1)
      rw [← map_add]; congr 1
      simp only [AddSubgroup.coe_add, map_add, Prod.fst_add]; ring
  diag_eq g := by
    change ZMod.toRatAddCircle 2 ((dyadicV1Equiv g.1).1 * (dyadicV1Equiv g.1).1) =
      (FiniteQuadraticModule.dyadicV 1).quadratic g.1
    rw [dyadicV1_quadratic]
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp g.2
    have heq : (dyadicV1Equiv g.1).1 = (dyadicV1Equiv g.1).2 := by
      have hk1 := congrArg (fun x ↦ (dyadicV1Equiv x).1) hk
      have hk2 := congrArg (fun x ↦ (dyadicV1Equiv x).2) hk
      rw [map_zsmul, dyadicV1Equiv.apply_symm_apply] at hk1 hk2
      change k • (1 : ZMod 2) = (dyadicV1Equiv g.1).1 at hk1
      change k • (1 : ZMod 2) = (dyadicV1Equiv g.1).2 at hk2
      exact hk1.symm.trans hk2
    congr 1; rw [← heq]
    have h3 : (3 : ZMod 2) = 1 := by decide
    calc (dyadicV1Equiv g.1).1 * (dyadicV1Equiv g.1).1 =
          3 * ((dyadicV1Equiv g.1).1 * (dyadicV1Equiv g.1).1) := by rw [h3, one_mul]
      _ = (dyadicV1Equiv g.1).1 ^ 2 + (dyadicV1Equiv g.1).1 * (dyadicV1Equiv g.1).1 +
            (dyadicV1Equiv g.1).1 ^ 2 := by ring

private theorem f2Q1_Q : f2Q1.Q = AddSubgroup.zmultiples (dyadicV1Equiv.symm (0, 1)) := rfl
private theorem f2Q2_Q : f2Q2.Q = AddSubgroup.zmultiples (dyadicV1Equiv.symm (1, 0)) := rfl
private theorem f2Q3_Q : f2Q3.Q = AddSubgroup.zmultiples (dyadicV1Equiv.symm (1, 1)) := rfl
private theorem f2Q1_xi (g h : f2Q1.Q) :
    f2Q1.ξ g h = ZMod.toRatAddCircle 2 ((dyadicV1Equiv g.1).2 * (dyadicV1Equiv h.1).2) := rfl
private theorem f2Q2_xi (g h : f2Q2.Q) :
    f2Q2.ξ g h = ZMod.toRatAddCircle 2 ((dyadicV1Equiv g.1).1 * (dyadicV1Equiv h.1).1) := rfl
private theorem f2Q3_xi (g h : f2Q3.Q) :
    f2Q3.ξ g h = ZMod.toRatAddCircle 2 ((dyadicV1Equiv g.1).1 * (dyadicV1Equiv h.1).1) := rfl

private theorem zmod2_mul_two_zero : (2 : ZMod 2) = 0 := by decide

/-- Exact $F_2 / Q_1$ partition function (`Eq. 2027`). -/
theorem mem_orbifoldSubgroup_f2Q1_iff (pq : foldedBulk (FiniteQuadraticModule.dyadicV 1)) :
    pq ∈ orbifoldSubgroup f2Q1 ↔ pq.1.1 = pq.2.1 ∧ pq.2.2 = pq.1.1 + pq.1.2 := by
  rw [mem_orbifoldSubgroup_iff]
  constructor
  · rintro ⟨hq, hsec⟩
    have hq' : pq.2 - pq.1 ∈ AddSubgroup.zmultiples (dyadicV1Equiv.symm (0, 1)) := hq
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hq'
    have hf := congrArg (fun x ↦ (dyadicV1Equiv x).1) hk
    rw [map_zsmul, dyadicV1Equiv.apply_symm_apply, map_sub] at hf
    change k • (0 : ZMod 2) = (dyadicV1Equiv pq.2).1 - (dyadicV1Equiv pq.1).1 at hf
    rw [smul_zero] at hf
    have hpq1 : (dyadicV1Equiv pq.1).1 = (dyadicV1Equiv pq.2).1 := (sub_eq_zero.mp hf.symm).symm
    let q01 : f2Q1.Q := ⟨dyadicV1Equiv.symm (0, 1), AddSubgroup.mem_zmultiples _⟩
    have hp := (mem_orbifoldSector_iff_pairing f2Q1 ⟨pq.2 - pq.1, hq⟩ pq.1).mp hsec q01
    rw [dyadicV1_pairing, f2Q1_xi, dyadicV1Equiv.apply_symm_apply, ← map_add,
      ZMod.toRatAddCircle_eq_zero] at hp
    simp only [map_sub, Prod.snd_sub, zero_mul, mul_zero, zero_add, mul_one, one_mul,
      zmod2_mul_two_zero, add_zero] at hp
    refine ⟨hpq1, ?_⟩
    have h2p1 : (dyadicV1Equiv pq.1).1 + (dyadicV1Equiv pq.1).1 = 0 := CharTwo.add_self_eq_zero _
    change (dyadicV1Equiv pq.2).2 = (dyadicV1Equiv pq.1).1 + (dyadicV1Equiv pq.1).2
    linear_combination hp - h2p1
  · rintro ⟨h1, h2⟩
    change (dyadicV1Equiv pq.1).1 = (dyadicV1Equiv pq.2).1 at h1
    change (dyadicV1Equiv pq.2).2 = (dyadicV1Equiv pq.1).1 + (dyadicV1Equiv pq.1).2 at h2
    have hq : pq.2 - pq.1 ∈ f2Q1.Q := by
      rw [f2Q1_Q, AddSubgroup.mem_zmultiples_iff]
      refine ⟨((dyadicV1Equiv pq.2).2 - (dyadicV1Equiv pq.1).2).val,
        dyadicV1Equiv.injective (Prod.ext ?_ ?_)⟩
      · simp [map_zsmul, map_sub, h1]
      · simp [map_zsmul, map_sub]
    refine ⟨hq, (mem_orbifoldSector_iff_pairing f2Q1 ⟨pq.2 - pq.1, hq⟩ pq.1).mpr fun g ↦ ?_⟩
    have hgmem : g.1 ∈ AddSubgroup.zmultiples (dyadicV1Equiv.symm (0, 1)) := g.2
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hgmem
    have hg1 : (dyadicV1Equiv g.1).1 = 0 := by
      have hk1 := congrArg (fun x ↦ (dyadicV1Equiv x).1) hk
      rw [map_zsmul, dyadicV1Equiv.apply_symm_apply] at hk1
      change k • (0 : ZMod 2) = (dyadicV1Equiv g.1).1 at hk1
      rw [smul_zero] at hk1; exact hk1.symm
    rw [dyadicV1_pairing, f2Q1_xi, ← map_add, ZMod.toRatAddCircle_eq_zero, hg1, map_sub,
      Prod.snd_sub, h2]
    simp only [zmod2_mul_two_zero, zero_mul, mul_zero, zero_add]
    have h2p : (dyadicV1Equiv pq.1).1 + (dyadicV1Equiv pq.1).1 = 0 := CharTwo.add_self_eq_zero _
    linear_combination (dyadicV1Equiv g.1).2 * h2p

/-- Exact $F_2 / Q_2$ partition function (`Eq. 2028`). -/
theorem mem_orbifoldSubgroup_f2Q2_iff (pq : foldedBulk (FiniteQuadraticModule.dyadicV 1)) :
    pq ∈ orbifoldSubgroup f2Q2 ↔ pq.1.2 = pq.2.2 ∧ pq.2.1 = pq.1.1 + pq.1.2 := by
  rw [mem_orbifoldSubgroup_iff]
  constructor
  · rintro ⟨hq, hsec⟩
    have hq' : pq.2 - pq.1 ∈ AddSubgroup.zmultiples (dyadicV1Equiv.symm (1, 0)) := hq
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hq'
    have hs := congrArg (fun x ↦ (dyadicV1Equiv x).2) hk
    rw [map_zsmul, dyadicV1Equiv.apply_symm_apply, map_sub] at hs
    change k • (0 : ZMod 2) = (dyadicV1Equiv pq.2).2 - (dyadicV1Equiv pq.1).2 at hs
    rw [smul_zero] at hs
    have hpq2 : (dyadicV1Equiv pq.1).2 = (dyadicV1Equiv pq.2).2 := (sub_eq_zero.mp hs.symm).symm
    let q10 : f2Q2.Q := ⟨dyadicV1Equiv.symm (1, 0), AddSubgroup.mem_zmultiples _⟩
    have hp := (mem_orbifoldSector_iff_pairing f2Q2 ⟨pq.2 - pq.1, hq⟩ pq.1).mp hsec q10
    rw [dyadicV1_pairing, f2Q2_xi, dyadicV1Equiv.apply_symm_apply, ← map_add,
      ZMod.toRatAddCircle_eq_zero] at hp
    simp only [map_sub, Prod.fst_sub, zero_mul, mul_zero, add_zero, mul_one, one_mul,
      zmod2_mul_two_zero, zero_add] at hp
    refine ⟨hpq2, ?_⟩
    have h2p2 : (dyadicV1Equiv pq.1).2 + (dyadicV1Equiv pq.1).2 = 0 := CharTwo.add_self_eq_zero _
    change (dyadicV1Equiv pq.2).1 = (dyadicV1Equiv pq.1).1 + (dyadicV1Equiv pq.1).2
    linear_combination hp - h2p2
  · rintro ⟨h2, h1⟩
    change (dyadicV1Equiv pq.1).2 = (dyadicV1Equiv pq.2).2 at h2
    change (dyadicV1Equiv pq.2).1 = (dyadicV1Equiv pq.1).1 + (dyadicV1Equiv pq.1).2 at h1
    have hq : pq.2 - pq.1 ∈ f2Q2.Q := by
      rw [f2Q2_Q, AddSubgroup.mem_zmultiples_iff]
      refine ⟨((dyadicV1Equiv pq.2).1 - (dyadicV1Equiv pq.1).1).val,
        dyadicV1Equiv.injective (Prod.ext ?_ ?_)⟩
      · simp [map_zsmul, map_sub]
      · simp [map_zsmul, map_sub, h2]
    refine ⟨hq, (mem_orbifoldSector_iff_pairing f2Q2 ⟨pq.2 - pq.1, hq⟩ pq.1).mpr fun g ↦ ?_⟩
    have hgmem : g.1 ∈ AddSubgroup.zmultiples (dyadicV1Equiv.symm (1, 0)) := g.2
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hgmem
    have hg2 : (dyadicV1Equiv g.1).2 = 0 := by
      have hk2 := congrArg (fun x ↦ (dyadicV1Equiv x).2) hk
      rw [map_zsmul, dyadicV1Equiv.apply_symm_apply] at hk2
      change k • (0 : ZMod 2) = (dyadicV1Equiv g.1).2 at hk2
      rw [smul_zero] at hk2; exact hk2.symm
    rw [dyadicV1_pairing, f2Q2_xi, ← map_add, ZMod.toRatAddCircle_eq_zero, hg2, map_sub,
      Prod.fst_sub, h1]
    simp only [zmod2_mul_two_zero, zero_mul, mul_zero, add_zero]
    have h2p : (dyadicV1Equiv pq.1).2 + (dyadicV1Equiv pq.1).2 = 0 := CharTwo.add_self_eq_zero _
    linear_combination (dyadicV1Equiv g.1).1 * h2p

/-- Exact $F_2 / Q_3$ partition function (`Eq. 2029`), identical to $E_2 / Q_3$ (`Eq. 2023`). -/
theorem mem_orbifoldSubgroup_f2Q3_iff (pq : foldedBulk (FiniteQuadraticModule.dyadicV 1)) :
    pq ∈ orbifoldSubgroup f2Q3 ↔ pq.1.1 = pq.2.2 ∧ pq.1.2 = pq.2.1 := by
  rw [mem_orbifoldSubgroup_iff]
  constructor
  · rintro ⟨hq, hsec⟩
    have hq' : pq.2 - pq.1 ∈ AddSubgroup.zmultiples (dyadicV1Equiv.symm (1, 1)) := hq
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hq'
    have h1 := congrArg (fun x ↦ (dyadicV1Equiv x).1) hk
    have h2 := congrArg (fun x ↦ (dyadicV1Equiv x).2) hk
    rw [map_zsmul, dyadicV1Equiv.apply_symm_apply, map_sub] at h1 h2
    change k • (1 : ZMod 2) = (dyadicV1Equiv pq.2).1 - (dyadicV1Equiv pq.1).1 at h1
    change k • (1 : ZMod 2) = (dyadicV1Equiv pq.2).2 - (dyadicV1Equiv pq.1).2 at h2
    have hdiff : (dyadicV1Equiv pq.2).1 - (dyadicV1Equiv pq.1).1 =
        (dyadicV1Equiv pq.2).2 - (dyadicV1Equiv pq.1).2 := h1.symm.trans h2
    let q11 : f2Q3.Q := ⟨dyadicV1Equiv.symm (1, 1), AddSubgroup.mem_zmultiples _⟩
    have hp := (mem_orbifoldSector_iff_pairing f2Q3 ⟨pq.2 - pq.1, hq⟩ pq.1).mp hsec q11
    rw [dyadicV1_pairing, f2Q3_xi, dyadicV1Equiv.apply_symm_apply, ← map_add,
      ZMod.toRatAddCircle_eq_zero] at hp
    simp only [map_sub, Prod.fst_sub, mul_one, one_mul, zmod2_mul_two_zero, zero_mul, zero_add,
      add_zero] at hp
    have h2q : (dyadicV1Equiv pq.2).1 + (dyadicV1Equiv pq.2).1 = 0 := CharTwo.add_self_eq_zero _
    have hp12 : (dyadicV1Equiv pq.1).2 = (dyadicV1Equiv pq.2).1 := by
      linear_combination hp - h2q
    have h2p2 : (dyadicV1Equiv pq.1).2 + (dyadicV1Equiv pq.1).2 = 0 := CharTwo.add_self_eq_zero _
    have h2q2 : (dyadicV1Equiv pq.2).2 + (dyadicV1Equiv pq.2).2 = 0 := CharTwo.add_self_eq_zero _
    refine ⟨?_, hp12⟩
    change (dyadicV1Equiv pq.1).1 = (dyadicV1Equiv pq.2).2
    linear_combination -hdiff - hp12 + h2p2 - h2q2
  · rintro ⟨h1, h2⟩
    change (dyadicV1Equiv pq.1).1 = (dyadicV1Equiv pq.2).2 at h1
    change (dyadicV1Equiv pq.1).2 = (dyadicV1Equiv pq.2).1 at h2
    have hq : pq.2 - pq.1 ∈ f2Q3.Q := by
      rw [f2Q3_Q, AddSubgroup.mem_zmultiples_iff]
      refine ⟨((dyadicV1Equiv pq.2).1 - (dyadicV1Equiv pq.1).1).val,
        dyadicV1Equiv.injective (Prod.ext ?_ ?_)⟩
      · simp [map_zsmul, map_sub]
      · rw [map_zsmul, dyadicV1Equiv.apply_symm_apply, map_sub]
        change (((dyadicV1Equiv pq.2).1 - (dyadicV1Equiv pq.1).1).val : ℤ) • (1 : ZMod 2) =
          (dyadicV1Equiv pq.2).2 - (dyadicV1Equiv pq.1).2
        simp only [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_zmod_val, mul_one]
        have h2a : (dyadicV1Equiv pq.1).1 + (dyadicV1Equiv pq.1).1 = 0 :=
          CharTwo.add_self_eq_zero _
        have h2b : (dyadicV1Equiv pq.1).2 + (dyadicV1Equiv pq.1).2 = 0 :=
          CharTwo.add_self_eq_zero _
        linear_combination (h1 - h2) + h2b - h2a
    refine ⟨hq, (mem_orbifoldSector_iff_pairing f2Q3 ⟨pq.2 - pq.1, hq⟩ pq.1).mpr fun g ↦ ?_⟩
    have hgmem : g.1 ∈ AddSubgroup.zmultiples (dyadicV1Equiv.symm (1, 1)) := g.2
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hgmem
    have hg1 : (dyadicV1Equiv g.1).1 = (dyadicV1Equiv g.1).2 := by
      have hk1 := congrArg (fun x ↦ (dyadicV1Equiv x).1) hk
      have hk2 := congrArg (fun x ↦ (dyadicV1Equiv x).2) hk
      rw [map_zsmul, dyadicV1Equiv.apply_symm_apply] at hk1 hk2
      change k • (1 : ZMod 2) = (dyadicV1Equiv g.1).1 at hk1
      change k • (1 : ZMod 2) = (dyadicV1Equiv g.1).2 at hk2
      exact hk1.symm.trans hk2
    rw [dyadicV1_pairing, f2Q3_xi, ← map_add, ZMod.toRatAddCircle_eq_zero, ← hg1, map_sub,
      Prod.fst_sub, ← h2]
    simp only [zmod2_mul_two_zero, zero_mul, zero_add, add_zero]
    have h2p : (dyadicV1Equiv pq.1).2 + (dyadicV1Equiv pq.1).2 = 0 := CharTwo.add_self_eq_zero _
    linear_combination (dyadicV1Equiv g.1).1 * h2p

private theorem e2_foldedCodeEquiv_qubit (pq : foldedBulk e2Decomp.toModule) :
    e2QubitEquiv (foldedCodeEquiv e2Decomp pq) =
      (![(e2ToDyadicU1 pq.2).1 - (e2ToDyadicU1 pq.1).1,
         (e2ToDyadicU1 pq.2).2 - (e2ToDyadicU1 pq.1).2],
       ![(e2ToDyadicU1 pq.1).2, (e2ToDyadicU1 pq.1).1]) := by
  let u2 : ZMod 2 × ZMod 2 := dyadicU1Equiv (e2ToDyadicU1 pq.2)
  let u1 : ZMod 2 × ZMod 2 := dyadicU1Equiv (e2ToDyadicU1 pq.1)
  change e2QubitEquiv (foldedCodeEquiv e2Decomp pq) =
    (![u2.1 - u1.1, u2.2 - u1.2], ![u1.2, u1.1])
  rw [e2QubitEquiv, abelianPauliAddEquiv_apply, foldedCodeEquiv_apply]
  refine Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_)
  · dsimp only
    rw [show k = eFin2Qubits ⟨0, k⟩ from rfl, quditBasisAddEquiv_apply_eq, castZMod_rfl,
      MTCDecomposition.carrierEquiv_apply, ← e2ToDyadicU1_apply (pq.2 - pq.1), map_sub]
    change (PrimeBlock.dyadicE 0).carrierEquiv
      (dyadicU1Equiv (e2ToDyadicU1 pq.2 - e2ToDyadicU1 pq.1)) k = _
    refine Eq.trans (PrimeBlock.carrierEquiv_dyadicE 0
      (dyadicU1Equiv (e2ToDyadicU1 pq.2 - e2ToDyadicU1 pq.1)) k) ?_
    rw [map_sub]
    fin_cases k <;> rfl
  · dsimp only
    rw [show k = eFin2Qubits ⟨0, k⟩ from rfl, quditBasisAddEquiv_apply_eq, castZMod_rfl,
      MTCDecomposition.applyL_apply, ← e2ToDyadicU1_apply pq.1]
    change (PrimeBlock.dyadicE 0).applyL (dyadicU1Equiv (e2ToDyadicU1 pq.1)) k = _
    refine Eq.trans (PrimeBlock.applyL_dyadicE 0 (dyadicU1Equiv (e2ToDyadicU1 pq.1)) k) ?_
    fin_cases k <;> rfl

private theorem f2_foldedCodeEquiv_qubit (pq : foldedBulk f2Decomp.toModule) :
    e2QubitEquiv (foldedCodeEquiv f2Decomp pq) =
      (![(f2ToDyadicV1 pq.2).1 - (f2ToDyadicV1 pq.1).1,
         (f2ToDyadicV1 pq.2).2 - (f2ToDyadicV1 pq.1).2],
       ![(f2ToDyadicV1 pq.1).2, (f2ToDyadicV1 pq.1).1]) := by
  let v2 : ZMod 2 × ZMod 2 := dyadicV1Equiv (f2ToDyadicV1 pq.2)
  let v1 : ZMod 2 × ZMod 2 := dyadicV1Equiv (f2ToDyadicV1 pq.1)
  change e2QubitEquiv (foldedCodeEquiv f2Decomp pq) =
    (![v2.1 - v1.1, v2.2 - v1.2], ![v1.2, v1.1])
  rw [e2QubitEquiv, abelianPauliAddEquiv_apply, foldedCodeEquiv_apply]
  refine Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_)
  · dsimp only
    rw [show k = eFin2Qubits ⟨0, k⟩ from rfl, quditBasisAddEquiv_apply_eq, castZMod_rfl,
      MTCDecomposition.carrierEquiv_apply]
    dsimp only [f2Decomp]
    rw [← f2ToDyadicV1_apply (pq.2 - pq.1), map_sub]
    refine Eq.trans (PrimeBlock.carrierEquiv_dyadicF 0
      (dyadicV1Equiv (f2ToDyadicV1 pq.2 - f2ToDyadicV1 pq.1)) k) ?_
    rw [map_sub]
    fin_cases k <;> rfl
  · dsimp only
    rw [show k = eFin2Qubits ⟨0, k⟩ from rfl, quditBasisAddEquiv_apply_eq, castZMod_rfl,
      MTCDecomposition.applyL_apply]
    dsimp only [f2Decomp]
    rw [← f2ToDyadicV1_apply pq.1]
    refine Eq.trans (PrimeBlock.applyL_dyadicF 0 (dyadicV1Equiv (f2ToDyadicV1 pq.1)) k) ?_
    have ha : (2 : ZMod 2) * v1.1 = 0 := by rw [zmod2_mul_two_zero, zero_mul]
    have hb : (2 : ZMod 2) * v1.2 = 0 := by rw [zmod2_mul_two_zero, zero_mul]
    fin_cases k
    · change 2 * v1.1 + v1.2 = v1.2; rw [ha, zero_add]
    · change v1.1 + 2 * v1.2 = v1.1; rw [hb, add_zero]

private theorem e2_foldedCodeEquiv_symm_qubit (uv : AbelianPauli (fun _ : Fin 2 ↦ 2)) :
    let pq := (foldedCodeEquiv e2Decomp).symm (e2QubitEquiv.symm uv)
    (e2ToDyadicU1 pq.1).1 = uv.2 1 ∧ (e2ToDyadicU1 pq.1).2 = uv.2 0 ∧
    (e2ToDyadicU1 pq.2).1 = uv.2 1 + uv.1 0 ∧ (e2ToDyadicU1 pq.2).2 = uv.2 0 + uv.1 1 := by
  intro pq
  have happ : e2QubitEquiv (foldedCodeEquiv e2Decomp pq) = uv := by
    dsimp only [pq]
    rw [(foldedCodeEquiv e2Decomp).apply_symm_apply, e2QubitEquiv.apply_symm_apply]
  rw [e2_foldedCodeEquiv_qubit] at happ
  have hfst := congrArg Prod.fst happ; have hsnd := congrArg Prod.snd happ
  have hp1 : (e2ToDyadicU1 pq.1).1 = uv.2 1 := congrFun hsnd 1
  have hp2 : (e2ToDyadicU1 pq.1).2 = uv.2 0 := congrFun hsnd 0
  have hd1 : (e2ToDyadicU1 pq.2).1 - (e2ToDyadicU1 pq.1).1 = uv.1 0 := congrFun hfst 0
  have hd2 : (e2ToDyadicU1 pq.2).2 - (e2ToDyadicU1 pq.1).2 = uv.1 1 := congrFun hfst 1
  exact ⟨hp1, hp2, by linear_combination hd1 + hp1, by linear_combination hd2 + hp2⟩

private theorem f2_foldedCodeEquiv_symm_qubit (uv : AbelianPauli (fun _ : Fin 2 ↦ 2)) :
    let pq := (foldedCodeEquiv f2Decomp).symm (e2QubitEquiv.symm uv)
    (f2ToDyadicV1 pq.1).1 = uv.2 1 ∧ (f2ToDyadicV1 pq.1).2 = uv.2 0 ∧
    (f2ToDyadicV1 pq.2).1 = uv.2 1 + uv.1 0 ∧ (f2ToDyadicV1 pq.2).2 = uv.2 0 + uv.1 1 := by
  intro pq
  have happ : e2QubitEquiv (foldedCodeEquiv f2Decomp pq) = uv := by
    dsimp only [pq]
    rw [(foldedCodeEquiv f2Decomp).apply_symm_apply, e2QubitEquiv.apply_symm_apply]
  rw [f2_foldedCodeEquiv_qubit] at happ
  have hfst := congrArg Prod.fst happ; have hsnd := congrArg Prod.snd happ
  have hp1 : (f2ToDyadicV1 pq.1).1 = uv.2 1 := congrFun hsnd 1
  have hp2 : (f2ToDyadicV1 pq.1).2 = uv.2 0 := congrFun hsnd 0
  have hd1 : (f2ToDyadicV1 pq.2).1 - (f2ToDyadicV1 pq.1).1 = uv.1 0 := congrFun hfst 0
  have hd2 : (f2ToDyadicV1 pq.2).2 - (f2ToDyadicV1 pq.1).2 = uv.1 1 := congrFun hfst 1
  exact ⟨hp1, hp2, by linear_combination hd1 + hp1, by linear_combination hd2 + hp2⟩

/-- Explicit stabilizer codes for the $Q_1, Q_2, Q_3$ gaugings of $E_2$ and $F_2$ (`L2025`,
`L2031`): distinct on $Q_1$ ($\langle Z \otimes I, I \otimes X \rangle \ne \langle Z \otimes Y,
I \otimes Y \rangle$) and $Q_2$ ($\langle I \otimes Z, X \otimes I \rangle \ne \langle Y \otimes Z,
Y \otimes I \rangle$), and equal on $Q_3$ ($\langle Z \otimes Z, Y \otimes X \rangle$). -/
theorem e2_f2_orbifold_codes_and_comparison :
    let ce2 (i : Fin 7) := (codeMapSubgroup e2Decomp (orbifoldSubgroup
      (higherGaugingComap e2ToDyadicU1 (e2rFamily 1 i)))).map e2QubitEquiv.toAddMonoidHom
    let cf2 (D : HigherGauging (FiniteQuadraticModule.dyadicV 1)) :=
      (codeMapSubgroup f2Decomp (orbifoldSubgroup
        (higherGaugingComap f2ToDyadicV1 D))).map e2QubitEquiv.toAddMonoidHom
    ce2 1 = AddSubgroup.closure {(0, ![1, 0]), (![0, 1], 0)} ∧
    ce2 2 = AddSubgroup.closure {(0, ![0, 1]), (![1, 0], 0)} ∧
    ce2 4 = AddSubgroup.closure {(0, ![1, 1]), (![1, 1], ![1, 0])} ∧
    cf2 f2Q1 = AddSubgroup.closure {(![0, 1], ![1, 1]), (![0, 1], ![0, 1])} ∧
    cf2 f2Q2 = AddSubgroup.closure {(![1, 0], ![1, 1]), (![1, 0], ![1, 0])} ∧
    cf2 f2Q3 = AddSubgroup.closure {(0, ![1, 1]), (![1, 1], ![1, 0])} ∧
    ce2 1 ≠ cf2 f2Q1 ∧ ce2 2 ≠ cf2 f2Q2 ∧ ce2 4 = cf2 f2Q3 := by
  intro ce2 cf2
  have hpair_sub : ∀ (g₁ g₂ : AbelianPauli (fun _ : Fin 2 ↦ 2))
      (P : AbelianPauli (fun _ : Fin 2 ↦ 2) → Prop),
      P g₁ → P g₂ → ∀ (h0 : P 0) (hadd : ∀ u v, P u → P v → P (u + v))
        (hneg : ∀ u, P u → P (-u)),
      (∀ u, P u → ∃ a b : ZMod 2, u = a.val • g₁ + b.val • g₂) →
      AddSubgroup.closure ({g₁, g₂} : Set (AbelianPauli (fun _ : Fin 2 ↦ 2))) =
        { carrier := {u | P u}, zero_mem' := h0,
          add_mem' := fun ha hb ↦ hadd _ _ ha hb, neg_mem' := fun hx ↦ hneg _ hx } :=
    fun g₁ g₂ P hg1 hg2 h0 hadd hneg hdecomp ↦ by
      ext u; change u ∈ AddSubgroup.closure {g₁, g₂} ↔ P u
      constructor
      · intro h
        induction h using AddSubgroup.closure_induction with
        | mem x hx => rcases hx with rfl | rfl <;> assumption
        | zero => exact h0
        | add x y _ _ ihx ihy => exact hadd x y ihx ihy
        | neg x _ ih => exact hneg x ih
      · intro hu; obtain ⟨a, b, rfl⟩ := hdecomp u hu
        exact AddSubgroup.add_mem _
          (AddSubgroup.nsmul_mem _ (AddSubgroup.subset_closure (by simp)) _)
          (AddSubgroup.nsmul_mem _ (AddSubgroup.subset_closure (by simp)) _)
  have h2 : ∀ a : ZMod 2, a + a = 0 := CharTwo.add_self_eq_zero
  have hlin1 : ∀ (c₁ c₂ : ZMod 2) (x₁ x₂ : AbelianPauli (fun _ : Fin 2 ↦ 2)) (i : Fin 2),
      (c₁.val • x₁ + c₂.val • x₂).1 i = c₁ * x₁.1 i + c₂ * x₂.1 i := fun c₁ c₂ x₁ x₂ i ↦ by
    change c₁.val • x₁.1 i + c₂.val • x₂.1 i = _
    rw [nsmul_eq_mul, nsmul_eq_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have hlin2 : ∀ (c₁ c₂ : ZMod 2) (x₁ x₂ : AbelianPauli (fun _ : Fin 2 ↦ 2)) (i : Fin 2),
      (c₁.val • x₁ + c₂.val • x₂).2 i = c₁ * x₁.2 i + c₂ * x₂.2 i := fun c₁ c₂ x₁ x₂ i ↦ by
    change c₁.val • x₁.2 i + c₂.val • x₂.2 i = _
    rw [nsmul_eq_mul, nsmul_eq_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have hce1 : ce2 1 = AddSubgroup.closure {(0, ![1, 0]), (![0, 1], 0)} := by
    have hcl := hpair_sub (0, ![1, 0]) (![0, 1], 0) (fun u ↦ u.1 0 = 0 ∧ u.2 1 = 0)
      (by decide) (by decide) (by decide)
      (fun u v hu hv ↦ ⟨by simp [hu.1, hv.1], by simp [hu.2, hv.2]⟩)
      (fun u hu ↦ ⟨by simp [hu.1], by simp [hu.2]⟩)
      fun u hu ↦ ⟨u.2 0, u.1 1, Prod.ext (funext fun i ↦ by fin_cases i <;> simp [hu.1])
        (funext fun i ↦ by fin_cases i <;> simp [hu.2])⟩
    rw [hcl]; ext u
    rw [AddSubgroup.mem_map_equiv, mem_codeMapSubgroup_iff,
      mem_orbifoldSubgroup_higherGaugingComap_iff, mem_orbifoldSubgroup_e2rFamily_one_iff]
    have hsym := e2_foldedCodeEquiv_symm_qubit u
    dsimp only at hsym; rw [hsym.1, hsym.2.2.1]
    change (u.2 1 = 0 ∧ u.2 1 + u.1 0 = 0) ↔ (u.1 0 = 0 ∧ u.2 1 = 0)
    exact ⟨fun ⟨ha, hb⟩ ↦ ⟨by linear_combination hb - ha, ha⟩,
      fun ⟨ha, hb⟩ ↦ ⟨hb, by rw [hb, ha, add_zero]⟩⟩
  have hce2 : ce2 2 = AddSubgroup.closure {(0, ![0, 1]), (![1, 0], 0)} := by
    have hcl := hpair_sub (0, ![0, 1]) (![1, 0], 0) (fun u ↦ u.1 1 = 0 ∧ u.2 0 = 0)
      (by decide) (by decide) (by decide)
      (fun u v hu hv ↦ ⟨by simp [hu.1, hv.1], by simp [hu.2, hv.2]⟩)
      (fun u hu ↦ ⟨by simp [hu.1], by simp [hu.2]⟩)
      fun u hu ↦ ⟨u.2 1, u.1 0, Prod.ext (funext fun i ↦ by fin_cases i <;> simp [hu.1])
        (funext fun i ↦ by fin_cases i <;> simp [hu.2])⟩
    rw [hcl]; ext u
    rw [AddSubgroup.mem_map_equiv, mem_codeMapSubgroup_iff,
      mem_orbifoldSubgroup_higherGaugingComap_iff, mem_orbifoldSubgroup_e2rFamily_two_iff]
    have hsym := e2_foldedCodeEquiv_symm_qubit u
    dsimp only at hsym; rw [hsym.2.1, hsym.2.2.2]
    change (u.2 0 = 0 ∧ u.2 0 + u.1 1 = 0) ↔ (u.1 1 = 0 ∧ u.2 0 = 0)
    exact ⟨fun ⟨ha, hb⟩ ↦ ⟨by linear_combination hb - ha, ha⟩,
      fun ⟨ha, hb⟩ ↦ ⟨hb, by rw [hb, ha, add_zero]⟩⟩
  have hce3 : ce2 4 = AddSubgroup.closure {(0, ![1, 1]), (![1, 1], ![1, 0])} := by
    have hcl := hpair_sub (0, ![1, 1]) (![1, 1], ![1, 0])
      (fun u ↦ u.1 0 + u.1 1 = 0 ∧ u.1 0 + u.2 0 + u.2 1 = 0)
      (by decide) (by decide) (by decide)
      (fun u v hu hv ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
        exact ⟨by linear_combination hu.1 + hv.1, by linear_combination hu.2 + hv.2⟩)
      (fun u hu ↦ by
        simp only [Prod.fst_neg, Prod.snd_neg, Pi.neg_apply]
        exact ⟨by linear_combination -hu.1, by linear_combination -hu.2⟩)
      fun u hu ↦ ⟨u.2 1, u.1 0, Prod.ext
        (funext (Fin.forall_fin_two.mpr ⟨by
            rw [hlin1]; change u.1 0 = u.2 1 * 0 + u.1 0 * 1; ring,
          by
            rw [hlin1]; change u.1 1 = u.2 1 * 0 + u.1 0 * 1
            linear_combination -hu.1 + h2 (u.1 1)⟩))
        (funext (Fin.forall_fin_two.mpr ⟨by
            rw [hlin2]; change u.2 0 = u.2 1 * 1 + u.1 0 * 1
            linear_combination -hu.2 + h2 (u.2 0),
          by
            rw [hlin2]; change u.2 1 = u.2 1 * 1 + u.1 0 * 0; ring⟩))⟩
    rw [hcl]; ext u
    rw [AddSubgroup.mem_map_equiv, mem_codeMapSubgroup_iff,
      mem_orbifoldSubgroup_higherGaugingComap_iff, mem_orbifoldSubgroup_e2rFamily_four_iff]
    have hsym := e2_foldedCodeEquiv_symm_qubit u
    dsimp only at hsym; rw [hsym.1, hsym.2.1, hsym.2.2.1, hsym.2.2.2]
    change (u.2 1 = u.2 0 + u.1 1 ∧ u.2 0 = u.2 1 + u.1 0) ↔
      u.1 0 + u.1 1 = 0 ∧ u.1 0 + u.2 0 + u.2 1 = 0
    constructor
    · rintro ⟨ha, hb⟩
      refine ⟨by linear_combination -ha - hb, by linear_combination -hb + h2 (u.2 0)⟩
    · rintro ⟨ha, hb⟩
      exact ⟨by linear_combination hb - ha - h2 (u.2 0),
        by linear_combination -hb + h2 (u.2 0)⟩
  have hcf1 : cf2 f2Q1 = AddSubgroup.closure {(![0, 1], ![1, 1]), (![0, 1], ![0, 1])} := by
    have hcl := hpair_sub (![0, 1], ![1, 1]) (![0, 1], ![0, 1])
      (fun u ↦ u.1 0 = 0 ∧ u.1 1 + u.2 1 = 0)
      (by decide) (by decide) (by decide)
      (fun u v hu hv ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
        exact ⟨by simp [hu.1, hv.1], by linear_combination hu.2 + hv.2⟩)
      (fun u hu ↦ by
        simp only [Prod.fst_neg, Prod.snd_neg, Pi.neg_apply]
        exact ⟨by simp [hu.1], by linear_combination -hu.2⟩)
      fun u hu ↦ ⟨u.2 0, u.1 1 - u.2 0, Prod.ext
        (funext fun i ↦ by fin_cases i <;> simp [hu.1])
        (funext (Fin.forall_fin_two.mpr ⟨by
            rw [hlin2]; change u.2 0 = u.2 0 * 1 + (u.1 1 - u.2 0) * 0; ring,
          by
            rw [hlin2]; change u.2 1 = u.2 0 * 1 + (u.1 1 - u.2 0) * 1
            linear_combination -hu.2 + h2 (u.2 1)⟩))⟩
    rw [hcl]; ext u
    rw [AddSubgroup.mem_map_equiv, mem_codeMapSubgroup_iff,
      mem_orbifoldSubgroup_higherGaugingComap_iff, mem_orbifoldSubgroup_f2Q1_iff]
    have hsym := f2_foldedCodeEquiv_symm_qubit u
    dsimp only at hsym; rw [hsym.1, hsym.2.1, hsym.2.2.1, hsym.2.2.2]
    change (u.2 1 = u.2 1 + u.1 0 ∧ u.2 0 + u.1 1 = u.2 1 + u.2 0) ↔
      u.1 0 = 0 ∧ u.1 1 + u.2 1 = 0
    constructor
    · rintro ⟨ha, hb⟩
      exact ⟨by linear_combination -ha, by linear_combination hb + h2 (u.2 1)⟩
    · rintro ⟨ha, hb⟩
      exact ⟨by linear_combination -ha, by linear_combination hb - h2 (u.2 1)⟩
  have hcf2 : cf2 f2Q2 = AddSubgroup.closure {(![1, 0], ![1, 1]), (![1, 0], ![1, 0])} := by
    have hcl := hpair_sub (![1, 0], ![1, 1]) (![1, 0], ![1, 0])
      (fun u ↦ u.1 1 = 0 ∧ u.1 0 + u.2 0 = 0)
      (by decide) (by decide) (by decide)
      (fun u v hu hv ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
        exact ⟨by simp [hu.1, hv.1], by linear_combination hu.2 + hv.2⟩)
      (fun u hu ↦ by
        simp only [Prod.fst_neg, Prod.snd_neg, Pi.neg_apply]
        exact ⟨by simp [hu.1], by linear_combination -hu.2⟩)
      fun u hu ↦ ⟨u.2 1, u.1 0 - u.2 1, Prod.ext
        (funext fun i ↦ by fin_cases i <;> simp [hu.1])
        (funext (Fin.forall_fin_two.mpr ⟨by
            rw [hlin2]; change u.2 0 = u.2 1 * 1 + (u.1 0 - u.2 1) * 1
            linear_combination -hu.2 + h2 (u.2 0),
          by
            rw [hlin2]; change u.2 1 = u.2 1 * 1 + (u.1 0 - u.2 1) * 0; ring⟩))⟩
    rw [hcl]; ext u
    rw [AddSubgroup.mem_map_equiv, mem_codeMapSubgroup_iff,
      mem_orbifoldSubgroup_higherGaugingComap_iff, mem_orbifoldSubgroup_f2Q2_iff]
    have hsym := f2_foldedCodeEquiv_symm_qubit u
    dsimp only at hsym; rw [hsym.1, hsym.2.1, hsym.2.2.1, hsym.2.2.2]
    change (u.2 0 = u.2 0 + u.1 1 ∧ u.2 1 + u.1 0 = u.2 1 + u.2 0) ↔
      u.1 1 = 0 ∧ u.1 0 + u.2 0 = 0
    constructor
    · rintro ⟨ha, hb⟩
      exact ⟨by linear_combination -ha, by linear_combination hb + h2 (u.2 0)⟩
    · rintro ⟨ha, hb⟩
      exact ⟨by linear_combination -ha, by linear_combination hb - h2 (u.2 0)⟩
  have hcf3 : cf2 f2Q3 = AddSubgroup.closure {(0, ![1, 1]), (![1, 1], ![1, 0])} := by
    have hcl := hpair_sub (0, ![1, 1]) (![1, 1], ![1, 0])
      (fun u ↦ u.1 0 + u.1 1 = 0 ∧ u.1 0 + u.2 0 + u.2 1 = 0)
      (by decide) (by decide) (by decide)
      (fun u v hu hv ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
        exact ⟨by linear_combination hu.1 + hv.1, by linear_combination hu.2 + hv.2⟩)
      (fun u hu ↦ by
        simp only [Prod.fst_neg, Prod.snd_neg, Pi.neg_apply]
        exact ⟨by linear_combination -hu.1, by linear_combination -hu.2⟩)
      fun u hu ↦ ⟨u.2 1, u.1 0, Prod.ext
        (funext (Fin.forall_fin_two.mpr ⟨by
            rw [hlin1]; change u.1 0 = u.2 1 * 0 + u.1 0 * 1; ring,
          by
            rw [hlin1]; change u.1 1 = u.2 1 * 0 + u.1 0 * 1
            linear_combination -hu.1 + h2 (u.1 1)⟩))
        (funext (Fin.forall_fin_two.mpr ⟨by
            rw [hlin2]; change u.2 0 = u.2 1 * 1 + u.1 0 * 1
            linear_combination -hu.2 + h2 (u.2 0),
          by
            rw [hlin2]; change u.2 1 = u.2 1 * 1 + u.1 0 * 0; ring⟩))⟩
    rw [hcl]; ext u
    rw [AddSubgroup.mem_map_equiv, mem_codeMapSubgroup_iff,
      mem_orbifoldSubgroup_higherGaugingComap_iff, mem_orbifoldSubgroup_f2Q3_iff]
    have hsym := f2_foldedCodeEquiv_symm_qubit u
    dsimp only at hsym; rw [hsym.1, hsym.2.1, hsym.2.2.1, hsym.2.2.2]
    change (u.2 1 = u.2 0 + u.1 1 ∧ u.2 0 = u.2 1 + u.1 0) ↔
      u.1 0 + u.1 1 = 0 ∧ u.1 0 + u.2 0 + u.2 1 = 0
    constructor
    · rintro ⟨ha, hb⟩
      refine ⟨by linear_combination -ha - hb, by linear_combination -hb + h2 (u.2 0)⟩
    · rintro ⟨ha, hb⟩
      exact ⟨by linear_combination hb - ha - h2 (u.2 0),
        by linear_combination -hb + h2 (u.2 0)⟩
  have hne1 : ce2 1 ≠ cf2 f2Q1 := fun heq ↦ by
    have hin : ((![0, 1], ![0, 1]) : AbelianPauli (fun _ : Fin 2 ↦ 2)) ∈ ce2 1 := by
      rw [heq, hcf1]; exact AddSubgroup.subset_closure (by simp)
    rw [hce1] at hin
    have hbad : ∀ u ∈ AddSubgroup.closure
        ({(0, ![1, 0]), (![0, 1], 0)} : Set (AbelianPauli (fun _ : Fin 2 ↦ 2))), u.2 1 = 0 :=
      fun u hu ↦ by
        induction hu using AddSubgroup.closure_induction with
        | mem x hx => rcases hx with rfl | rfl <;> decide
        | zero => simp
        | add x y _ _ ihx ihy =>
          simp only [Prod.snd_add, Pi.add_apply]; exact by linear_combination ihx + ihy
        | neg x _ ih => simp only [Prod.snd_neg, Pi.neg_apply]; exact by linear_combination -ih
    have h0 := hbad _ hin; revert h0; decide
  have hne2 : ce2 2 ≠ cf2 f2Q2 := fun heq ↦ by
    have hin : ((![1, 0], ![1, 0]) : AbelianPauli (fun _ : Fin 2 ↦ 2)) ∈ ce2 2 := by
      rw [heq, hcf2]; exact AddSubgroup.subset_closure (by simp)
    rw [hce2] at hin
    have hbad : ∀ u ∈ AddSubgroup.closure
        ({(0, ![0, 1]), (![1, 0], 0)} : Set (AbelianPauli (fun _ : Fin 2 ↦ 2))), u.2 0 = 0 :=
      fun u hu ↦ by
        induction hu using AddSubgroup.closure_induction with
        | mem x hx => rcases hx with rfl | rfl <;> decide
        | zero => simp
        | add x y _ _ ihx ihy =>
          simp only [Prod.snd_add, Pi.add_apply]; exact by linear_combination ihx + ihy
        | neg x _ ih => simp only [Prod.snd_neg, Pi.neg_apply]; exact by linear_combination -ih
    have h0 := hbad _ hin; revert h0; decide
  exact ⟨hce1, hce2, hce3, hcf1, hcf2, hcf3, hne1, hne2, hce3.trans hcf3.symm⟩

end E2VsF2Remark

end Papers.arxiv_2311_13680
