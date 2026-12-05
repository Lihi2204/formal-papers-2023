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

public import Papers.arxiv_2311_13680.NoGoEmbedding
public import Papers.arxiv_2311_13680.OddPrimeExamples

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Concrete Code Examples ($A_4 \times A_3$, $A_4$, $SU(3)_1$) and Errata 3 & 5

Formalization of the concrete code-map examples from Sections 3.1 ($A_4 \times A_3$), 3.4.1
($R = 1, 2$ compact boson / $A_4$), and 3.4.2 ($SU(3)_1$ WZW / $B_3$) of
`Qudit_codes_and_CFTs_arXiv.tex` (lines 806–838 and 1008–1069), together with Erratum 3
(`SU(3)_1` orbifold stabilizer generator) and Erratum 5 (`stabCond` commutator sign on $E_4$),
proved from standard Lean axioms.
-/

public section

namespace Papers.arxiv_2311_13680

open TauCeti

/-! ### 1. Sections 3.1 ($A_4 \times A_3$) and 3.4.1 ($R = 1, 2$ Compact Boson / $A_4$) -/

/-- Prime-block decomposition for $A_4 \times A_3$ (Section 3.1, L806–837). -/
abbrev a4a3Decomp : MTCDecomposition :=
  ⟨2, fun i ↦ match i with | 0 => .dyadicA 1 | 1 => aOddBlock 3 0 (by decide)⟩

theorem a4a3Decomp_dims :
    a4a3Decomp.quditDims ⟨0, ()⟩ = 4 ∧ a4a3Decomp.quditDims ⟨1, ()⟩ = 3 := ⟨rfl, rfl⟩

private theorem a3_block_applyL_eq (x : (a4a3Decomp.blocks 1).toModule) :
    (a4a3Decomp.blocks 1).applyL x () = (a4a3Decomp.blocks 1).carrierEquiv x () := by
  let v := (a4a3Decomp.blocks 1).carrierEquiv x
  have hx : x = (a4a3Decomp.blocks 1).carrierEquiv.symm v :=
    ((a4a3Decomp.blocks 1).carrierEquiv.symm_apply_apply x).symm
  have hodd : Odd 3 := by decide
  have h4 : IsCoprime ((3 ^ (0 + 1) : ℕ) : ℤ) 4 := ⟨-1, 1, by norm_num⟩
  have h1 : (a4a3Decomp.blocks 1).carrierEquiv.symm v = v () :=
    PrimeBlock.carrierEquiv_symm_odd 3 0 hodd 4 h4 v
  have h2 : (a4a3Decomp.blocks 1).applyL (v ()) () =
      ((4 : ℤ) : ZMod (3 ^ (0 + 1))) * v () :=
    PrimeBlock.applyL_odd 3 0 hodd 4 h4 (v ()) ()
  conv_lhs => rw [hx, h1, h2]
  rw [show ((4 : ℤ) : ZMod (3 ^ (0 + 1))) = 1 by decide, one_mul]

/-- Explicit Cardy code map formula on $A_4 \times A_3$ (`Qudit_codes_and_CFTs_arXiv.tex`,
Eq. 835): $\mathcal{O}_{(p_1, p_2), \overline{(p_1, p_2)}} \mapsto I_{(4)} \otimes I_{(3)} \circ
Z_{(4)}^{p_1} \otimes Z_{(3)}^{p_2}$. -/
theorem a4a3Decomp_cardy_apply (p : a4a3Decomp.toModule) :
    foldedCodeEquiv a4a3Decomp (p, p) = (0, a4a3Decomp.carrierEquiv p) := by
  rw [foldedCodeEquiv_apply, sub_self, map_zero]
  refine Prod.ext rfl (funext fun ⟨i, j⟩ ↦ ?_)
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> [left; right] <;> rfl
  rcases hi with rfl | rfl <;> cases j <;> dsimp only
  · rw [MTCDecomposition.applyL_apply, MTCDecomposition.carrierEquiv_apply]
    exact (PrimeBlock.applyL_dyadicA 1 _ ()).trans (PrimeBlock.carrierEquiv_dyadicA 1 _ ()).symm
  · rw [MTCDecomposition.applyL_apply, MTCDecomposition.carrierEquiv_apply]
    exact a3_block_applyL_eq (p 1)

/-- Single-qudit decomposition for $A_4$ (`R = 1` compact boson, Section 3.4.1). -/
abbrev a4Decomp : MTCDecomposition := ⟨1, fun _ ↦ .dyadicA 1⟩

private def dyadicCyclic2EquivZMod :
    FiniteQuadraticModule.dyadicCyclic (1 + 1) 1 ≃+ ZMod 4 where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private theorem dyadicCyclic2_quadratic_eq
    (x : FiniteQuadraticModule.dyadicCyclic (1 + 1) 1) :
    (FiniteQuadraticModule.dyadicCyclic (1 + 1) 1).quadratic x =
      ((1 * (((dyadicCyclic2EquivZMod x).val : ℤ) ^ 2) / 2 ^ (2 + 1) : ℚ) :
        AddCircle (1 : ℚ)) := by
  let v := dyadicCyclic2EquivZMod x
  have hx : x = ((v.val : ℤ) : ZMod (2 ^ (1 + 1))) := by
    change v = ((v.val : ℤ) : ZMod 4); simp
  conv_lhs => rw [hx]
  exact FiniteQuadraticModule.dyadicCyclic_quadratic_intCast (1 + 1) 1 _

private theorem dyadicCyclic2_pairing_eq
    (x y : FiniteQuadraticModule.dyadicCyclic (1 + 1) 1) :
    (FiniteQuadraticModule.dyadicCyclic (1 + 1) 1).toFiniteBilinearModule.pairing x y =
      ZMod.toRatAddCircle 4 (dyadicCyclic2EquivZMod x * dyadicCyclic2EquivZMod y) := by
  let u := dyadicCyclic2EquivZMod x
  let v := dyadicCyclic2EquivZMod y
  have hx : x = ((u.val : ℤ) : ZMod (2 ^ (1 + 1))) := by
    change u = ((u.val : ℤ) : ZMod 4); simp
  have hy : y = ((v.val : ℤ) : ZMod (2 ^ (1 + 1))) := by
    change v = ((v.val : ℤ) : ZMod 4); simp
  conv_lhs => rw [hx, hy]
  rw [FiniteQuadraticModule.dyadicCyclic_pairing_intCast]
  conv_rhs =>
    rw [show dyadicCyclic2EquivZMod x * dyadicCyclic2EquivZMod y =
        ((u.val * v.val : ℤ) : ZMod 4) by simp [u, v]]
    rw [ZMod.toRatAddCircle_intCast]
  congr 1; push_cast; ring

private theorem a4_quadratic_eq (p : a4Decomp.toModule) :
    a4Decomp.toModule.quadratic p =
      ((1 * (((a4Decomp.carrierEquiv p ⟨0, ()⟩).val : ℤ) ^ 2) / 2 ^ (2 + 1) : ℚ) :
        AddCircle (1 : ℚ)) := by
  have heq : a4Decomp.carrierEquiv p ⟨0, ()⟩ = dyadicCyclic2EquivZMod (p 0) := by
    rw [MTCDecomposition.carrierEquiv_apply]; dsimp only [a4Decomp]
    exact PrimeBlock.carrierEquiv_dyadicA 1 _ ()
  have hpi : a4Decomp.toModule.quadratic p =
      ∑ i : Fin 1, (a4Decomp.blocks i).toModule.quadratic (p i) :=
    FiniteQuadraticModule.pi_quadratic (fun i ↦ (a4Decomp.blocks i).toModule) p
  rw [heq, hpi, Fin.sum_univ_one]
  exact dyadicCyclic2_quadratic_eq (p 0)

private theorem a4_pairing_eq (x y : a4Decomp.toModule) :
    a4Decomp.toModule.toFiniteBilinearModule.pairing x y =
      ZMod.toRatAddCircle 4
        (a4Decomp.carrierEquiv x ⟨0, ()⟩ * a4Decomp.carrierEquiv y ⟨0, ()⟩) := by
  have heq : ∀ z : a4Decomp.toModule,
      a4Decomp.carrierEquiv z ⟨0, ()⟩ = dyadicCyclic2EquivZMod (z 0) := fun z ↦ by
    rw [MTCDecomposition.carrierEquiv_apply]; dsimp only [a4Decomp]
    exact PrimeBlock.carrierEquiv_dyadicA 1 _ ()
  have hpi : a4Decomp.toModule.toFiniteBilinearModule.pairing x y =
      ∑ i : Fin 1, (a4Decomp.blocks i).toModule.toFiniteBilinearModule.pairing (x i) (y i) :=
    FiniteQuadraticModule.pi_pairing (fun i ↦ (a4Decomp.blocks i).toModule) x y
  rw [heq x, heq y, hpi, Fin.sum_univ_one]
  exact dyadicCyclic2_pairing_eq (x 0) (y 0)

/-- Conformal weights / topological spins in $A_4$ (Eq. 1012): $h_0 = 0, h_2 = \frac{1}{2},
h_1 = h_3 = \frac{1}{8}$. -/
theorem topSpin_a4 :
    topSpin a4Decomp.toModule (a4Decomp.carrierEquiv.symm (fun _ ↦ 0)) = 1 ∧
    topSpin a4Decomp.toModule (a4Decomp.carrierEquiv.symm (fun _ ↦ 2)) = -1 ∧
    topSpin a4Decomp.toModule (a4Decomp.carrierEquiv.symm (fun _ ↦ 1)) =
      expCircle ((1 / 8 : ℚ) : AddCircle (1 : ℚ)) ∧
    topSpin a4Decomp.toModule (a4Decomp.carrierEquiv.symm (fun _ ↦ 3)) =
      expCircle ((1 / 8 : ℚ) : AddCircle (1 : ℚ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show (a4Decomp.carrierEquiv.symm fun _ ↦ 0) = 0 from map_zero _, topSpin_zero]
  · rw [topSpin_apply, a4_quadratic_eq, a4Decomp.carrierEquiv.apply_symm_apply]
    have hrat : ((1 * (((2 : ZMod 4).val : ℤ) ^ 2) / 2 ^ (2 + 1) : ℚ) : AddCircle (1 : ℚ)) =
        ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) := by
      congr 1; rw [show (2 : ZMod 4).val = 2 by decide]; norm_num
    rw [hrat, TauCeti.expCircle_one_div_two]
  · rw [topSpin_apply, a4_quadratic_eq, a4Decomp.carrierEquiv.apply_symm_apply]
    congr 1; congr 1; rw [show (1 : ZMod 4).val = 1 by decide]; norm_num
  · rw [topSpin_apply, a4_quadratic_eq, a4Decomp.carrierEquiv.apply_symm_apply]
    have h98 : ((1 * (((3 : ZMod 4).val : ℤ) ^ 2) / 2 ^ (2 + 1) : ℚ) : AddCircle (1 : ℚ)) =
        ((1 / 8 : ℚ) : AddCircle (1 : ℚ)) := by
      have h1 : (1 * (((3 : ZMod 4).val : ℤ) ^ 2) / 2 ^ (2 + 1) : ℚ) =
          (1 / 8 : ℚ) + ((1 : ℤ) : ℚ) * 1 := by
        rw [show (3 : ZMod 4).val = 3 by decide]; norm_num
      rw [h1, mul_one, QuotientAddGroup.eq_iff_sub_mem]
      change (1 / 8 : ℚ) + 1 - 1 / 8 ∈ AddSubgroup.zmultiples (1 : ℚ)
      simp
    rw [h98]

private theorem zmod4_two_mul_cases (m : ZMod 4) : m * 2 = 0 ∨ m * 2 = 2 := by
  fin_cases m <;> decide

private theorem a4_two_sub_cases {w : a4Decomp.toModule}
    (hw : w ∈ AddSubgroup.zmultiples (a4Decomp.carrierEquiv.symm (fun _ ↦ 2))) :
    a4Decomp.carrierEquiv w ⟨0, ()⟩ = 0 ∨ a4Decomp.carrierEquiv w ⟨0, ()⟩ = 2 := by
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hw
  have hk0 := congrArg (fun x ↦ a4Decomp.carrierEquiv x ⟨0, ()⟩) hk
  rw [map_zsmul, a4Decomp.carrierEquiv.apply_symm_apply, zsmul_eq_mul] at hk0
  rw [← hk0]; exact zmod4_two_mul_cases (k : ZMod 4)

private noncomputable def a4Z2Parity :
    AddSubgroup.zmultiples (a4Decomp.carrierEquiv.symm (fun _ ↦ 2)) →+ ZMod 2 where
  toFun g := ((a4Decomp.carrierEquiv g.1 ⟨0, ()⟩).val / 2 : ℕ)
  map_zero' := by simp
  map_add' x y := by
    rcases a4_two_sub_cases x.2 with hx | hx <;> rcases a4_two_sub_cases y.2 with hy | hy
    · simp [hx, hy]
    · simp [hx, hy]
    · simp [hx, hy]
    · simp only [Fin.isValue, AddSubgroup.coe_add, map_add, Pi.add_apply]; rw [hx, hy]; decide

private theorem toRatAddCircle_two_eq_four (z : ZMod 2) :
    ZMod.toRatAddCircle 2 z = ZMod.toRatAddCircle 4 (2 * (z.val : ZMod 4)) := by
  have hz : z = 0 ∨ z = 1 := by fin_cases z <;> [left; right] <;> rfl
  rcases hz with rfl | rfl
  · simp
  · rw [show (1 : ZMod 2).val = 1 by decide, Nat.cast_one, mul_one,
      show (1 : ZMod 2) = ((1 : ℕ) : ZMod 2) by rfl,
      show (2 : ZMod 4) = ((2 : ℕ) : ZMod 4) by rfl,
      ZMod.toRatAddCircle_natCast, ZMod.toRatAddCircle_natCast]
    congr 1; norm_num

/-- Non-anomalous $\mathbb{Z}_2$ higher gauging on $A_4$ giving the $R = 2$ compact boson. -/
noncomputable def a4Z2Gauging : HigherGauging a4Decomp.toModule where
  Q := AddSubgroup.zmultiples (a4Decomp.carrierEquiv.symm (fun _ ↦ 2))
  ξ := AddMonoidHom.mk' (fun g ↦ AddMonoidHom.mk'
      (fun h ↦ ZMod.toRatAddCircle 2 (a4Z2Parity g * a4Z2Parity h)) fun h₁ h₂ ↦ by
        rw [map_add, mul_add, map_add])
    fun g₁ g₂ ↦ CharacterModule.ext _ fun h ↦ by
      change ZMod.toRatAddCircle 2 (a4Z2Parity (g₁ + g₂) * a4Z2Parity h) =
        ZMod.toRatAddCircle 2 (a4Z2Parity g₁ * a4Z2Parity h) +
          ZMod.toRatAddCircle 2 (a4Z2Parity g₂ * a4Z2Parity h)
      rw [map_add, add_mul, map_add]
  diag_eq g := by
    change ZMod.toRatAddCircle 2 (a4Z2Parity g * a4Z2Parity g) =
      a4Decomp.toModule.quadratic g.1
    rw [a4_quadratic_eq]
    rcases a4_two_sub_cases g.2 with h0 | h2
    · have h0' : a4Z2Parity g = 0 := by simp [a4Z2Parity, h0]
      rw [h0', mul_zero, map_zero, h0, ZMod.val_zero, Nat.cast_zero]; norm_num
    · have h1' : a4Z2Parity g = 1 := by
        change (((a4Decomp.carrierEquiv g.1 ⟨0, ()⟩).val / 2 : ℕ) : ZMod 2) = 1
        rw [h2]; decide
      rw [h1', mul_one, show (1 : ZMod 2) = ((1 : ℕ) : ZMod 2) by rfl,
        ZMod.toRatAddCircle_natCast, h2, show (2 : ZMod 4).val = 2 by decide]
      congr 1; norm_num

/-- `a4Z2Gauging` is both self-dual and invertible (`Z_2` T-duality between `R=1` and `R=2`). -/
theorem a4Z2Gauging_selfDual_and_invertible :
    IsSelfDualSurface a4Z2Gauging ∧ IsInvertibleSurface a4Z2Gauging := by
  refine ⟨(isSelfDualSurface_iff_xi_symm a4Decomp.isNondegenerate a4Z2Gauging).mpr fun g h ↦ by
      change ZMod.toRatAddCircle 2 (a4Z2Parity g * a4Z2Parity h) =
        ZMod.toRatAddCircle 2 (a4Z2Parity h * a4Z2Parity g)
      rw [mul_comm],
    (isInvertibleSurface_iff a4Decomp.isNondegenerate a4Z2Gauging).mpr fun g hg ↦ ?_⟩
  let g₀ : a4Z2Gauging.Q :=
    ⟨a4Decomp.carrierEquiv.symm (fun _ ↦ 2), AddSubgroup.mem_zmultiples _⟩
  have h0 := hg g₀
  change ZMod.toRatAddCircle 2 (a4Z2Parity g₀ * a4Z2Parity g) = 0 at h0
  have hg₀p : a4Z2Parity g₀ = 1 := by
    change (((a4Decomp.carrierEquiv g₀.1 ⟨0, ()⟩).val / 2 : ℕ) : ZMod 2) = 1
    rw [show a4Decomp.carrierEquiv g₀.1 ⟨0, ()⟩ = 2 from
      congrFun (a4Decomp.carrierEquiv.apply_symm_apply _) _]
    decide
  rw [ZMod.toRatAddCircle_eq_zero, hg₀p, one_mul] at h0
  rcases a4_two_sub_cases g.2 with hzero | htwo
  · exact Subtype.ext (a4Decomp.carrierEquiv.injective (funext fun ⟨i, j⟩ ↦ by
      cases Fin.eq_zero i; cases j; simpa using hzero))
  · have h1 : a4Z2Parity g = 1 := by
      change (((a4Decomp.carrierEquiv g.1 ⟨0, ()⟩).val / 2 : ℕ) : ZMod 2) = 1
      rw [htwo]; decide
    rw [h1] at h0; exact absurd h0 (by decide)

/-- Partition function (`R = 2` compact boson, Eq. 1030) and stabilizer generators for
`a4Z2Gauging` vs `cardyGauging` (Eqs. 1020 and 1034), together with Clifford equivalence
(via `codeEquivalent_cardy_of_isInvertibleSurface_single`). -/
theorem a4_r1_r2_codes_and_equivalence
    {S₁ S₂ : Subgroup (pauliGroup a4Decomp.quditDims)}
    (hS₁ : IsStabilizerSubgroup a4Decomp.quditDims S₁)
    (hSab₁ : stabilizerAbelianSubgroup a4Decomp.quditDims S₁ =
      codeMapSubgroup a4Decomp (orbifoldSubgroup (cardyGauging a4Decomp.toModule)))
    (hS₂ : IsStabilizerSubgroup a4Decomp.quditDims S₂)
    (hSab₂ : stabilizerAbelianSubgroup a4Decomp.quditDims S₂ =
      codeMapSubgroup a4Decomp (orbifoldSubgroup a4Z2Gauging)) :
    codeMapSubgroup a4Decomp (orbifoldSubgroup (cardyGauging a4Decomp.toModule)) =
      AddSubgroup.zmultiples (0, fun _ ↦ 1) ∧
    codeMapSubgroup a4Decomp (orbifoldSubgroup a4Z2Gauging) =
      AddSubgroup.zmultiples (fun _ ↦ 2, fun _ ↦ 1) ∧
    (∀ pq : foldedBulk a4Decomp.toModule, pq ∈ orbifoldSubgroup a4Z2Gauging ↔
      (a4Decomp.carrierEquiv pq.1 ⟨0, ()⟩ = 0 ∧ a4Decomp.carrierEquiv pq.2 ⟨0, ()⟩ = 0) ∨
      (a4Decomp.carrierEquiv pq.1 ⟨0, ()⟩ = 2 ∧ a4Decomp.carrierEquiv pq.2 ⟨0, ()⟩ = 2) ∨
      (a4Decomp.carrierEquiv pq.1 ⟨0, ()⟩ = 1 ∧ a4Decomp.carrierEquiv pq.2 ⟨0, ()⟩ = 3) ∨
      (a4Decomp.carrierEquiv pq.1 ⟨0, ()⟩ = 3 ∧ a4Decomp.carrierEquiv pq.2 ⟨0, ()⟩ = 1)) ∧
    CodeEquivalent a4Decomp.quditDims S₁ S₂ := by
  have hcase0 : ∀ p q : ZMod 4, 2 * p = 0 → q - p = 0 →
      (p = 0 ∧ q = 0) ∨ (p = 2 ∧ q = 2) ∨ (p = 1 ∧ q = 3) ∨ (p = 3 ∧ q = 1) := by decide
  have hcase2 : ∀ p q : ZMod 4, 2 * p + 2 * (1 : ZMod 2).val = 0 → q - p = 2 →
      (p = 0 ∧ q = 0) ∨ (p = 2 ∧ q = 2) ∨ (p = 1 ∧ q = 3) ∨ (p = 3 ∧ q = 1) := by decide
  have horb : ∀ pq : foldedBulk a4Decomp.toModule, pq ∈ orbifoldSubgroup a4Z2Gauging ↔
      (a4Decomp.carrierEquiv pq.1 ⟨0, ()⟩ = 0 ∧ a4Decomp.carrierEquiv pq.2 ⟨0, ()⟩ = 0) ∨
      (a4Decomp.carrierEquiv pq.1 ⟨0, ()⟩ = 2 ∧ a4Decomp.carrierEquiv pq.2 ⟨0, ()⟩ = 2) ∨
      (a4Decomp.carrierEquiv pq.1 ⟨0, ()⟩ = 1 ∧ a4Decomp.carrierEquiv pq.2 ⟨0, ()⟩ = 3) ∨
      (a4Decomp.carrierEquiv pq.1 ⟨0, ()⟩ = 3 ∧ a4Decomp.carrierEquiv pq.2 ⟨0, ()⟩ = 1) := by
    intro pq
    have hdiff_mem : pq.2 - pq.1 ∈ a4Z2Gauging.Q ↔
        a4Decomp.carrierEquiv pq.2 ⟨0, ()⟩ - a4Decomp.carrierEquiv pq.1 ⟨0, ()⟩ = 0 ∨
        a4Decomp.carrierEquiv pq.2 ⟨0, ()⟩ - a4Decomp.carrierEquiv pq.1 ⟨0, ()⟩ = 2 := by
      constructor
      · intro h
        simpa [map_sub] using a4_two_sub_cases h
      · intro h
        change pq.2 - pq.1 ∈ AddSubgroup.zmultiples (a4Decomp.carrierEquiv.symm fun _ ↦ 2)
        rw [AddSubgroup.mem_zmultiples_iff]
        rcases h with h0 | h2
        · refine ⟨(0 : ℤ), a4Decomp.carrierEquiv.injective (funext fun ⟨i, j⟩ ↦ ?_)⟩
          cases Fin.eq_zero i; cases j; simp [map_sub, h0]
        · refine ⟨(1 : ℤ), a4Decomp.carrierEquiv.injective (funext fun ⟨i, j⟩ ↦ ?_)⟩
          cases Fin.eq_zero i; cases j; simp [map_sub, h2]
    rw [mem_orbifoldSubgroup_iff]; constructor
    · rintro ⟨hq, hsec⟩
      have h0 := (mem_orbifoldSector_iff_pairing a4Z2Gauging ⟨pq.2 - pq.1, hq⟩ pq.1).mp hsec
        ⟨a4Decomp.carrierEquiv.symm (fun _ ↦ 2), AddSubgroup.mem_zmultiples _⟩
      rw [a4_pairing_eq, a4Decomp.carrierEquiv.apply_symm_apply] at h0
      change ZMod.toRatAddCircle 4 (2 * a4Decomp.carrierEquiv pq.1 ⟨0, ()⟩) +
        ZMod.toRatAddCircle 2 (a4Z2Parity ⟨_, _⟩ * a4Z2Parity ⟨pq.2 - pq.1, hq⟩) = 0 at h0
      have hpar_g0 : a4Z2Parity
          ⟨a4Decomp.carrierEquiv.symm fun _ ↦ 2, AddSubgroup.mem_zmultiples _⟩ = 1 := by
        change (((a4Decomp.carrierEquiv (a4Decomp.carrierEquiv.symm fun _ ↦ 2)
          ⟨0, ()⟩).val / 2 : ℕ) : ZMod 2) = 1
        rw [congrFun (a4Decomp.carrierEquiv.apply_symm_apply _) _]; decide
      rw [hpar_g0, one_mul, toRatAddCircle_two_eq_four, ← map_add,
        ZMod.toRatAddCircle_eq_zero] at h0
      rcases hdiff_mem.mp hq with hd0 | hd2
      · have hpar0 : a4Z2Parity ⟨pq.2 - pq.1, hq⟩ = 0 := by
          simp [a4Z2Parity, map_sub, hd0]
        rw [hpar0, ZMod.val_zero, Nat.cast_zero, mul_zero, add_zero] at h0
        exact hcase0 _ _ h0 hd0
      · have hpar1 : a4Z2Parity ⟨pq.2 - pq.1, hq⟩ = 1 := by
          change (((a4Decomp.carrierEquiv (pq.2 - pq.1) ⟨0, ()⟩).val / 2 : ℕ) : ZMod 2) = 1
          rw [map_sub, Pi.sub_apply, hd2]; decide
        rw [hpar1] at h0
        exact hcase2 _ _ h0 hd2
    · have hq_cond : ∀ p q : ZMod 4,
          (p = 0 ∧ q = 0) ∨ (p = 2 ∧ q = 2) ∨ (p = 1 ∧ q = 3) ∨ (p = 3 ∧ q = 1) →
          q - p = 0 ∨ q - p = 2 := by decide
      have horb_mem : ∀ p q : ZMod 4,
          (p = 0 ∧ q = 0) ∨ (p = 2 ∧ q = 2) ∨ (p = 1 ∧ q = 3) ∨ (p = 3 ∧ q = 1) →
          ∀ k : ZMod 4, k = 0 ∨ k = 2 →
            k * p + 2 * ((((k.val / 2 : ℕ) : ZMod 2) *
              (((q - p).val / 2 : ℕ) : ZMod 2)).val : ZMod 4) = 0 := by decide
      intro hcases
      have hq : pq.2 - pq.1 ∈ a4Z2Gauging.Q := hdiff_mem.mpr (hq_cond _ _ hcases)
      refine ⟨hq, (mem_orbifoldSector_iff_pairing a4Z2Gauging ⟨pq.2 - pq.1, hq⟩ pq.1).mpr
        fun k ↦ ?_⟩
      rw [a4_pairing_eq]
      change ZMod.toRatAddCircle 4
          (a4Decomp.carrierEquiv k.1 ⟨0, ()⟩ * a4Decomp.carrierEquiv pq.1 ⟨0, ()⟩) +
        ZMod.toRatAddCircle 2 (a4Z2Parity k * a4Z2Parity ⟨pq.2 - pq.1, hq⟩) = 0
      rw [toRatAddCircle_two_eq_four, ← map_add, ZMod.toRatAddCircle_eq_zero]
      change a4Decomp.carrierEquiv k.1 ⟨0, ()⟩ * a4Decomp.carrierEquiv pq.1 ⟨0, ()⟩ +
        2 * ((((a4Decomp.carrierEquiv k.1 ⟨0, ()⟩).val / 2 : ℕ) : ZMod 2) *
          (((a4Decomp.carrierEquiv (pq.2 - pq.1) ⟨0, ()⟩).val / 2 : ℕ) : ZMod 2)).val = 0
      rw [map_sub]
      exact horb_mem _ _ hcases _ (a4_two_sub_cases k.2)
  have hcode1 : codeMapSubgroup a4Decomp (orbifoldSubgroup (cardyGauging a4Decomp.toModule)) =
      AddSubgroup.zmultiples (0, fun _ ↦ 1) := by
    rw [codeMapSubgroup_cardyGauging]
    ext ⟨α, β⟩; rw [mem_pureZSubgroup_iff, AddSubgroup.mem_zmultiples_iff]
    constructor
    · intro hα; dsimp only at hα
      refine ⟨((β ⟨0, ()⟩).val : ℤ), Prod.ext ?_ (funext fun j ↦ ?_)⟩
      · change ((β ⟨0, ()⟩).val : ℤ) • (0 : a4Decomp.quditIdx → ZMod 4) = α
        rw [smul_zero]; exact hα.symm
      · rcases j with ⟨i, j0⟩; cases Fin.eq_zero i; cases j0
        change ((β ⟨0, ()⟩).val : ℤ) • (1 : ZMod 4) = β ⟨0, ()⟩; simp
    · rintro ⟨k, hk⟩; have h1 := congrFun (congrArg Prod.fst hk) ⟨0, ()⟩
      change k • (0 : ZMod 4) = α ⟨0, ()⟩ at h1; rw [smul_zero] at h1
      funext ⟨i, j0⟩; cases Fin.eq_zero i; cases j0; exact h1.symm
  have hcode2 : codeMapSubgroup a4Decomp (orbifoldSubgroup a4Z2Gauging) =
      AddSubgroup.zmultiples (fun _ ↦ 2, fun _ ↦ 1) := by
    ext ⟨α, β⟩
    rw [mem_codeMapSubgroup_iff, horb, AddSubgroup.mem_zmultiples_iff]
    have hfold : ∀ p q : a4Decomp.toModule,
        (foldedCodeEquiv a4Decomp (p, q)).1 ⟨0, ()⟩ =
          a4Decomp.carrierEquiv q ⟨0, ()⟩ - a4Decomp.carrierEquiv p ⟨0, ()⟩ ∧
        (foldedCodeEquiv a4Decomp (p, q)).2 ⟨0, ()⟩ =
          a4Decomp.carrierEquiv p ⟨0, ()⟩ := fun p q ↦ by
      rw [foldedCodeEquiv_apply]; dsimp only; refine ⟨?_, ?_⟩
      · rw [MTCDecomposition.carrierEquiv_apply, MTCDecomposition.carrierEquiv_apply,
          MTCDecomposition.carrierEquiv_apply]
        change (PrimeBlock.dyadicA 1).carrierEquiv (q 0 - p 0) () = _
        rw [map_sub]; rfl
      · rw [MTCDecomposition.applyL_apply, MTCDecomposition.carrierEquiv_apply]
        exact (PrimeBlock.applyL_dyadicA 1 (p 0) ()).trans
          (PrimeBlock.carrierEquiv_dyadicA 1 (p 0) ()).symm
    have hsymm : a4Decomp.carrierEquiv ((foldedCodeEquiv a4Decomp).symm (α, β)).1 ⟨0, ()⟩ =
          β ⟨0, ()⟩ ∧
        a4Decomp.carrierEquiv ((foldedCodeEquiv a4Decomp).symm (α, β)).2 ⟨0, ()⟩ =
          β ⟨0, ()⟩ + α ⟨0, ()⟩ := by
      have happ := (foldedCodeEquiv a4Decomp).apply_symm_apply (α, β)
      obtain ⟨hf1, hf2⟩ := hfold ((foldedCodeEquiv a4Decomp).symm (α, β)).1
        ((foldedCodeEquiv a4Decomp).symm (α, β)).2
      have hαeq : α ⟨0, ()⟩ =
          a4Decomp.carrierEquiv ((foldedCodeEquiv a4Decomp).symm (α, β)).2 ⟨0, ()⟩ -
            a4Decomp.carrierEquiv ((foldedCodeEquiv a4Decomp).symm (α, β)).1 ⟨0, ()⟩ :=
        (congrFun (congrArg Prod.fst happ) ⟨0, ()⟩).symm.trans hf1
      have hβeq : β ⟨0, ()⟩ =
          a4Decomp.carrierEquiv ((foldedCodeEquiv a4Decomp).symm (α, β)).1 ⟨0, ()⟩ :=
        (congrFun (congrArg Prod.snd happ) ⟨0, ()⟩).symm.trans hf2
      exact ⟨hβeq.symm, by rw [hβeq, hαeq, add_sub_cancel]⟩
    rw [hsymm.1, hsymm.2]
    have hmod : ∀ m : ZMod 4,
        (m * 1 = 0 ∧ m * 1 + m * 2 = 0) ∨ (m * 1 = 2 ∧ m * 1 + m * 2 = 2) ∨
        (m * 1 = 1 ∧ m * 1 + m * 2 = 3) ∨ (m * 1 = 3 ∧ m * 1 + m * 2 = 1) :=
      fun m ↦ by fin_cases m <;> decide
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · have hα : α ⟨0, ()⟩ = 0 := by rw [h1, zero_add] at h2; exact h2
        refine ⟨(0 : ℤ), Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)⟩ <;>
          (rcases j with ⟨i, j0⟩; cases Fin.eq_zero i; cases j0; simp [hα, h1])
      · have hα : α ⟨0, ()⟩ = 0 := by
          rw [h1] at h2
          exact add_left_cancel (a := (2 : ZMod 4)) (h2.trans (add_zero 2).symm)
        refine ⟨(2 : ℤ), Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)⟩ <;>
          (rcases j with ⟨i, j0⟩; cases Fin.eq_zero i; cases j0;
            simp only [Fin.isValue, Prod.smul_mk, zsmul_eq_mul, Int.cast_ofNat,
              Pi.mul_apply, Pi.ofNat_apply, hα, h1, mul_one]); decide
      · have hα : α ⟨0, ()⟩ = 2 := by
          rw [h1] at h2
          exact add_left_cancel (a := (1 : ZMod 4)) (h2.trans (by decide : (3 : ZMod 4) = 1 + 2))
        refine ⟨(1 : ℤ), Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)⟩ <;>
          (rcases j with ⟨i, j0⟩; cases Fin.eq_zero i; cases j0; simp [hα, h1])
      · have hα : α ⟨0, ()⟩ = 2 := by
          rw [h1] at h2
          exact add_left_cancel (a := (3 : ZMod 4)) (h2.trans (by decide : (1 : ZMod 4) = 3 + 2))
        refine ⟨(3 : ℤ), Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)⟩ <;>
          (rcases j with ⟨i, j0⟩; cases Fin.eq_zero i; cases j0;
            simp only [Fin.isValue, Prod.smul_mk, zsmul_eq_mul, Int.cast_ofNat,
              Pi.mul_apply, Pi.ofNat_apply, hα, h1, mul_one]); decide
    · rintro ⟨k, hk⟩
      have hα := congrFun (congrArg Prod.fst hk) ⟨0, ()⟩
      have hβ := congrFun (congrArg Prod.snd hk) ⟨0, ()⟩
      change k • (2 : ZMod 4) = α ⟨0, ()⟩ at hα
      change k • (1 : ZMod 4) = β ⟨0, ()⟩ at hβ
      rw [← hα, ← hβ, zsmul_eq_mul, zsmul_eq_mul]
      exact hmod (k : ZMod 4)
  have hequiv : CodeEquivalent a4Decomp.quditDims S₁ S₂ :=
    codeEquivalent_symm a4Decomp.quditDims
      (codeEquivalent_cardy_of_isInvertibleSurface_single
        ((PrimeBlock.isCyclic_dyadicA 1).mpr trivial) a4Z2Gauging
        a4Z2Gauging_selfDual_and_invertible.2 hS₂ hSab₂ hS₁ hSab₁)
  exact ⟨hcode1, hcode2, horb, hequiv⟩

/-- Explicit single-site Clifford unitary `(siteHadamard)⁻¹ * sitePhase 2 * siteHadamard` mapping
the $R=1$ code generator $Z_{(4)}$ to the $R=2$ code generator $X_{(4)}^2 \circ Z_{(4)}$
(Eq. 1042). -/
theorem a4_r1_r2_explicit_clifford :
    let d := a4Decomp.quditDims
    let j₀ : a4Decomp.quditIdx := ⟨0, ()⟩
    let U := (siteHadamard d j₀)⁻¹ * sitePhase d j₀ 2 * siteHadamard d j₀
    cliffordSymplecticEquiv d U (0, fun _ ↦ 1) = (fun _ ↦ 2, fun _ ↦ 1) := by
  intro d j₀ U
  dsimp only [U]
  rw [mul_assoc, cliffordSymplecticEquiv_mul, cliffordSymplecticEquiv_mul,
    cliffordSymplecticEquiv_siteHadamard, cliffordSymplecticEquiv_sitePhase,
    cliffordSymplecticEquiv_siteHadamard_inv]
  refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
  · rcases j with ⟨i, j'⟩; cases Fin.eq_zero i; cases j'
    simp only [Fin.isValue, Pi.zero_apply, neg_zero, Function.update_self, mul_one,
      add_zero, Function.update_idem]
    decide
  · rcases j with ⟨i, j'⟩; cases Fin.eq_zero i; cases j'; simp

/-! ### 2. Section 3.4.2 ($SU(3)_1$ WZW / $B_3$) & Errata 3 and 5 -/

private noncomputable def b3BlockToOdd3 :
    FiniteQuadraticModule.Isometry (b3Decomp.blocks 0).toModule
      (FiniteQuadraticModule.oddCyclic 3 (by decide : Odd 3) 2) where
  toLinearEquiv :=
    { toFun := fun x ↦ x, invFun := fun x ↦ x, left_inv := fun _ ↦ rfl,
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  map_app' _ := rfl

/-- Canonical isometry identifying `b3Decomp.toModule` with `oddCyclic 3 _ 2`. -/
noncomputable def b3ToOdd3Isometry :
    FiniteQuadraticModule.Isometry b3Decomp.toModule
      (FiniteQuadraticModule.oddCyclic 3 (by decide : Odd 3) 2) :=
  (fin1BlockIsometry (b3Decomp.blocks 0)).trans b3BlockToOdd3

private theorem b3_carrierEquiv_eq (p : b3Decomp.toModule) :
    b3Decomp.carrierEquiv p ⟨0, ()⟩ = oddCyclicEquivZMod 3 (by decide) 2 (b3ToOdd3Isometry p) := by
  let v := (b3Decomp.blocks 0).carrierEquiv (p 0)
  have h1 : (b3Decomp.blocks 0).carrierEquiv.symm v = p 0 :=
    (b3Decomp.blocks 0).carrierEquiv.symm_apply_apply (p 0)
  have h2 : (b3Decomp.blocks 0).carrierEquiv.symm v = v () :=
    PrimeBlock.carrierEquiv_symm_odd 3 0 (by decide) 2 ⟨1, -1, by norm_num⟩ v
  have h3 : v () = oddCyclicEquivZMod 3 (by decide) 2 (b3ToOdd3Isometry p) := by
    have h4 : (p 0 : FiniteQuadraticModule.oddCyclic 3 (by decide) 2) = b3ToOdd3Isometry p := rfl
    have h5 : (v () : FiniteQuadraticModule.oddCyclic 3 (by decide) 2) = b3ToOdd3Isometry p :=
      h2.symm.trans (h1.trans h4)
    exact congrArg (oddCyclicEquivZMod 3 (by decide) 2) h5
  exact (MTCDecomposition.carrierEquiv_apply b3Decomp p ⟨0, ()⟩).trans h3

private theorem b3_applyL_eq (p : b3Decomp.toModule) :
    b3Decomp.applyL p ⟨0, ()⟩ = 2 * b3Decomp.carrierEquiv p ⟨0, ()⟩ := by
  let v := (b3Decomp.blocks 0).carrierEquiv (p 0)
  have h1 : (b3Decomp.blocks 0).carrierEquiv.symm v = p 0 :=
    (b3Decomp.blocks 0).carrierEquiv.symm_apply_apply (p 0)
  have hodd : Odd 3 := by decide
  have h2b : IsCoprime ((3 ^ (0 + 1) : ℕ) : ℤ) 2 := ⟨1, -1, by norm_num⟩
  have h2 : (b3Decomp.blocks 0).carrierEquiv.symm v = v () :=
    PrimeBlock.carrierEquiv_symm_odd 3 0 hodd 2 h2b v
  have hL0 : (b3Decomp.blocks 0).applyL (v ()) () = ((2 : ℤ) : ZMod (3 ^ (0 + 1))) * v () :=
    PrimeBlock.applyL_odd 3 0 hodd 2 h2b (v ()) ()
  have hL : (b3Decomp.blocks 0).applyL (p 0) () = 2 * v () := by
    rw [← h1, h2, hL0, show ((2 : ℤ) : ZMod (3 ^ (0 + 1))) = 2 by decide]
  exact (MTCDecomposition.applyL_apply b3Decomp p ⟨0, ()⟩).trans
    (hL.trans (congrArg (2 * ·) (MTCDecomposition.carrierEquiv_apply b3Decomp p ⟨0, ()⟩).symm))

/-- Erratum 3 & Section 3.4.2 ($SU(3)_1$ WZW / $B_3$): the Cardy CFT generates
$\langle Z_{(3)} \rangle$ (`L1057`), the $\mathbb{Z}_3$-orbifold generates
$\langle X_{(3)} \circ Z_{(3)}^2 \rangle$ (not the printed $X_{(3)} \circ Z_{(3)}$ at `L1066`),
and the two codes are Clifford equivalent via `codeEquivalent_cardy_of_isInvertibleSurface_single`.
-/
theorem su3_codes_erratum3_and_equivalence
    {S₁ S₂ : Subgroup (pauliGroup b3Decomp.quditDims)}
    (hS₁ : IsStabilizerSubgroup b3Decomp.quditDims S₁)
    (hSab₁ : stabilizerAbelianSubgroup b3Decomp.quditDims S₁ =
      codeMapSubgroup b3Decomp (orbifoldSubgroup (higherGaugingComap b3ToOdd3Isometry
        (bOddGauging (by decide : Odd 3) ⊥))))
    (hS₂ : IsStabilizerSubgroup b3Decomp.quditDims S₂)
    (hSab₂ : stabilizerAbelianSubgroup b3Decomp.quditDims S₂ =
      codeMapSubgroup b3Decomp (orbifoldSubgroup (higherGaugingComap b3ToOdd3Isometry
        (bOddGauging (by decide : Odd 3) ⊤)))) :
    let D₀ := higherGaugingComap b3ToOdd3Isometry (bOddGauging (by decide : Odd 3) ⊥)
    let D₁ := higherGaugingComap b3ToOdd3Isometry (bOddGauging (by decide : Odd 3) ⊤)
    codeMapSubgroup b3Decomp (orbifoldSubgroup D₀) =
      AddSubgroup.zmultiples (0, fun _ ↦ 1) ∧
    codeMapSubgroup b3Decomp (orbifoldSubgroup D₁) =
      AddSubgroup.zmultiples (fun _ ↦ 1, fun _ ↦ 2) ∧
    (fun _ ↦ (1 : ZMod 3), fun _ ↦ (1 : ZMod 3)) ∉
      codeMapSubgroup b3Decomp (orbifoldSubgroup D₁) ∧
    CodeEquivalent b3Decomp.quditDims S₁ S₂ := by
  intro D₀ D₁
  have hodd_eq : ∀ p : b3Decomp.toModule,
      oddCyclicEquivZMod 3 (by decide) 2 (b3ToOdd3Isometry p) =
        b3Decomp.carrierEquiv p ⟨0, ()⟩ := fun p ↦ (b3_carrierEquiv_eq p).symm
  have hfold : ∀ p q : b3Decomp.toModule,
      (foldedCodeEquiv b3Decomp (p, q)).1 ⟨0, ()⟩ =
        b3Decomp.carrierEquiv q ⟨0, ()⟩ - b3Decomp.carrierEquiv p ⟨0, ()⟩ ∧
      (foldedCodeEquiv b3Decomp (p, q)).2 ⟨0, ()⟩ =
        2 * b3Decomp.carrierEquiv p ⟨0, ()⟩ := fun p q ↦ by
    rw [foldedCodeEquiv_apply]; dsimp only
    exact ⟨by rw [← hodd_eq, ← hodd_eq, map_sub, ← hodd_eq, map_sub], b3_applyL_eq p⟩
  have hsymm : ∀ (α β : b3Decomp.quditIdx → ZMod 3),
      b3Decomp.carrierEquiv ((foldedCodeEquiv b3Decomp).symm (α, β)).1 ⟨0, ()⟩ = 2 * β ⟨0, ()⟩ ∧
      b3Decomp.carrierEquiv ((foldedCodeEquiv b3Decomp).symm (α, β)).2 ⟨0, ()⟩ =
        2 * β ⟨0, ()⟩ + α ⟨0, ()⟩ := by
    intro α β
    have happ := (foldedCodeEquiv b3Decomp).apply_symm_apply (α, β)
    obtain ⟨hf1, hf2⟩ := hfold ((foldedCodeEquiv b3Decomp).symm (α, β)).1
      ((foldedCodeEquiv b3Decomp).symm (α, β)).2
    have hαeq : α ⟨0, ()⟩ =
        b3Decomp.carrierEquiv ((foldedCodeEquiv b3Decomp).symm (α, β)).2 ⟨0, ()⟩ -
          b3Decomp.carrierEquiv ((foldedCodeEquiv b3Decomp).symm (α, β)).1 ⟨0, ()⟩ :=
      (congrFun (congrArg Prod.fst happ) ⟨0, ()⟩).symm.trans hf1
    have hβeq : β ⟨0, ()⟩ =
        2 * b3Decomp.carrierEquiv ((foldedCodeEquiv b3Decomp).symm (α, β)).1 ⟨0, ()⟩ :=
      (congrFun (congrArg Prod.snd happ) ⟨0, ()⟩).symm.trans hf2
    have h4 : (4 : ZMod 3) = 1 := by decide
    have hp1 : b3Decomp.carrierEquiv ((foldedCodeEquiv b3Decomp).symm (α, β)).1 ⟨0, ()⟩ =
        2 * β ⟨0, ()⟩ := by
      calc b3Decomp.carrierEquiv ((foldedCodeEquiv b3Decomp).symm (α, β)).1 ⟨0, ()⟩
          = 4 * b3Decomp.carrierEquiv ((foldedCodeEquiv b3Decomp).symm (α, β)).1 ⟨0, ()⟩ := by
            rw [h4, one_mul]
        _ = 2 * (2 * b3Decomp.carrierEquiv
            ((foldedCodeEquiv b3Decomp).symm (α, β)).1 ⟨0, ()⟩) := by ring
        _ = 2 * β ⟨0, ()⟩ := by rw [hβeq]
    exact ⟨hp1, by rw [hαeq, hp1, add_sub_cancel]⟩
  have htop0 : orbifoldSubgroup D₀ = orbifoldSubgroup (cardyGauging b3Decomp.toModule) := by
    ext pq
    dsimp only [D₀]
    rw [mem_orbifoldSubgroup_higherGaugingComap_iff, (b3_orbifoldSubgroup_mem _).1,
      mem_orbifoldSubgroup_cardyGauging_iff, hodd_eq, hodd_eq]
    constructor
    · intro h
      exact b3Decomp.carrierEquiv.injective (funext fun ⟨i, j⟩ ↦ by
        cases Fin.eq_zero i; cases j; exact h)
    · intro h; rw [h]
  have hcode1 : codeMapSubgroup b3Decomp (orbifoldSubgroup D₀) =
      AddSubgroup.zmultiples (0, fun _ ↦ 1) := by
    rw [htop0, codeMapSubgroup_cardyGauging]
    ext ⟨α, β⟩; rw [mem_pureZSubgroup_iff, AddSubgroup.mem_zmultiples_iff]
    constructor
    · intro hα; dsimp only at hα
      refine ⟨((β ⟨0, ()⟩).val : ℤ), Prod.ext ?_ (funext fun j ↦ ?_)⟩
      · change ((β ⟨0, ()⟩).val : ℤ) • (0 : b3Decomp.quditIdx → ZMod 3) = α
        rw [smul_zero]; exact hα.symm
      · rcases j with ⟨i, j0⟩; cases Fin.eq_zero i; cases j0
        change ((β ⟨0, ()⟩).val : ℤ) • (1 : ZMod 3) = β ⟨0, ()⟩; simp
    · rintro ⟨k, hk⟩; have h1 := congrFun (congrArg Prod.fst hk) ⟨0, ()⟩
      change k • (0 : ZMod 3) = α ⟨0, ()⟩ at h1; rw [smul_zero] at h1
      funext ⟨i, j0⟩; cases Fin.eq_zero i; cases j0; exact h1.symm
  have hcode2 : codeMapSubgroup b3Decomp (orbifoldSubgroup D₁) =
      AddSubgroup.zmultiples (fun _ ↦ 1, fun _ ↦ 2) := by
    ext ⟨α, β⟩
    dsimp only [D₁]
    rw [mem_codeMapSubgroup_iff, mem_orbifoldSubgroup_higherGaugingComap_iff,
      (b3_orbifoldSubgroup_mem _).2, hodd_eq, hodd_eq, AddSubgroup.mem_zmultiples_iff]
    rw [(hsymm α β).1, (hsymm α β).2]
    constructor
    · intro heq
      have h4β : 4 * β ⟨0, ()⟩ + α ⟨0, ()⟩ = 0 := by linear_combination heq
      have hαeq : β ⟨0, ()⟩ = 2 * α ⟨0, ()⟩ := by
        have h4 : (4 : ZMod 3) = 1 := by decide
        rw [h4, one_mul] at h4β
        calc β ⟨0, ()⟩ = -α ⟨0, ()⟩ := eq_neg_of_add_eq_zero_left h4β
          _ = (-1 : ZMod 3) * α ⟨0, ()⟩ := by ring
          _ = 2 * α ⟨0, ()⟩ := by rw [show (-1 : ZMod 3) = 2 by decide]
      refine ⟨((α ⟨0, ()⟩).val : ℤ), Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)⟩ <;>
        (rcases j with ⟨i, j0⟩; cases Fin.eq_zero i; cases j0)
      · change ((α ⟨0, ()⟩).val : ℤ) • (1 : ZMod 3) = α ⟨0, ()⟩; simp
      · change ((α ⟨0, ()⟩).val : ℤ) • (2 : ZMod 3) = β ⟨0, ()⟩
        rw [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_zmod_val, hαeq, mul_comm]
    · rintro ⟨k, hk⟩
      have hα := congrFun (congrArg Prod.fst hk) ⟨0, ()⟩
      have hβ := congrFun (congrArg Prod.snd hk) ⟨0, ()⟩
      change k • (1 : ZMod 3) = α ⟨0, ()⟩ at hα
      change k • (2 : ZMod 3) = β ⟨0, ()⟩ at hβ
      rw [← hα, ← hβ, zsmul_eq_mul, zsmul_eq_mul, mul_one,
        show (2 : ZMod 3) * (k * 2) + k = 5 * (k : ZMod 3) by ring,
        show -(2 * ((k : ZMod 3) * 2)) = -4 * (k : ZMod 3) by ring,
        show (5 : ZMod 3) = -4 by decide]
  have hnotmem : (fun _ ↦ (1 : ZMod 3), fun _ ↦ (1 : ZMod 3)) ∉
      codeMapSubgroup b3Decomp (orbifoldSubgroup D₁) := by
    rw [hcode2, AddSubgroup.mem_zmultiples_iff]; rintro ⟨k, hk⟩
    have hα := congrFun (congrArg Prod.fst hk) ⟨0, ()⟩
    have hβ := congrFun (congrArg Prod.snd hk) ⟨0, ()⟩
    change k • (1 : ZMod 3) = 1 at hα
    change k • (2 : ZMod 3) = 1 at hβ
    have hk' : (2 : ZMod 3) * 1 = 1 := by
      calc (2 : ZMod 3) * 1 = 2 * (k • (1 : ZMod 3)) := by rw [hα]
        _ = k • (2 : ZMod 3) := by rw [zsmul_eq_mul, zsmul_eq_mul, mul_one]; ring
        _ = 1 := hβ
    exact absurd hk' (by decide)
  have hodd3 : Odd 3 := by decide
  have hnd : (FiniteQuadraticModule.oddCyclic 3 hodd3 2).IsNondegenerate :=
    (FiniteQuadraticModule.isNondegenerate_oddCyclic_iff 3 hodd3 2).mpr (by decide)
  have hinv_b3 : IsInvertibleSurface (bOddGauging hodd3 ⊤) := by
    rw [isInvertibleSurface_iff hnd]
    intro g hg
    have hgmem : (oddCyclicEquivZMod 3 hodd3 2).symm 1 ∈ (bOddGauging hodd3 ⊤).Q :=
      (bOddGauging_Q hodd3 ⊤).symm ▸ trivial
    have h1 := hg ⟨(oddCyclicEquivZMod 3 hodd3 2).symm 1, hgmem⟩
    rw [bOddGauging_xi, (oddCyclicEquivZMod 3 hodd3 2).apply_symm_apply,
      one_mul, ZMod.toRatAddCircle_eq_zero] at h1
    exact Subtype.ext ((oddCyclicEquivZMod 3 hodd3 2).injective (h1.trans (map_zero _).symm))
  have hinv : IsInvertibleSurface D₁ :=
    (isInvertibleSurface_higherGaugingComap_iff b3Decomp.isNondegenerate hnd
      b3ToOdd3Isometry _).mpr hinv_b3
  have hb3cyc : (b3Decomp.blocks 0).IsCyclic :=
    (PrimeBlock.isCyclic_odd 3 0 _ 2 _).mpr trivial
  have hSab1' : stabilizerAbelianSubgroup b3Decomp.quditDims S₁ =
      codeMapSubgroup b3Decomp (orbifoldSubgroup (cardyGauging b3Decomp.toModule)) := by
    rw [hSab₁, htop0]
  have hequiv : CodeEquivalent b3Decomp.quditDims S₁ S₂ :=
    codeEquivalent_symm b3Decomp.quditDims
      (codeEquivalent_cardy_of_isInvertibleSurface_single hb3cyc D₁ hinv hS₂ hSab₂ hS₁ hSab1')
  exact ⟨hcode1, hcode2, hnotmem, hequiv⟩

/-- Single-block decomposition for $E_4$ (`dyadicU 2`). -/
abbrev e4Decomp : MTCDecomposition := ⟨1, fun _ ↦ .dyadicE 1⟩

private noncomputable def e4BlockToDyadicU2 :
    FiniteQuadraticModule.Isometry (e4Decomp.blocks 0).toModule
      (FiniteQuadraticModule.dyadicU 2) where
  toLinearEquiv :=
    { toFun := fun x ↦ x, invFun := fun x ↦ x, left_inv := fun _ ↦ rfl,
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  map_app' _ := rfl

/-- Canonical isometry identifying `e4Decomp.toModule` with `dyadicU 2`. -/
noncomputable def e4ToDyadicU2 :
    FiniteQuadraticModule.Isometry e4Decomp.toModule (FiniteQuadraticModule.dyadicU 2) :=
  (fin1BlockIsometry (e4Decomp.blocks 0)).trans e4BlockToDyadicU2

private theorem e4ToDyadicU2_apply (x : e4Decomp.toModule) : e4ToDyadicU2 x = x 0 := rfl

private theorem higherGauging_xi_eq_of_eq {A : FiniteQuadraticModule.{0}}
    {D₁ D₂ : HigherGauging A} (h : D₁ = D₂) (g h' : A) (hg₁ : g ∈ D₁.Q) (hh₁ : h' ∈ D₁.Q) :
    D₁.ξ ⟨g, hg₁⟩ ⟨h', hh₁⟩ =
      D₂.ξ ⟨g, (congrArg HigherGauging.Q h) ▸ hg₁⟩
        ⟨h', (congrArg HigherGauging.Q h) ▸ hh₁⟩ := by
  subst h; rfl

private theorem e4Comap_e2rFive_xi (g h : (higherGaugingComap e4ToDyadicU2 (e2rFamily 2 5)).Q) :
    (higherGaugingComap e4ToDyadicU2 (e2rFamily 2 5)).ξ g h =
      ZMod.toRatAddCircle (2 ^ 2) ((e4ToDyadicU2 h.1).1 * (e4ToDyadicU2 g.1).2) := by
  rw [higherGaugingComap_xi]
  exact (higherGauging_xi_eq_of_eq (e2rFamily_five 2) _ _ g.2 h.2).trans
    (e2rTrivialGauging_xi 2 ⊤ _ _)

/-- **Erratum 5 (`eq:stabCond`, `L866`)**: for `e4Decomp` (`E_4`) and the non-self-dual gauging
`e2rFamily 2 5` (`Q = ⊤`, trivial discrete torsion), the actual commutator phase of the images of
`pq₁ = ((0, 0), (0, 1))` (`g₁ = (0, 1)`) and `pq₂ = ((3, 0), (0, 0))` (`g₂ = (1, 0)`) is `+i`,
whereas the printed formula $\Xi(g_2, g_1)\Xi(g_1, g_2)^{-1}$ evaluates to `-i`. -/
theorem erratum5_stabCond_counterexample :
    let D : HigherGauging e4Decomp.toModule := higherGaugingComap e4ToDyadicU2 (e2rFamily 2 5)
    let pq₁ : foldedBulk e4Decomp.toModule := (fun _ ↦ (0, 0), fun _ ↦ (0, 1))
    let pq₂ : foldedBulk e4Decomp.toModule := (fun _ ↦ (3, 0), fun _ ↦ (0, 0))
    have h1 : pq₁ ∈ orbifoldSubgroup D := by
      dsimp only [D]
      rw [mem_orbifoldSubgroup_higherGaugingComap_iff, e4ToDyadicU2_apply, e4ToDyadicU2_apply,
        mem_orbifoldSubgroup_e2rFamily_five_iff]
      exact ⟨rfl, rfl⟩
    have h2 : pq₂ ∈ orbifoldSubgroup D := by
      dsimp only [D]
      rw [mem_orbifoldSubgroup_higherGaugingComap_iff, e4ToDyadicU2_apply, e4ToDyadicU2_apply,
        mem_orbifoldSubgroup_e2rFamily_five_iff]
      exact ⟨rfl, rfl⟩
    let g₁ : D.Q := ⟨pq₁.2 - pq₁.1, ((mem_orbifoldSubgroup_iff D pq₁).mp h1).1⟩
    let g₂ : D.Q := ⟨pq₂.2 - pq₂.1, ((mem_orbifoldSubgroup_iff D pq₂).mp h2).1⟩
    expCircle (symplecticPairing e4Decomp.quditDims
        (foldedCodeEquiv e4Decomp pq₁) (foldedCodeEquiv e4Decomp pq₂)) = Complex.I ∧
    D.xiComplex g₂ g₁ * (D.xiComplex g₁ g₂)⁻¹ = -Complex.I ∧
    Complex.I ≠ -Complex.I := by
  intro D pq₁ pq₂ h1 h2 g₁ g₂
  have h1' := (mem_orbifoldSubgroup_iff D pq₁).mp h1
  have h2' := (mem_orbifoldSubgroup_iff D pq₂).mp h2
  have hcomm := expCircle_symplecticPairing_orbifoldSubgroup e4Decomp D h1'.1 h1'.2 h2'.1 h2'.2
  have hξ12 : D.ξ g₁ g₂ = ((1 / 4 : ℚ) : AddCircle (1 : ℚ)) := by
    change (higherGaugingComap e4ToDyadicU2 (e2rFamily 2 5)).ξ g₁ g₂ = _
    rw [e4Comap_e2rFive_xi, e4ToDyadicU2_apply, e4ToDyadicU2_apply]
    change ZMod.toRatAddCircle (2 ^ 2) ((pq₂.2 0 - pq₂.1 0).1 * (pq₁.2 0 - pq₁.1 0).2) = _
    have hp2 : (pq₂.2 0 - pq₂.1 0 : ZMod 4 × ZMod 4).1 = 1 := by decide
    have hp1 : (pq₁.2 0 - pq₁.1 0 : ZMod 4 × ZMod 4).2 = 1 := by decide
    rw [hp2, hp1, mul_one,
      show (1 : ZMod (2 ^ 2)) = ((1 : ℕ) : ZMod 4) by decide, ZMod.toRatAddCircle_natCast]
    congr 1
  have hξ21 : D.ξ g₂ g₁ = 0 := by
    change (higherGaugingComap e4ToDyadicU2 (e2rFamily 2 5)).ξ g₂ g₁ = _
    rw [e4Comap_e2rFive_xi, e4ToDyadicU2_apply, e4ToDyadicU2_apply]
    change ZMod.toRatAddCircle (2 ^ 2) ((pq₁.2 0 - pq₁.1 0).1 * (pq₂.2 0 - pq₂.1 0).2) = _
    have hp1 : (pq₁.2 0 - pq₁.1 0 : ZMod 4 × ZMod 4).1 = 0 := by decide
    rw [hp1, zero_mul, map_zero]
  have hx12 : D.xiComplex g₁ g₂ = Complex.I := by
    rw [HigherGauging.xiComplex_apply, hξ12, expCircle_coe]
    rw [show 2 * (Real.pi : ℂ) * Complex.I * ((1 / 4 : ℚ) : ℂ) =
        (Real.pi : ℂ) / 2 * Complex.I by push_cast; ring, Complex.exp_pi_div_two_mul_I]
  have hx21 : D.xiComplex g₂ g₁ = 1 := by
    rw [HigherGauging.xiComplex_apply, hξ21, AddChar.map_zero_eq_one]
  have hact : expCircle (symplecticPairing e4Decomp.quditDims
      (foldedCodeEquiv e4Decomp pq₁) (foldedCodeEquiv e4Decomp pq₂)) = Complex.I := by
    rw [hcomm, hx21, hx12, inv_one, one_mul]
  have hprt : D.xiComplex g₂ g₁ * (D.xiComplex g₁ g₂)⁻¹ = -Complex.I := by
    rw [hx21, hx12, one_mul, Complex.inv_I]
  exact ⟨hact, hprt, fun h ↦ by
    have him := congrArg Complex.im h; norm_num at him⟩

end Papers.arxiv_2311_13680
