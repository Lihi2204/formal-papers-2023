module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivam Nadimpalli, Natalie Parham,
   Francisca Vasconcelos, Henry Yuen, "On the Pauli Spectrum of QAC0", arXiv:2311.09631,
   https://arxiv.org/abs/2311.09631, DOI: https://doi.org/10.1145/3618260.3649662. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Chernoff
public import CslibFrontier.Probability.MedianTrick
public import Papers.arxiv_2311_09631.AuxChannels
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

/-!
# Convex CPTP Projection and Classical Shadow Tomography

This module formalizes Appendix B (`sections/combination-channels.tex`) and the Classical Shadow
Tomography theorem (Theorem 28, `thm:CST`, Huang--Kueng--Preskill 2020) from Section 4 of
*On the Pauli Spectrum of QAC0* (`arXiv:2311.09631`), completely under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):
- **Appendix B (`thm:firstopt`)**: `first_order_optimality_condition` for convex differentiable
  minimization over a convex set in a real inner product space, and exact Frobenius projection
  `choiProject` onto the closed convex set `choiSpace n l` of valid CPTP Choi matrices,
  together with the equivalent error formulation `choiProject_error_formulation` (`eqn:min_e`).
- **Theorem 28 (`thm:CST`)**: `classical_shadow_tomography` via random single-qubit Pauli basis
  measurements (`shadowPMF`), unbiased estimator `shadowEstimator` with variance at most `3^k`,
  and median-of-means amplification (`Cslib.Probability.PMF.pi_sum_ge_one_add_mul_of_le_one`).

## Main definitions

* `Papers.arxiv_2311_09631.choiSpace`, `Papers.arxiv_2311_09631.choiProject`:
  space of valid CPTP Choi matrices and exact Frobenius projection onto it.
* `Papers.arxiv_2311_09631.PauliBasis`, `Papers.arxiv_2311_09631.shadowPMF`,
  `Papers.arxiv_2311_09631.shadowEstimator`: random Pauli measurement model for CST.
* `Papers.arxiv_2311_09631.lowDegreePaulis`: the set `F_k` of `m`-qubit Paulis of degree `≤ k`.

## Main results

* `Papers.arxiv_2311_09631.first_order_optimality_condition`: Fact (`thm:firstopt`).
* `Papers.arxiv_2311_09631.choiProject_dist_le`: Frobenius projection reduces error.
* `Papers.arxiv_2311_09631.choiProject_error_formulation`: Equation `eqn:min_e`.
* `Papers.arxiv_2311_09631.three_pow_mul_card_lowDegreePaulis_le`: `3^k |F_k| ≤ 21 (3 m)^k`.
* `Papers.arxiv_2311_09631.classical_shadow_tomography`: Theorem 28 (`thm:CST`).
-/

public section

namespace Papers.arxiv_2311_09631

open Matrix Finset
open scoped BigOperators Kronecker ComplexOrder

/-! ### Appendix B: First-Order Optimality Condition and Convex CPTP Projection -/

/-- **Fact (`thm:firstopt`, First-Order Optimality Condition)**:
for a convex function `f` on a convex set `𝒳` in a real inner product space `E`, with Fréchet
gradient `g` at a feasible point `X ∈ 𝒳`, `X` minimizes `f` on `𝒳` if and only if
`∀ Y ∈ 𝒳, 0 ≤ ⟪g, Y - X⟫_ℝ`. -/
theorem first_order_optimality_condition {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {𝒳 : Set E} (h𝒳 : Convex ℝ 𝒳) {f : E → ℝ}
    (hf : ConvexOn ℝ 𝒳 f) {X g : E} (hX : X ∈ 𝒳)
    (hgrad : HasFDerivAt f (innerSL ℝ g) X) :
    (∀ Y ∈ 𝒳, f X ≤ f Y) ↔ ∀ Y ∈ 𝒳, 0 ≤ inner ℝ g (Y - X) := by
  constructor
  · intro hmin Y hY
    have hlin : HasDerivAt (fun t : ℝ => X + t • (Y - X)) (Y - X) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (Y - X) |>.const_add X
    have hgrad' : HasFDerivAt f (innerSL ℝ g) (X + (0 : ℝ) • (Y - X)) := by simpa using hgrad
    have hcurve := hgrad'.comp_hasDerivAt 0 hlin
    have hge : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        0 ≤ (f (X + t • (Y - X)) - f X) / t := by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
      have hmem : X + t • (Y - X) ∈ 𝒳 := by
        have hconv := h𝒳 hX hY (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
        have heq : (1 - t) • X + t • Y = X + t • (Y - X) := by
          rw [sub_smul, one_smul, smul_sub]; abel
        exact heq ▸ hconv
      exact div_nonneg (sub_nonneg.mpr (hmin _ hmem)) ht.1.le
    have hlim : Filter.Tendsto (fun t : ℝ => (f (X + t • (Y - X)) - f X) / t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (inner ℝ g (Y - X))) := by
      have := hcurve.tendsto_slope_zero_right
      simpa [Function.comp_def, innerSL_apply_apply, smul_eq_mul, div_eq_inv_mul] using this
    exact ge_of_tendsto hlim hge
  · intro hopt Y hY
    have hlin : HasDerivAt (fun t : ℝ => X + t • (Y - X)) (Y - X) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (Y - X) |>.const_add X
    have hgrad' : HasFDerivAt f (innerSL ℝ g) (X + (0 : ℝ) • (Y - X)) := by simpa using hgrad
    have hcurve := hgrad'.comp_hasDerivAt 0 hlin
    have hle : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        (f (X + t • (Y - X)) - f X) / t ≤ f Y - f X := by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
      have hconv := hf.2 hX hY (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
      have heq : (1 - t) • X + t • Y = X + t • (Y - X) := by
        rw [sub_smul, one_smul, smul_sub]; abel
      rw [heq] at hconv
      rw [div_le_iff₀ ht.1]
      simp only [smul_eq_mul] at hconv
      linarith
    have hlim : Filter.Tendsto (fun t : ℝ => (f (X + t • (Y - X)) - f X) / t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (inner ℝ g (Y - X))) := by
      have := hcurve.tendsto_slope_zero_right
      simpa [Function.comp_def, innerSL_apply_apply, smul_eq_mul, div_eq_inv_mul] using this
    have hbound : inner ℝ g (Y - X) ≤ f Y - f X := le_of_tendsto hlim hle
    linarith [hopt Y hY]

/-- The set `C_{n, l}` of valid Choi representations of `n`-to-`l`-qubit CPTP channels:
positive semidefinite matrices `Φ` with `Tr_out(Φ) = I_n`. -/
def choiSpace (n l : ℕ) : Set (Matrix (Fin (n + l) → Bool) (Fin (n + l) → Bool) ℂ) :=
  { Φ | Φ.PosSemidef ∧ partialTraceOut n l Φ = 1 }

theorem mem_choiSpace_iff {n l : ℕ} {Φ : Matrix (Fin (n + l) → Bool) (Fin (n + l) → Bool) ℂ} :
    Φ ∈ choiSpace n l ↔ Φ.PosSemidef ∧ partialTraceOut n l Φ = 1 := by rfl

theorem choiRep_mem_choiSpace {n l : ℕ} (E : QuantumChannel n l) :
    choiRep E ∈ choiSpace n l := by
  have h : choiRep E = choiRepOf E.toLinearMap := by
    ext z w; exact (choiRep_apply E z w).trans (choiRepOf_apply E.toLinearMap z w).symm
  exact ⟨h ▸ E.choi_posSemidef, partialTraceOut_choiRep E⟩

/-- A matrix in `choiSpace n l` is the Choi representation of a genuine `QuantumChannel n l`. -/
noncomputable def channelOfChoi {n l : ℕ}
    {Φ : Matrix (Fin (n + l) → Bool) (Fin (n + l) → Bool) ℂ}
    (hΦ : Φ ∈ choiSpace n l) : QuantumChannel n l :=
  let E : Matrix (Fin n → Bool) (Fin n → Bool) ℂ →ₗ[ℂ]
      Matrix (Fin l → Bool) (Fin l → Bool) ℂ :=
    { toFun := fun ρ => partialTraceIn n l (Φ * qubitKron ρᵀ 1)
      map_add' := fun A B => by
        rw [Matrix.transpose_add, qubitKron_add_left, Matrix.mul_add, partialTraceIn_add]
      map_smul' := fun c A => by
        rw [Matrix.transpose_smul, qubitKron_smul_left, Matrix.mul_smul, partialTraceIn_smul,
          RingHom.id_apply] }
  have hsum : ∀ (f : (Fin (n + l) → Bool) → ℂ),
      ∑ x, f x = ∑ a, ∑ b, f ((finAddEquiv n l).symm (a, b)) := fun f => by
    rw [← (finAddEquiv n l).symm.sum_comp, Fintype.sum_prod_type]
  have hchoi : choiRepOf E = Φ := by
    ext z w
    simp only [choiRepOf_apply, E, LinearMap.coe_mk, AddHom.coe_mk, partialTraceIn_apply,
      Matrix.mul_apply, qubitKron_apply, Matrix.transpose_apply, Matrix.one_apply,
      Matrix.single_apply]
    have hinner : ∀ x,
        (∑ k, Φ ((finAddEquiv n l).symm (x, (finAddEquiv n l z).2)) k *
          ((if (finAddEquiv n l z).1 =
              (finAddEquiv n l ((finAddEquiv n l).symm (x, (finAddEquiv n l w).2))).1 ∧
              (finAddEquiv n l w).1 = (finAddEquiv n l k).1 then 1 else 0) *
            if (finAddEquiv n l k).2 =
              (finAddEquiv n l ((finAddEquiv n l).symm (x, (finAddEquiv n l w).2))).2 then
              1 else 0)) =
        ∑ a, ∑ b,
          Φ ((finAddEquiv n l).symm (x, (finAddEquiv n l z).2)) ((finAddEquiv n l).symm (a, b)) *
            ((if (finAddEquiv n l z).1 = x ∧ (finAddEquiv n l w).1 = a then 1 else 0) *
              if b = (finAddEquiv n l w).2 then 1 else 0) := fun x => by
      rw [hsum]
      simp only [Equiv.apply_symm_apply]
    rw [Finset.sum_congr rfl fun x _ => hinner x]
    rw [Finset.sum_eq_single (finAddEquiv n l z).1
      (fun x _ hx => Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
        simp [Ne.symm hx])
      (by simp)]
    rw [Finset.sum_eq_single (finAddEquiv n l w).1
      (fun a _ ha => Finset.sum_eq_zero fun b _ => by simp [Ne.symm ha])
      (by simp)]
    rw [Finset.sum_eq_single (finAddEquiv n l w).2
      (fun b _ hb => by simp [hb])
      (by simp)]
    simp
  { toLinearMap := E
    choi_posSemidef := hchoi ▸ hΦ.1
    trace_preserving := fun ρ => by
      have htr : (E ρ).trace = (Φ * qubitKron ρᵀ 1).trace := trace_partialTraceIn _
      rw [htr]
      have hpair : (Φ * qubitKron ρᵀ 1).trace = (partialTraceOut n l Φ * ρᵀ).trace := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, qubitKron_apply,
          partialTraceOut_apply, Matrix.one_apply]
        rw [hsum]
        simp only [Equiv.apply_symm_apply]
        have hstep (x : Fin n → Bool) (y : Fin l → Bool) :
            (∑ k, Φ ((finAddEquiv n l).symm (x, y)) k *
              (ρᵀ (finAddEquiv n l k).1 x * if (finAddEquiv n l k).2 = y then 1 else 0)) =
            ∑ a, Φ ((finAddEquiv n l).symm (x, y)) ((finAddEquiv n l).symm (a, y)) * ρᵀ a x := by
          rw [hsum]
          simp only [Equiv.apply_symm_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte]
        rw [Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hstep x y]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        simp only [Finset.sum_mul]
      rw [hpair, hΦ.2, Matrix.one_mul, Matrix.trace_transpose] }

theorem choiRep_channelOfChoi {n l : ℕ}
    {Φ : Matrix (Fin (n + l) → Bool) (Fin (n + l) → Bool) ℂ}
    (hΦ : Φ ∈ choiSpace n l) : choiRep (channelOfChoi hΦ) = Φ := by
  have hsum : ∀ (f : (Fin (n + l) → Bool) → ℂ),
      ∑ x, f x = ∑ a, ∑ b, f ((finAddEquiv n l).symm (a, b)) := fun f => by
    rw [← (finAddEquiv n l).symm.sum_comp, Fintype.sum_prod_type]
  ext z w
  simp only [choiRep_apply, channelOfChoi, LinearMap.coe_mk, AddHom.coe_mk,
    partialTraceIn_apply, Matrix.mul_apply, qubitKron_apply, Matrix.transpose_apply,
    Matrix.one_apply, Matrix.single_apply]
  have hinner : ∀ x,
      (∑ k, Φ ((finAddEquiv n l).symm (x, (finAddEquiv n l z).2)) k *
        ((if (finAddEquiv n l z).1 =
            (finAddEquiv n l ((finAddEquiv n l).symm (x, (finAddEquiv n l w).2))).1 ∧
            (finAddEquiv n l w).1 = (finAddEquiv n l k).1 then 1 else 0) *
          if (finAddEquiv n l k).2 =
            (finAddEquiv n l ((finAddEquiv n l).symm (x, (finAddEquiv n l w).2))).2 then
            1 else 0)) =
      ∑ a, ∑ b,
        Φ ((finAddEquiv n l).symm (x, (finAddEquiv n l z).2)) ((finAddEquiv n l).symm (a, b)) *
          ((if (finAddEquiv n l z).1 = x ∧ (finAddEquiv n l w).1 = a then 1 else 0) *
            if b = (finAddEquiv n l w).2 then 1 else 0) := fun x => by
    rw [hsum]
    simp only [Equiv.apply_symm_apply]
  rw [Finset.sum_congr rfl fun x _ => hinner x]
  rw [Finset.sum_eq_single (finAddEquiv n l z).1
    (fun x _ hx => Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
      simp [Ne.symm hx])
    (by simp)]
  rw [Finset.sum_eq_single (finAddEquiv n l w).1
    (fun a _ ha => Finset.sum_eq_zero fun b _ => by simp [Ne.symm ha])
    (by simp)]
  rw [Finset.sum_eq_single (finAddEquiv n l w).2
    (fun b _ hb => by simp [hb])
    (by simp)]
  simp

theorem choiSpace_nonempty (n l : ℕ) : (choiSpace n l).Nonempty := by
  refine ⟨qubitKron (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (dirtyState l), ?_, ?_⟩
  · have hk : qubitKron (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (dirtyState l) =
        ((1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ⊗ₖ dirtyState l).submatrix
          (finAddEquiv n l) (finAddEquiv n l) := by
      ext z w; exact qubitKron_apply _ _ z w
    rw [hk]
    exact ((Matrix.PosSemidef.one :
      (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ).PosSemidef).kronecker
        (isDensityMatrix_dirtyState l).posSemidef).submatrix _
  · rw [partialTraceOut_qubitKron, (isDensityMatrix_dirtyState l).trace_eq_one, one_smul]

theorem choiSpace_convex (n l : ℕ) : Convex ℝ (choiSpace n l) := by
  intro Φ₁ hΦ₁ Φ₂ hΦ₂ a b ha hb hab
  have hca : (0 : ℂ) ≤ (a : ℂ) := by exact_mod_cast ha
  have hcb : (0 : ℂ) ≤ (b : ℂ) := by exact_mod_cast hb
  refine ⟨?_, ?_⟩
  · change ((a : ℂ) • Φ₁ + (b : ℂ) • Φ₂).PosSemidef
    exact (hΦ₁.1.smul hca).add (hΦ₂.1.smul hcb)
  · change partialTraceOut n l ((a : ℂ) • Φ₁ + (b : ℂ) • Φ₂) = 1
    rw [partialTraceOut_add, partialTraceOut_smul, partialTraceOut_smul, hΦ₁.2, hΦ₂.2,
      ← add_smul, show (a : ℂ) + (b : ℂ) = 1 by exact_mod_cast hab, one_smul]

theorem choiSpace_isClosed (n l : ℕ) : IsClosed (choiSpace n l) := by
  have heq : choiSpace n l =
      ((⋂ i : Fin (n + l) → Bool, ⋂ j : Fin (n + l) → Bool,
          {Φ | star (Φ j i) = Φ i j}) ∩
        ⋂ v : (Fin (n + l) → Bool) → ℂ,
          {Φ | 0 ≤ (star v ⬝ᵥ (Φ *ᵥ v)).re}) ∩
        (⋂ x : Fin n → Bool, ⋂ x' : Fin n → Bool,
          {Φ | partialTraceOut n l Φ x x' =
            (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) x x'}) := by
    ext Φ
    simp only [choiSpace, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.IsHermitian]
    constructor
    · rintro ⟨⟨hH, hpos⟩, hpt⟩
      refine ⟨⟨fun i j => congrFun (congrFun hH i) j, fun v => (Complex.le_def.mp (hpos v)).1⟩,
        fun x x' => congrFun (congrFun hpt x) x'⟩
    · rintro ⟨⟨hH, hpos⟩, hpt⟩
      refine ⟨⟨?_, fun v => ?_⟩, ?_⟩
      · ext i j; exact hH i j
      · have hre := hpos v
        have hH' : Φᴴ = Φ := by ext i j; exact hH i j
        have him : (star v ⬝ᵥ (Φ *ᵥ v)).im = 0 := by
          have hself : star (star v ⬝ᵥ (Φ *ᵥ v)) = star v ⬝ᵥ (Φ *ᵥ v) := by
            calc star (star v ⬝ᵥ (Φ *ᵥ v))
                = star (Φ *ᵥ v) ⬝ᵥ v := by rw [star_dotProduct, star_star, dotProduct_comm]
              _ = (star v ᵥ* Φᴴ) ⬝ᵥ v := by rw [Matrix.star_mulVec]
              _ = star v ⬝ᵥ (Φ *ᵥ v) := by rw [hH', Matrix.dotProduct_mulVec]
          exact Complex.conj_eq_iff_im.mp hself
        rw [Complex.le_def]
        exact ⟨hre, him.symm⟩
      · ext x x'; exact hpt x x'
  have hcont_sum : ∀ {α β ι : Type} [TopologicalSpace α] [AddCommMonoid β]
      [TopologicalSpace β] [ContinuousAdd β] [DecidableEq ι] (s : Finset ι) (f : ι → α → β),
      (∀ i ∈ s, Continuous (f i)) → Continuous (fun a => ∑ i ∈ s, f i a) := by
    intro α β ι _ _ _ _ _ s f hf
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))
  rw [heq]
  refine IsClosed.inter (IsClosed.inter
    (isClosed_iInter fun i => isClosed_iInter fun j => ?_)
    (isClosed_iInter fun v => ?_))
    (isClosed_iInter fun x => isClosed_iInter fun x' => ?_)
  · exact isClosed_eq
      (continuous_star.comp ((continuous_apply i).comp (continuous_apply j)))
      ((continuous_apply j).comp (continuous_apply i))
  · have hdot : Continuous (fun Φ : Matrix (Fin (n + l) → Bool) (Fin (n + l) → Bool) ℂ =>
        ∑ i : Fin (n + l) → Bool, star v i * ∑ j : Fin (n + l) → Bool, Φ i j * v j) :=
      hcont_sum _ _ fun i _ => continuous_const.mul (hcont_sum _ _ fun j _ =>
        ((continuous_apply j).comp (continuous_apply i) :
          Continuous fun Φ : Matrix (Fin (n + l) → Bool) (Fin (n + l) → Bool) ℂ => Φ i j).mul
            continuous_const)
    exact isClosed_le continuous_const (Complex.continuous_re.comp hdot)
  · simp_rw [partialTraceOut_apply]
    have hpt : Continuous (fun Φ : Matrix (Fin (n + l) → Bool) (Fin (n + l) → Bool) ℂ =>
        ∑ y : Fin l → Bool, Φ ((finAddEquiv n l).symm (x, y)) ((finAddEquiv n l).symm (x', y))) :=
      hcont_sum _ _ fun y _ =>
        (continuous_apply ((finAddEquiv n l).symm (x', y))).comp
          (continuous_apply ((finAddEquiv n l).symm (x, y)))
    exact isClosed_eq hpt continuous_const

/-- Existence of a Frobenius-norm minimizer on `choiSpace n l` (Section 4.2, `eqn:min_choi`). -/
theorem exists_choiProject (n l : ℕ)
    (Φ' : Matrix (Fin (n + l) → Bool) (Fin (n + l) → Bool) ℂ) :
    ∃ Φstar ∈ choiSpace n l,
      ∀ Φ ∈ choiSpace n l, frobeniusNormSq (Φ' - Φstar) ≤ frobeniusNormSq (Φ' - Φ) := by
  obtain ⟨Φ₀, hΦ₀⟩ := choiSpace_nonempty n l
  let R : ℝ := frobeniusNormSq (Φ' - Φ₀)
  let K : Set (Matrix (Fin (n + l) → Bool) (Fin (n + l) → Bool) ℂ) :=
    choiSpace n l ∩ {Φ | frobeniusNormSq (Φ' - Φ) ≤ R}
  have hK_ne : K.Nonempty := ⟨Φ₀, hΦ₀, show frobeniusNormSq (Φ' - Φ₀) ≤ R from le_rfl⟩
  have hcont_sum : ∀ {α β ι : Type} [TopologicalSpace α] [AddCommMonoid β]
      [TopologicalSpace β] [ContinuousAdd β] [DecidableEq ι] (s : Finset ι) (f : ι → α → β),
      (∀ i ∈ s, Continuous (f i)) → Continuous (fun a => ∑ i ∈ s, f i a) := by
    intro α β ι _ _ _ _ _ s f hf
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))
  have hcont : Continuous (fun Φ : Matrix (Fin (n + l) → Bool) (Fin (n + l) → Bool) ℂ =>
      frobeniusNormSq (Φ' - Φ)) := by
    simp_rw [frobeniusNormSq_eq_sum]
    exact hcont_sum _ _ fun i _ => hcont_sum _ _ fun j _ =>
      (continuous_norm.comp ((continuous_const.sub
        ((continuous_apply j).comp (continuous_apply i))))).pow 2
  have hK_closed : IsClosed K :=
    (choiSpace_isClosed n l).inter (isClosed_le hcont continuous_const)
  let B : Set (Matrix (Fin (n + l) → Bool) (Fin (n + l) → Bool) ℂ) :=
    Set.pi Set.univ fun i => Set.pi Set.univ fun j => Metric.closedBall (Φ' i j) (Real.sqrt R + 1)
  have hB_compact : IsCompact B :=
    isCompact_univ_pi fun i => isCompact_univ_pi fun j =>
      isCompact_closedBall (Φ' i j) (Real.sqrt R + 1)
  have hKB : K ⊆ B := by
    intro Φ hΦ i _ j _
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hij : ‖Φ' i j - Φ i j‖ ^ 2 ≤ R := by
      calc ‖Φ' i j - Φ i j‖ ^ 2
          ≤ ∑ j', ‖Φ' i j' - Φ i j'‖ ^ 2 :=
            Finset.single_le_sum (f := fun j' => ‖Φ' i j' - Φ i j'‖ ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
        _ ≤ ∑ i', ∑ j', ‖Φ' i' j' - Φ i' j'‖ ^ 2 :=
            Finset.single_le_sum (f := fun i' => ∑ j', ‖Φ' i' j' - Φ i' j'‖ ^ 2)
              (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
        _ = frobeniusNormSq (Φ' - Φ) := (frobeniusNormSq_eq_sum (Φ' - Φ)).symm
        _ ≤ R := hΦ.2
    have hnorm : ‖Φ i j - Φ' i j‖ ≤ Real.sqrt R := by
      rw [norm_sub_rev]
      calc ‖Φ' i j - Φ i j‖
          = Real.sqrt (‖Φ' i j - Φ i j‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt R := Real.sqrt_le_sqrt hij
    linarith
  have hK_compact : IsCompact K := hB_compact.of_isClosed_subset hK_closed hKB
  obtain ⟨Φstar, hΦstar_K, hmin⟩ := hK_compact.exists_isMinOn hK_ne hcont.continuousOn
  refine ⟨Φstar, hΦstar_K.1, fun Φ hΦ => ?_⟩
  by_cases hle : frobeniusNormSq (Φ' - Φ) ≤ R
  · exact hmin ⟨hΦ, hle⟩
  · exact hΦstar_K.2.trans (le_of_not_ge hle)

/-- **Exact Frobenius projection** onto `choiSpace n l` (`eqn:min_choi`). -/
noncomputable def choiProject (n l : ℕ)
    (Φ' : Matrix (Fin (n + l) → Bool) (Fin (n + l) → Bool) ℂ) :
    Matrix (Fin (n + l) → Bool) (Fin (n + l) → Bool) ℂ :=
  (exists_choiProject n l Φ').choose

theorem choiProject_mem (n l : ℕ)
    (Φ' : Matrix (Fin (n + l) → Bool) (Fin (n + l) → Bool) ℂ) :
    choiProject n l Φ' ∈ choiSpace n l :=
  (exists_choiProject n l Φ').choose_spec.1

theorem choiProject_isMin (n l : ℕ)
    (Φ' : Matrix (Fin (n + l) → Bool) (Fin (n + l) → Bool) ℂ)
    {Φ : Matrix (Fin (n + l) → Bool) (Fin (n + l) → Bool) ℂ} (hΦ : Φ ∈ choiSpace n l) :
    frobeniusNormSq (Φ' - choiProject n l Φ') ≤ frobeniusNormSq (Φ' - Φ) :=
  (exists_choiProject n l Φ').choose_spec.2 Φ hΦ

/-- **Appendix B (`appendix:convex_proj`)**: projecting `Φ'` onto `choiSpace n l` never increases
Frobenius distance to any valid Choi representation `Φ ∈ choiSpace n l`. -/
theorem choiProject_dist_le {n l : ℕ}
    (Φ' : Matrix (Fin (n + l) → Bool) (Fin (n + l) → Bool) ℂ)
    {Φ : Matrix (Fin (n + l) → Bool) (Fin (n + l) → Bool) ℂ} (hΦ : Φ ∈ choiSpace n l) :
    frobeniusNormSq (choiProject n l Φ' - Φ) ≤ frobeniusNormSq (Φ' - Φ) := by
  set Φstar := choiProject n l Φ'
  have hinner : 0 ≤ (hsInner (Φ' - Φstar) (Φstar - Φ)).re := by
    have hconv : ∀ t : ℝ, 0 < t → t ≤ 1 →
        (1 - t : ℂ) • Φstar + (t : ℂ) • Φ ∈ choiSpace n l := fun t ht0 ht1 => by
      have h := choiSpace_convex n l (choiProject_mem n l Φ') hΦ (sub_nonneg.mpr ht1) ht0.le
        (sub_add_cancel 1 t)
      have heq : (1 - t : ℝ) • Φstar + t • Φ = (1 - t : ℂ) • Φstar + (t : ℂ) • Φ := by
        ext i j; simp [Complex.real_smul]
      exact heq ▸ h
    have hineq : ∀ t : ℝ, 0 < t → t ≤ 1 →
        0 ≤ 2 * (hsInner (Φ' - Φstar) (Φstar - Φ)).re + t * frobeniusNormSq (Φstar - Φ) := by
      intro t ht0 ht1
      have hmin := choiProject_isMin n l Φ' (hconv t ht0 ht1)
      have hdiff : Φ' - ((1 - t : ℂ) • Φstar + (t : ℂ) • Φ) =
          (Φ' - Φstar) + (t : ℂ) • (Φstar - Φ) := by
        ext i j; simp [sub_smul, smul_sub]; ring
      rw [hdiff] at hmin
      have hexp : frobeniusNormSq ((Φ' - Φstar) + (t : ℂ) • (Φstar - Φ)) =
          frobeniusNormSq (Φ' - Φstar) +
            2 * t * (hsInner (Φ' - Φstar) (Φstar - Φ)).re +
            t ^ 2 * frobeniusNormSq (Φstar - Φ) := by
        have hC : (frobeniusNormSq ((Φ' - Φstar) + (t : ℂ) • (Φstar - Φ)) : ℂ) =
            hsInner ((Φ' - Φstar) + (t : ℂ) • (Φstar - Φ))
              ((Φ' - Φstar) + (t : ℂ) • (Φstar - Φ)) :=
          (hsInner_self_eq_frobeniusNormSq _).symm
        have hre := congrArg Complex.re hC
        simp only [Complex.ofReal_re] at hre
        rw [hre]
        simp only [hsInner_eq_trace, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
          Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_add,
          Matrix.trace_smul, smul_eq_mul, Complex.add_re, Complex.mul_re]
        have hstar_t : star (t : ℂ) = (t : ℂ) := by simp
        rw [hstar_t]
        have h1 : (((Φ' - Φstar)ᴴ * (Φ' - Φstar)).trace).re = frobeniusNormSq (Φ' - Φstar) := by
          rw [← hsInner_eq_trace, hsInner_self_eq_frobeniusNormSq]; simp
        have h2 : (((Φstar - Φ)ᴴ * (Φstar - Φ)).trace).re = frobeniusNormSq (Φstar - Φ) := by
          rw [← hsInner_eq_trace, hsInner_self_eq_frobeniusNormSq]; simp
        have hconj : (((Φstar - Φ)ᴴ * (Φ' - Φstar)).trace).re =
            (((Φ' - Φstar)ᴴ * (Φstar - Φ)).trace).re := by
          have := Complex.conj_re (((Φ' - Φstar)ᴴ * (Φstar - Φ)).trace)
          rw [← Complex.star_def, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_conjTranspose] at this
          exact this
        simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, h1, h2, hconj]
        ring
      rw [hexp] at hmin
      have h0 : 0 ≤ t * (2 * (hsInner (Φ' - Φstar) (Φstar - Φ)).re +
          t * frobeniusNormSq (Φstar - Φ)) := by linarith
      exact nonneg_of_mul_nonneg_right h0 ht0
    by_contra hneg
    push Not at hneg
    by_cases hz : frobeniusNormSq (Φstar - Φ) = 0
    · linarith [hineq 1 zero_lt_one le_rfl]
    · have hpos : 0 < frobeniusNormSq (Φstar - Φ) :=
        lt_of_le_of_ne (frobeniusNormSq_nonneg _) (Ne.symm hz)
      set t := min 1 (-(hsInner (Φ' - Φstar) (Φstar - Φ)).re / frobeniusNormSq (Φstar - Φ))
      have ht0 : 0 < t := lt_min zero_lt_one (div_pos (by linarith) hpos)
      have ht1 : t ≤ 1 := min_le_left _ _
      have hbad := hineq t ht0 ht1
      have ht2 : t * frobeniusNormSq (Φstar - Φ) ≤ -(hsInner (Φ' - Φstar) (Φstar - Φ)).re := by
        rw [← le_div_iff₀ hpos]; exact min_le_right _ _
      linarith
  have hdecomp : frobeniusNormSq (Φ' - Φ) =
      frobeniusNormSq (Φ' - Φstar) + 2 * (hsInner (Φ' - Φstar) (Φstar - Φ)).re +
        frobeniusNormSq (Φstar - Φ) := by
    have hsplit : Φ' - Φ = (Φ' - Φstar) + (Φstar - Φ) := by abel
    rw [hsplit]
    have hC : (frobeniusNormSq ((Φ' - Φstar) + (Φstar - Φ)) : ℂ) =
        hsInner ((Φ' - Φstar) + (Φstar - Φ)) ((Φ' - Φstar) + (Φstar - Φ)) :=
      (hsInner_self_eq_frobeniusNormSq _).symm
    have hre := congrArg Complex.re hC
    simp only [Complex.ofReal_re] at hre
    rw [hre]
    simp only [hsInner_eq_trace, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add,
      Matrix.trace_add, Complex.add_re]
    have h1 : (((Φ' - Φstar)ᴴ * (Φ' - Φstar)).trace).re = frobeniusNormSq (Φ' - Φstar) := by
      rw [← hsInner_eq_trace, hsInner_self_eq_frobeniusNormSq]; simp
    have h2 : (((Φstar - Φ)ᴴ * (Φstar - Φ)).trace).re = frobeniusNormSq (Φstar - Φ) := by
      rw [← hsInner_eq_trace, hsInner_self_eq_frobeniusNormSq]; simp
    have hconj : (((Φstar - Φ)ᴴ * (Φ' - Φstar)).trace).re =
        (((Φ' - Φstar)ᴴ * (Φstar - Φ)).trace).re := by
      have := Complex.conj_re (((Φ' - Φstar)ᴴ * (Φstar - Φ)).trace)
      rw [← Complex.star_def, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose] at this
      exact this
    rw [h1, h2, hconj]; ring
  linarith [frobeniusNormSq_nonneg (Φ' - Φstar)]

/-- **Equation `eqn:min_e`**: equivalent constrained-error formulation of CPTP projection.
`E* = Φ' - choiProject n l Φ'` minimizes `‖E‖_F²` subject to `Tr_out(E) = Tr_out(Φ') - I_n`
and `Φ' - E ⪰ 0`. -/
theorem choiProject_error_formulation {n l : ℕ}
    (Φ' : Matrix (Fin (n + l) → Bool) (Fin (n + l) → Bool) ℂ) :
    let E_star := Φ' - choiProject n l Φ'
    (partialTraceOut n l E_star = partialTraceOut n l Φ' - 1 ∧ (Φ' - E_star).PosSemidef) ∧
      ∀ E, partialTraceOut n l E = partialTraceOut n l Φ' - 1 → (Φ' - E).PosSemidef →
        frobeniusNormSq E_star ≤ frobeniusNormSq E := by
  intro E_star
  refine ⟨⟨?_, ?_⟩, fun E hE1 hE2 => ?_⟩
  · have h1 : E_star = Φ' + (-1 : ℂ) • choiProject n l Φ' := by simp [E_star, sub_eq_add_neg]
    rw [h1, partialTraceOut_add, partialTraceOut_smul, (choiProject_mem n l Φ').2]
    simp [sub_eq_add_neg]
  · simpa [E_star, sub_sub_cancel] using (choiProject_mem n l Φ').1
  · have hmem : Φ' - E ∈ choiSpace n l := by
      refine ⟨hE2, ?_⟩
      have h1 : Φ' - E = Φ' + (-1 : ℂ) • E := by simp [sub_eq_add_neg]
      rw [h1, partialTraceOut_add, partialTraceOut_smul, hE1]
      simp [sub_eq_add_neg]
    simpa [E_star, sub_sub_cancel] using choiProject_isMin n l Φ' hmem

/-! ### Classical Shadow Tomography (Theorem 28, `thm:CST`) -/

/-- The three single-qubit Pauli measurement bases `X, Y, Z`. -/
inductive PauliBasis : Type
  | X
  | Y
  | Z
  deriving DecidableEq, Repr

instance : Fintype PauliBasis where
  elems := {.X, .Y, .Z}
  complete b := by cases b <;> simp

@[simp] theorem card_pauliBasis : Fintype.card PauliBasis = 3 := rfl

/-- Embedding of `PauliBasis` into `SinglePauli`. -/
def PauliBasis.toSinglePauli : PauliBasis → SinglePauli
  | .X => .X
  | .Y => .Y
  | .Z => .Z

theorem PauliBasis.toSinglePauli_injective : Function.Injective PauliBasis.toSinglePauli := by
  intro a b h; cases a <;> cases b <;> simp [toSinglePauli] at h ⊢

/-- Single-qubit eigenprojector `Π_{b, y} = ½ (I + (-1)^y σ_b)` for measuring in Pauli basis `b`. -/
noncomputable def pauliEigenProj (b : PauliBasis) (y : Bool) : Matrix Bool Bool ℂ :=
  (2 : ℂ)⁻¹ • (1 + (Cslib.BitString.signVal y : ℂ) • b.toSinglePauli.toMatrix)

theorem pauliEigenProj_posSemidef (b : PauliBasis) (y : Bool) :
    (pauliEigenProj b y).PosSemidef := by
  have hmul : pauliEigenProj b y * pauliEigenProj b y = pauliEigenProj b y := by
    simp only [pauliEigenProj, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, b.toSinglePauli.toMatrix_mul_self, smul_add, smul_smul]
    cases y <;>
      simp only [Cslib.BitString.signVal_false, Cslib.BitString.signVal_true,
        Complex.ofReal_one, Complex.ofReal_neg] <;>
      ext u v <;>
      simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul] <;>
      ring
  have hH : (pauliEigenProj b y).IsHermitian := by
    rw [Matrix.IsHermitian, pauliEigenProj, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_one, Matrix.conjTranspose_smul, b.toSinglePauli.toMatrix_isHermitian.eq]
    simp [Complex.conj_ofReal]
  have hself : (pauliEigenProj b y)ᴴ * pauliEigenProj b y = pauliEigenProj b y := by
    rw [hH.eq, hmul]
  rw [← hself]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem pauliEigenProj_sum_eq_one (b : PauliBasis) :
    ∑ y : Bool, pauliEigenProj b y = 1 := by
  simp only [Fintype.sum_bool, pauliEigenProj, Cslib.BitString.signVal_false,
    Cslib.BitString.signVal_true, Complex.ofReal_one, Complex.ofReal_neg, one_smul, neg_one_smul]
  ext u v; simp; ring

theorem pauliEigenProj_sum_signVal (b : PauliBasis) :
    ∑ y : Bool, (Cslib.BitString.signVal y : ℂ) • pauliEigenProj b y =
      b.toSinglePauli.toMatrix := by
  simp only [Fintype.sum_bool, pauliEigenProj, Cslib.BitString.signVal_false,
    Cslib.BitString.signVal_true, Complex.ofReal_one, Complex.ofReal_neg, one_smul, neg_one_smul]
  ext u v; simp; ring

/-- `m`-qubit tensor product of single-qubit Pauli eigenprojectors `⊗_{i=1}^m Π_{b_i, y_i}`. -/
noncomputable def pauliBasisProj {m : ℕ} (b : Fin m → PauliBasis) (y : Fin m → Bool) :
    Matrix (Fin m → Bool) (Fin m → Bool) ℂ :=
  fun u v => ∏ i : Fin m, pauliEigenProj (b i) (y i) (u i) (v i)

theorem pauliBasisProj_posSemidef {m : ℕ} (b : Fin m → PauliBasis) (y : Fin m → Bool) :
    (pauliBasisProj b y).PosSemidef := by
  induction m with
  | zero =>
    have h1 : pauliBasisProj b y = 1 := by
      ext u v
      have hu : u = v := funext fun i => i.elim0
      subst hu; simp [pauliBasisProj]
    rw [h1]; exact Matrix.PosSemidef.one
  | succ m ih =>
    let e : (Fin (m + 1) → Bool) ≃ Bool × (Fin m → Bool) :=
      (Fin.consEquiv (fun _ => Bool)).symm
    have hkron : pauliBasisProj b y =
        (pauliEigenProj (b 0) (y 0) ⊗ₖ
          pauliBasisProj (fun i => b i.succ) (fun i => y i.succ)).submatrix e e := by
      ext u v
      simp [pauliBasisProj, Fin.prod_univ_succ, Matrix.submatrix_apply,
        Matrix.kroneckerMap_apply, Fin.tail_def, e]
    rw [hkron]
    exact ((pauliEigenProj_posSemidef (b 0) (y 0)).kronecker (ih _ _)).submatrix e

theorem pauliBasisProj_sum_chi {m : ℕ} (b : Fin m → PauliBasis) (S : Finset (Fin m)) :
    ∑ y : Fin m → Bool, (Cslib.BitString.chi ℝ S y : ℂ) • pauliBasisProj b y =
      PauliString.toMatrix (fun i : Fin m => if i ∈ S then (b i).toSinglePauli else .I) := by
  ext u v
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, pauliBasisProj,
    PauliString.toMatrix_apply, Cslib.BitString.chi_eq_prod_univ, Complex.ofReal_prod]
  have hprod : ∀ y : Fin m → Bool,
      (∏ i : Fin m, ((if i ∈ S then (-1 : ℝ) ^ (y i).toNat else 1 : ℝ) : ℂ)) *
        (∏ i : Fin m, pauliEigenProj (b i) (y i) (u i) (v i)) =
      ∏ i : Fin m,
        ((if i ∈ S then (Cslib.BitString.signVal (y i) : ℂ) else 1) *
          pauliEigenProj (b i) (y i) (u i) (v i)) := by
    intro y
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    congr 1
    split_ifs
    · rw [Cslib.BitString.signVal_eq_neg_one_pow]
    · simp
  simp_rw [hprod]
  exact (Fintype.prod_sum fun i b_i =>
    (if i ∈ S then (Cslib.BitString.signVal b_i : ℂ) else 1) *
      pauliEigenProj (b i) b_i (u i) (v i)).symm.trans
    (Finset.prod_congr rfl fun i _ => by
      split_ifs with hi
      · simpa [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using
          congrFun (congrFun (pauliEigenProj_sum_signVal (b i)) (u i)) (v i)
      · simpa [Matrix.sum_apply] using
          congrFun (congrFun (pauliEigenProj_sum_eq_one (b i)) (u i)) (v i))

/-- The random Pauli measurement distribution `p(b, y) = 3⁻ᵐ Tr(Π_{b, y} ρ)` on an `m`-qubit
density matrix `ρ`. -/
noncomputable def shadowPMF {m : ℕ} (ρ : Matrix (Fin m → Bool) (Fin m → Bool) ℂ)
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    PMF ((Fin m → PauliBasis) × (Fin m → Bool)) :=
  PMF.ofFintype
    (fun s => ENNReal.ofReal (((3 : ℝ) ^ m)⁻¹ * (pauliBasisProj s.1 s.2 * ρ).trace.re))
    (by
      have hnn : ∀ s : (Fin m → PauliBasis) × (Fin m → Bool),
          0 ≤ ((3 : ℝ) ^ m)⁻¹ * (pauliBasisProj s.1 s.2 * ρ).trace.re := by
        intro s
        refine mul_nonneg (by positivity) ?_
        exact (Complex.le_def.mp
          (trace_mul_nonneg_of_posSemidef (pauliBasisProj_posSemidef s.1 s.2) hρ.posSemidef)).1
      rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ => hnn s), ENNReal.ofReal_eq_one]
      rw [Fintype.sum_prod_type]
      have hinner (b : Fin m → PauliBasis) :
          ∑ y : Fin m → Bool, ((3 : ℝ) ^ m)⁻¹ * (pauliBasisProj b y * ρ).trace.re =
            ((3 : ℝ) ^ m)⁻¹ := by
        rw [← Finset.mul_sum, ← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul]
        have h1 : ∑ y : Fin m → Bool, pauliBasisProj b y = 1 := by
          have := pauliBasisProj_sum_chi b ∅
          simpa [PauliString.toMatrix_one_eq] using this
        rw [h1, Matrix.one_mul, hρ.trace_eq_one, Complex.one_re, mul_one]
      simp_rw [hinner]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, card_pauliBasis,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_inv_cancel₀ (by positivity)])

/-- The single-sample Classical Shadow estimator for a Pauli observable `P ∈ P_m`. -/
noncomputable def shadowEstimator {m : ℕ} (P : PauliString m)
    (s : (Fin m → PauliBasis) × (Fin m → Bool)) : ℝ :=
  if ∀ i ∈ P.supp, (s.1 i).toSinglePauli = P i then
    (3 : ℝ) ^ P.degree * Cslib.BitString.chi ℝ P.supp s.2
  else 0

theorem shadowEstimator_expect {m : ℕ} (ρ : Matrix (Fin m → Bool) (Fin m → Bool) ℂ)
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) (P : PauliString m) :
    ∑ s, (shadowPMF ρ hρ s).toReal * shadowEstimator P s = (P.toMatrix * ρ).trace.re := by
  have hnn : ∀ s : (Fin m → PauliBasis) × (Fin m → Bool),
      0 ≤ ((3 : ℝ) ^ m)⁻¹ * (pauliBasisProj s.1 s.2 * ρ).trace.re := fun s =>
    mul_nonneg (by positivity)
      (Complex.le_def.mp
        (trace_mul_nonneg_of_posSemidef (pauliBasisProj_posSemidef s.1 s.2) hρ.posSemidef)).1
  simp only [shadowPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hnn _),
    Fintype.sum_prod_type, shadowEstimator]
  have hinner (b : Fin m → PauliBasis) :
      ∑ y : Fin m → Bool,
        (((3 : ℝ) ^ m)⁻¹ * (pauliBasisProj b y * ρ).trace.re) *
          (if ∀ i ∈ P.supp, (b i).toSinglePauli = P i then
            (3 : ℝ) ^ P.degree * Cslib.BitString.chi ℝ P.supp y
          else 0) =
      if ∀ i ∈ P.supp, (b i).toSinglePauli = P i then
        ((3 : ℝ) ^ m)⁻¹ * (3 : ℝ) ^ P.degree * (P.toMatrix * ρ).trace.re
      else 0 := by
    split_ifs with hb
    · have hsum : ∑ y : Fin m → Bool,
          (pauliBasisProj b y * ρ).trace.re * Cslib.BitString.chi ℝ P.supp y =
          (P.toMatrix * ρ).trace.re := by
        have hchi : ∑ y : Fin m → Bool,
            (Cslib.BitString.chi ℝ P.supp y : ℂ) • pauliBasisProj b y = P.toMatrix := by
          rw [pauliBasisProj_sum_chi]
          congr 1; funext i
          by_cases hi : i ∈ P.supp
          · rw [ite_eq_left hi, hb i hi]
          · rw [ite_eq_right hi]
            rw [PauliString.mem_supp_iff, not_not] at hi
            exact hi.symm
        rw [← hchi, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, mul_comm]
      calc ∑ y, (((3 : ℝ) ^ m)⁻¹ * (pauliBasisProj b y * ρ).trace.re) *
              ((3 : ℝ) ^ P.degree * Cslib.BitString.chi ℝ P.supp y)
          = ((3 : ℝ) ^ m)⁻¹ * (3 : ℝ) ^ P.degree *
              ∑ y, (pauliBasisProj b y * ρ).trace.re * Cslib.BitString.chi ℝ P.supp y := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
        _ = _ := by rw [hsum]
    · simp
  simp_rw [hinner]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hcard : #{b : Fin m → PauliBasis | ∀ i ∈ P.supp, (b i).toSinglePauli = P i} =
      3 ^ (m - P.degree) := by
    have hpick : ∀ i ∈ P.supp, ∃ c : PauliBasis, c.toSinglePauli = P i := by
      intro i hi
      have hne : P i ≠ .I := (PauliString.mem_supp_iff P i).mp hi
      cases h : P i with
      | I => exact absurd h hne
      | X => exact ⟨.X, rfl⟩
      | Y => exact ⟨.Y, rfl⟩
      | Z => exact ⟨.Z, rfl⟩
    choose c hc using hpick
    let e := Equiv.piEquivPiSubtypeProd (fun i : Fin m => i ∈ P.supp) (fun _ => PauliBasis)
    have hbij : #{b : Fin m → PauliBasis | ∀ i ∈ P.supp, (b i).toSinglePauli = P i} =
        Fintype.card ({i : Fin m // i ∉ P.supp} → PauliBasis) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun b _ => (e b).2) (fun _ _ => Finset.mem_univ _)
        (fun b₁ hb₁ b₂ hb₂ heq => ?_) (fun r _ => ?_)
      · apply e.injective
        refine Prod.ext ?_ heq
        ext ⟨i, hi⟩
        have h1 := (Finset.mem_filter.mp hb₁).2 i hi
        have h2 := (Finset.mem_filter.mp hb₂).2 i hi
        exact PauliBasis.toSinglePauli_injective (h1.trans h2.symm)
      · refine ⟨e.symm (fun i => c i.1 i.2, r), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro i hi
          have h1 : (e.symm (fun i => c i.1 i.2, r)) i = c i hi := by
            simp [e, hi]
          exact (congrArg PauliBasis.toSinglePauli h1).trans (hc i hi)
        · exact congrArg Prod.snd (e.apply_symm_apply (fun i => c i.1 i.2, r))
    rw [hbij, Fintype.card_fun, card_pauliBasis, Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_coe, PauliString.degree_eq_card_supp]
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat]
  have hdeg : P.degree ≤ m := by
    rw [PauliString.degree_eq_card_supp]
    have := P.supp.card_le_univ; simpa using this
  have hpow : (3 : ℝ) ^ (m - P.degree) * (((3 : ℝ) ^ m)⁻¹ * (3 : ℝ) ^ P.degree) = 1 := by
    have h3 : (3 : ℝ) ^ m ≠ 0 := by positivity
    calc (3 : ℝ) ^ (m - P.degree) * (((3 : ℝ) ^ m)⁻¹ * (3 : ℝ) ^ P.degree)
        = ((3 : ℝ) ^ m)⁻¹ * ((3 : ℝ) ^ (m - P.degree) * (3 : ℝ) ^ P.degree) := by ring
      _ = ((3 : ℝ) ^ m)⁻¹ * (3 : ℝ) ^ m := by rw [← pow_add, Nat.sub_add_cancel hdeg]
      _ = 1 := inv_mul_cancel₀ h3
  rw [← mul_assoc, hpow, one_mul]

theorem shadowEstimator_sq_expect {m : ℕ} (ρ : Matrix (Fin m → Bool) (Fin m → Bool) ℂ)
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) (P : PauliString m) :
    ∑ s, (shadowPMF ρ hρ s).toReal * shadowEstimator P s ^ 2 = (3 : ℝ) ^ P.degree := by
  have hnn : ∀ s : (Fin m → PauliBasis) × (Fin m → Bool),
      0 ≤ ((3 : ℝ) ^ m)⁻¹ * (pauliBasisProj s.1 s.2 * ρ).trace.re := fun s =>
    mul_nonneg (by positivity)
      (Complex.le_def.mp
        (trace_mul_nonneg_of_posSemidef (pauliBasisProj_posSemidef s.1 s.2) hρ.posSemidef)).1
  simp only [shadowPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hnn _),
    Fintype.sum_prod_type, shadowEstimator]
  have hinner (b : Fin m → PauliBasis) :
      ∑ y : Fin m → Bool,
        (((3 : ℝ) ^ m)⁻¹ * (pauliBasisProj b y * ρ).trace.re) *
          (if ∀ i ∈ P.supp, (b i).toSinglePauli = P i then
            (3 : ℝ) ^ P.degree * Cslib.BitString.chi ℝ P.supp y
          else 0) ^ 2 =
      if ∀ i ∈ P.supp, (b i).toSinglePauli = P i then
        ((3 : ℝ) ^ m)⁻¹ * ((3 : ℝ) ^ P.degree) ^ 2
      else 0 := by
    split_ifs with hb
    · have hchi_sq (y : Fin m → Bool) : Cslib.BitString.chi ℝ P.supp y ^ 2 = 1 := by
        rw [sq, Cslib.BitString.chi_mul_self]
      simp_rw [mul_pow, hchi_sq, mul_one]
      rw [← Finset.sum_mul, ← Finset.mul_sum, ← Complex.re_sum, ← Matrix.trace_sum,
        ← Finset.sum_mul]
      have h1 : ∑ y : Fin m → Bool, pauliBasisProj b y = 1 := by
        have := pauliBasisProj_sum_chi b ∅; simpa [PauliString.toMatrix_one_eq] using this
      rw [h1, Matrix.one_mul, hρ.trace_eq_one, Complex.one_re, mul_one]
    · simp
  simp_rw [hinner]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hcard : #{b : Fin m → PauliBasis | ∀ i ∈ P.supp, (b i).toSinglePauli = P i} =
      3 ^ (m - P.degree) := by
    have hpick : ∀ i ∈ P.supp, ∃ c : PauliBasis, c.toSinglePauli = P i := by
      intro i hi
      have hne : P i ≠ .I := (PauliString.mem_supp_iff P i).mp hi
      cases h : P i with
      | I => exact absurd h hne
      | X => exact ⟨.X, rfl⟩
      | Y => exact ⟨.Y, rfl⟩
      | Z => exact ⟨.Z, rfl⟩
    choose c hc using hpick
    let e := Equiv.piEquivPiSubtypeProd (fun i : Fin m => i ∈ P.supp) (fun _ => PauliBasis)
    have hbij : #{b : Fin m → PauliBasis | ∀ i ∈ P.supp, (b i).toSinglePauli = P i} =
        Fintype.card ({i : Fin m // i ∉ P.supp} → PauliBasis) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun b _ => (e b).2) (fun _ _ => Finset.mem_univ _)
        (fun b₁ hb₁ b₂ hb₂ heq => ?_) (fun r _ => ?_)
      · apply e.injective
        refine Prod.ext ?_ heq
        ext ⟨i, hi⟩
        have h1 := (Finset.mem_filter.mp hb₁).2 i hi
        have h2 := (Finset.mem_filter.mp hb₂).2 i hi
        exact PauliBasis.toSinglePauli_injective (h1.trans h2.symm)
      · refine ⟨e.symm (fun i => c i.1 i.2, r), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro i hi
          have h1 : (e.symm (fun i => c i.1 i.2, r)) i = c i hi := by
            simp [e, hi]
          exact (congrArg PauliBasis.toSinglePauli h1).trans (hc i hi)
        · exact congrArg Prod.snd (e.apply_symm_apply (fun i => c i.1 i.2, r))
    rw [hbij, Fintype.card_fun, card_pauliBasis, Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_coe, PauliString.degree_eq_card_supp]
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat]
  have hdeg : P.degree ≤ m := by
    rw [PauliString.degree_eq_card_supp]
    have := P.supp.card_le_univ; simpa using this
  have h3 : (3 : ℝ) ^ m ≠ 0 := by positivity
  calc (3 : ℝ) ^ (m - P.degree) * (((3 : ℝ) ^ m)⁻¹ * ((3 : ℝ) ^ P.degree) ^ 2)
      = ((3 : ℝ) ^ (m - P.degree) * (3 : ℝ) ^ P.degree) * ((3 : ℝ) ^ m)⁻¹ *
          (3 : ℝ) ^ P.degree := by ring
    _ = (3 : ℝ) ^ m * ((3 : ℝ) ^ m)⁻¹ * (3 : ℝ) ^ P.degree := by
        rw [← pow_add, Nat.sub_add_cancel hdeg]
    _ = (3 : ℝ) ^ P.degree := by rw [mul_inv_cancel₀ h3, one_mul]

/-- The set `F_k` of all `m`-qubit Pauli strings of degree at most `k`. -/
def lowDegreePaulis (m k : ℕ) : Finset (PauliString m) :=
  Finset.univ.filter fun P => P.degree ≤ k

theorem mem_lowDegreePaulis_iff {m k : ℕ} {P : PauliString m} :
    P ∈ lowDegreePaulis m k ↔ P.degree ≤ k := by
  simp [lowDegreePaulis]

/-- Exact cardinality formula: `|F_k| = ∑_{j=0}^k C(m, j) 3^j`. -/
theorem card_lowDegreePaulis_eq (m k : ℕ) :
    (lowDegreePaulis m k).card = ∑ j ∈ Finset.range (k + 1), m.choose j * 3 ^ j := by
  rw [lowDegreePaulis, Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
    (g := PauliString.degree) (t := Finset.range (k + 1))
    (fun P hP => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hP).2))]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.filter_filter]
  have hfilt : (Finset.univ.filter fun P : PauliString m => P.degree ≤ k ∧ P.degree = j) =
      Finset.univ.filter fun P : PauliString m => P.degree = j := by
    ext P; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hj' : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hj', h⟩⟩
  rw [hfilt, ← Finset.card_eq_sum_ones]
  have hbij : (Finset.univ.filter fun P : PauliString m => P.degree = j).card =
      ((Finset.univ : Finset (Fin m)).powersetCard j).card * 3 ^ j := by
    simp_rw [PauliString.degree_eq_card_supp]
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := PauliString.supp)
      (t := (Finset.univ : Finset (Fin m)).powersetCard j)
      (fun P hP => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hP).2⟩)]
    have hterm (S : Finset (Fin m)) (hS : S ∈ (Finset.univ : Finset (Fin m)).powersetCard j) :
        (Finset.univ.filter fun P : PauliString m => P.supp.card = j ∧ P.supp = S).card =
          3 ^ j := by
      have hScard : S.card = j := (Finset.mem_powersetCard.mp hS).2
      have h3S : 3 ^ j = Fintype.card ({i : Fin m // i ∈ S} → PauliBasis) := by
        rw [Fintype.card_fun, card_pauliBasis, Fintype.card_coe, hScard]
      rw [h3S, ← Finset.card_univ]
      refine Finset.card_bij
        (fun P _ i => match P i.1 with
          | .I => .X
          | .X => .X
          | .Y => .Y
          | .Z => .Z)
        (fun _ _ => Finset.mem_univ _)
        (fun P₁ hP₁ P₂ hP₂ heq => ?_)
        (fun f _ => ?_)
      · have hS1 := (Finset.mem_filter.mp hP₁).2.2
        have hS2 := (Finset.mem_filter.mp hP₂).2.2
        ext i
        by_cases hi : i ∈ S
        · have h1 : P₁ i ≠ .I := (PauliString.mem_supp_iff P₁ i).mp (hS1.symm ▸ hi)
          have h2 : P₂ i ≠ .I := (PauliString.mem_supp_iff P₂ i).mp (hS2.symm ▸ hi)
          have hf := congrFun heq ⟨i, hi⟩
          cases hP1 : P₁ i <;> cases hP2 : P₂ i <;> simp_all
        · have h1 : P₁ i = .I := by
            by_contra hn; exact hi (hS1 ▸ (PauliString.mem_supp_iff P₁ i).mpr hn)
          have h2 : P₂ i = .I := by
            by_contra hn; exact hi (hS2 ▸ (PauliString.mem_supp_iff P₂ i).mpr hn)
          exact h1.trans h2.symm
      · refine ⟨fun i => if hi : i ∈ S then (f ⟨i, hi⟩).toSinglePauli else .I, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hsupp :
              PauliString.supp (fun i => if hi : i ∈ S then (f ⟨i, hi⟩).toSinglePauli else .I) =
                S := by
            ext i; rw [PauliString.mem_supp_iff]
            by_cases hi : i ∈ S
            · simp only [hi, ↓reduceDIte]
              cases f ⟨i, hi⟩ <;> simp [PauliBasis.toSinglePauli]
            · simp [hi]
          exact ⟨by rw [hsupp, hScard], hsupp⟩
        · ext ⟨i, hi⟩
          simp only [hi, ↓reduceDIte]
          cases f ⟨i, hi⟩ <;> rfl
    simp_rw [← Finset.card_eq_sum_ones, Finset.filter_filter]
    rw [Finset.sum_congr rfl fun S hS => hterm S hS, Finset.sum_const, smul_eq_mul]
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Universal combinatorial bound: `3^k |F_k| ≤ 21 (3 m)^k` for `1 ≤ m, 1 ≤ k`. -/
theorem three_pow_mul_card_lowDegreePaulis_le {m k : ℕ} (hm : 1 ≤ m) (_hk : 1 ≤ k) :
    (3 : ℝ) ^ k * ((lowDegreePaulis m k).card : ℝ) ≤ 21 * (3 * (m : ℝ)) ^ k := by
  rw [card_lowDegreePaulis_eq, Nat.cast_sum, Finset.mul_sum]
  have hterm (j : ℕ) (hj : j ∈ Finset.range (k + 1)) :
      (3 : ℝ) ^ k * ((m.choose j * 3 ^ j : ℕ) : ℝ) ≤
        (3 * (m : ℝ)) ^ k * ((3 : ℝ) ^ j / (j.factorial : ℝ)) := by
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hch : (m.choose j : ℝ) ≤ (m : ℝ) ^ j / (j.factorial : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      have hnat : m.choose j * j.factorial ≤ m ^ j := by
        calc m.choose j * j.factorial
            = m.descFactorial j := by rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
          _ ≤ m ^ j := Nat.descFactorial_le_pow m j
      exact_mod_cast hnat
    have hmj : (m : ℝ) ^ j ≤ (m : ℝ) ^ k :=
      pow_le_pow_right₀ (by exact_mod_cast hm) hjk
    push_cast
    calc (3 : ℝ) ^ k * ((m.choose j : ℝ) * (3 : ℝ) ^ j)
        ≤ (3 : ℝ) ^ k * (((m : ℝ) ^ j / (j.factorial : ℝ)) * (3 : ℝ) ^ j) := by gcongr
      _ ≤ (3 : ℝ) ^ k * (((m : ℝ) ^ k / (j.factorial : ℝ)) * (3 : ℝ) ^ j) := by gcongr
      _ = (3 * (m : ℝ)) ^ k * ((3 : ℝ) ^ j / (j.factorial : ℝ)) := by rw [mul_pow]; ring
  calc ∑ j ∈ Finset.range (k + 1), (3 : ℝ) ^ k * ((m.choose j * 3 ^ j : ℕ) : ℝ)
      ≤ ∑ j ∈ Finset.range (k + 1), (3 * (m : ℝ)) ^ k * ((3 : ℝ) ^ j / (j.factorial : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = (3 * (m : ℝ)) ^ k * ∑ j ∈ Finset.range (k + 1), (3 : ℝ) ^ j / (j.factorial : ℝ) := by
        rw [← Finset.mul_sum]
    _ ≤ (3 * (m : ℝ)) ^ k * Real.exp 3 := by
        gcongr
        exact Real.sum_le_exp_of_nonneg (by norm_num) (k + 1)
    _ ≤ 21 * (3 * (m : ℝ)) ^ k := by
        have hexp : Real.exp 3 ≤ 21 := by
          have h1 : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
          have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
          rw [h3]
          nlinarith [Real.exp_pos 1, sq_nonneg (Real.exp 1)]
        nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 3 * (m : ℝ)) k]

/-! ### General PMF Median-of-Means and Classical Shadow Tomography (`thm:CST`) -/

/-- Variance of an average of `K ≥ 1` i.i.d. samples from a finite `PMF` is `Var / K`. -/
theorem pmf_pi_mean_var_le {Ω : Type*} [Fintype Ω] (p : PMF Ω) (g : Ω → ℝ)
    {μ V : ℝ} (hμ : ∑ x, (p x).toReal * g x = μ)
    (hV : ∑ x, (p x).toReal * (g x - μ) ^ 2 ≤ V) {K : ℕ} (hK : 1 ≤ K) :
    ∑ ω : Fin K → Ω, (Cslib.Probability.PMF.pi (fun _ : Fin K => p) ω).toReal *
        ((K : ℝ)⁻¹ * (∑ l : Fin K, g (ω l)) - μ) ^ 2 ≤ V / K := by
  set q := Cslib.Probability.PMF.pi (fun _ : Fin K => p)
  have hsum_p : ∑ x : Ω, (p x).toReal = 1 := Cslib.Probability.PMF.sum_toReal p
  have hq_apply (ω : Fin K → Ω) : (q ω).toReal = ∏ l : Fin K, (p (ω l)).toReal := by
    rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
  have hdiff (ω : Fin K → Ω) :
      ((K : ℝ)⁻¹ * (∑ l : Fin K, g (ω l)) - μ) = (K : ℝ)⁻¹ * ∑ l : Fin K, (g (ω l) - μ) := by
    have hK0 : (K : ℝ) ≠ 0 := by positivity
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub]
    field_simp [hK0]
  have hpull :
      ∑ ω : Fin K → Ω, (q ω).toReal * (((K : ℝ)⁻¹ * (∑ l : Fin K, g (ω l)) - μ) ^ 2) =
      ((K : ℝ)⁻¹) ^ 2 * ∑ ω : Fin K → Ω, (q ω).toReal * (∑ l : Fin K, (g (ω l) - μ)) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [hdiff ω, mul_pow]; ring
  rw [hpull]
  have hexp : ∑ ω : Fin K → Ω, (q ω).toReal * (∑ l : Fin K, (g (ω l) - μ)) ^ 2 =
      ∑ l₁ : Fin K, ∑ l₂ : Fin K,
        ∑ ω : Fin K → Ω, (q ω).toReal * ((g (ω l₁) - μ) * (g (ω l₂) - μ)) := by
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l₁ _ => ?_
    rw [Finset.sum_comm]
  rw [hexp]
  have hcross (l₁ l₂ : Fin K) :
      ∑ ω : Fin K → Ω, (q ω).toReal * ((g (ω l₁) - μ) * (g (ω l₂) - μ)) =
        if l₁ = l₂ then ∑ x : Ω, (p x).toReal * (g x - μ) ^ 2 else 0 := by
    simp_rw [hq_apply]
    by_cases h : l₁ = l₂
    · subst h
      rw [ite_eq_left rfl]
      have hterm (ω : Fin K → Ω) :
          (∏ l : Fin K, (p (ω l)).toReal) * ((g (ω l₁) - μ) * (g (ω l₁) - μ)) =
          ∏ l : Fin K, if l = l₁ then (p (ω l)).toReal * (g (ω l) - μ) ^ 2
            else (p (ω l)).toReal := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l₁),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l₁), ite_eq_left rfl]
        have hrest : ∏ l ∈ Finset.univ.erase l₁,
            (if l = l₁ then (p (ω l)).toReal * (g (ω l) - μ) ^ 2 else (p (ω l)).toReal) =
            ∏ l ∈ Finset.univ.erase l₁, (p (ω l)).toReal :=
          Finset.prod_congr rfl fun l hl => ite_eq_right (Finset.mem_erase.mp hl).1
        rw [hrest]; ring
      rw [Finset.sum_congr rfl fun ω _ => hterm ω,
        ← Fintype.prod_sum (fun l x =>
          if l = l₁ then (p x).toReal * (g x - μ) ^ 2 else (p x).toReal),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l₁)]
      simp only [↓reduceIte]
      have hrest : ∏ l ∈ Finset.univ.erase l₁,
          (∑ x : Ω, if l = l₁ then (p x).toReal * (g x - μ) ^ 2 else (p x).toReal) = 1 :=
        Finset.prod_eq_one fun l hl => by
          simp only [ite_eq_right (Finset.mem_erase.mp hl).1, hsum_p]
      rw [hrest, mul_one]
    · rw [ite_eq_right h]
      have hterm (ω : Fin K → Ω) :
          (∏ l : Fin K, (p (ω l)).toReal) * ((g (ω l₁) - μ) * (g (ω l₂) - μ)) =
          ∏ l : Fin K, if l = l₁ then (p (ω l)).toReal * (g (ω l) - μ)
            else if l = l₂ then (p (ω l)).toReal * (g (ω l) - μ)
            else (p (ω l)).toReal := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l₁),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l₁), ite_eq_left rfl]
        have hl2 : l₂ ∈ Finset.univ.erase l₁ :=
          Finset.mem_erase.mpr ⟨Ne.symm h, Finset.mem_univ _⟩
        rw [← Finset.mul_prod_erase (Finset.univ.erase l₁) _ hl2,
          ← Finset.mul_prod_erase (Finset.univ.erase l₁) _ hl2,
          ite_eq_right (Ne.symm h), ite_eq_left rfl]
        have hrest : ∏ l ∈ (Finset.univ.erase l₁).erase l₂,
            (if l = l₁ then (p (ω l)).toReal * (g (ω l) - μ)
              else if l = l₂ then (p (ω l)).toReal * (g (ω l) - μ)
              else (p (ω l)).toReal) =
            ∏ l ∈ (Finset.univ.erase l₁).erase l₂, (p (ω l)).toReal :=
          Finset.prod_congr rfl fun l hl => by
            rw [ite_eq_right (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1,
              ite_eq_right (Finset.mem_erase.mp hl).1]
        rw [hrest]; ring
      rw [Finset.sum_congr rfl fun ω _ => hterm ω,
        ← Fintype.prod_sum (fun l x =>
          if l = l₁ then (p x).toReal * (g x - μ)
          else if l = l₂ then (p x).toReal * (g x - μ)
          else (p x).toReal)]
      refine Finset.prod_eq_zero (Finset.mem_univ l₁) ?_
      simp only [↓reduceIte, mul_sub, Finset.sum_sub_distrib, hμ, ← Finset.sum_mul, hsum_p,
        one_mul, sub_self]
  simp_rw [hcross]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hK0 : (0 : ℝ) < (K : ℝ) := by positivity
  calc ((K : ℝ)⁻¹) ^ 2 * ((K : ℝ) * ∑ x : Ω, (p x).toReal * (g x - μ) ^ 2)
      ≤ ((K : ℝ)⁻¹) ^ 2 * ((K : ℝ) * V) := by gcongr
    _ = V / (K : ℝ) := by field_simp [hK0.ne']

/-- **Theorem 28 (`thm:CST`, Classical Shadow Tomography with Low-Degree Pauli Observables,
Huang--Kueng--Preskill 2020)** — proved completely under standard Lean axioms!
Given an unknown `m`-qubit density matrix `ρ`, parameters `η₀ > 0` and `δ ∈ (0, 1]`, and
`T = 2 * r * K` random Pauli measurements (with `K = ⌈3 * 3^k / η₀²⌉ + 1` and
`r = ⌈18 * log (|F_k| / δ)⌉ + 1`, so `T = O((3^k / η₀²) log (|F_k| / δ))`), the clamped
median-of-means classical shadow estimator outputs `s̃(P) ∈ [-1, 1]` for all `P ∈ F_k` such that
`|s̃(P) - Tr(P ρ)| ≤ η₀` simultaneously with probability at least `1 - δ`. -/
theorem classical_shadow_tomography {m k : ℕ}
    (ρ : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) (hρ : Cslib.Quantum.IsDensityMatrix ρ)
    {η₀ δ : ℝ} (hη₀ : 0 < η₀) (hδ0 : 0 < δ) (_hδ1 : δ ≤ 1) :
    let K : ℕ := Nat.ceil (3 * (3 : ℝ) ^ k / η₀ ^ 2) + 1
    let r : ℕ := Nat.ceil (18 * Real.log (((lowDegreePaulis m k).card : ℝ) / δ)) + 1
    let Ω := (Fin m → PauliBasis) × (Fin m → Bool)
    let p_block : PMF (Fin K → Ω) := Cslib.Probability.PMF.pi (fun _ => shadowPMF ρ hρ)
    let p_all : PMF (Fin (2 * r) → Fin K → Ω) := Cslib.Probability.PMF.pi (fun _ => p_block)
    let est (P : PauliString m) (ω : Fin (2 * r) → Fin K → Ω) : ℝ :=
      max (-1) (min 1 (Cslib.median fun i =>
        (K : ℝ)⁻¹ * ∑ l : Fin K, shadowEstimator P (ω i l)))
    (∀ P ω, est P ω ∈ Set.Icc (-1 : ℝ) 1) ∧
    (p_all.toOuterMeasure {ω | ∃ P ∈ lowDegreePaulis m k,
        η₀ < |est P ω - (P.toMatrix * ρ).trace.re|}).toReal ≤ δ := by
  intro K r Ω p_block p_all est
  refine ⟨fun P ω => ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩, ?_⟩
  have hcard_pos : 0 < (lowDegreePaulis m k).card := by
    refine Finset.card_pos.mpr ⟨fun _ => .I, ?_⟩
    simp only [lowDegreePaulis, Finset.mem_filter, Finset.mem_univ, true_and,
      PauliString.degree_eq_card_supp]
    have h0 : PauliString.supp (fun _ : Fin m => SinglePauli.I) = ∅ := by
      ext i; rw [PauliString.mem_supp_iff]; simp
    rw [h0, Finset.card_empty]
    exact Nat.zero_le k
  have hunion :
      (p_all.toOuterMeasure {ω | ∃ P ∈ lowDegreePaulis m k,
          η₀ < |est P ω - (P.toMatrix * ρ).trace.re|}).toReal ≤
        ∑ P ∈ lowDegreePaulis m k,
          (p_all.toOuterMeasure {ω | η₀ < |est P ω - (P.toMatrix * ρ).trace.re|}).toReal := by
    simp_rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun ω _ => ?_
    split_ifs with hω
    · rcases hω with ⟨P, hP, hgt⟩
      have hsingle_le := Finset.single_le_sum
        (f := fun Q => if ω ∈ {ω | η₀ < |est Q ω - (Q.toMatrix * ρ).trace.re|} then
          (p_all ω).toReal else 0)
        (fun Q _ => by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]) hP
      simpa [hgt] using hsingle_le
    · exact Finset.sum_nonneg fun Q _ => by
        split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
  have hsingle (P : PauliString m) (hP : P ∈ lowDegreePaulis m k) :
      (p_all.toOuterMeasure {ω | η₀ < |est P ω - (P.toMatrix * ρ).trace.re|}).toReal ≤
        δ / ((lowDegreePaulis m k).card : ℝ) := by
    set μ := (P.toMatrix * ρ).trace.re
    have hμ_bound : |μ| ≤ 1 := by
      have hpm (s : ℝ) (hs : s = 1 ∨ s = -1) :
          ((1 : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) + (s : ℂ) • P.toMatrix).PosSemidef := by
        have hmul : ((2 : ℂ)⁻¹ • (1 + (s : ℂ) • P.toMatrix)) *
            ((2 : ℂ)⁻¹ • (1 + (s : ℂ) • P.toMatrix)) =
            (2 : ℂ)⁻¹ • (1 + (s : ℂ) • P.toMatrix) := by
          simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
            Matrix.one_mul, Matrix.mul_one, P.toMatrix_mul_self, smul_add, smul_smul]
          rcases hs with rfl | rfl <;>
            simp only [Complex.ofReal_one, Complex.ofReal_neg] <;>
            ext u v <;>
            simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul] <;>
            ring
        have hH : ((2 : ℂ)⁻¹ • (1 + (s : ℂ) • P.toMatrix)).IsHermitian := by
          rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
            Matrix.conjTranspose_one, Matrix.conjTranspose_smul, P.toMatrix_isHermitian.eq]
          simp [Complex.conj_ofReal]
        have h2 : ((2 : ℂ)⁻¹ • (1 + (s : ℂ) • P.toMatrix)).PosSemidef := by
          rw [show (2 : ℂ)⁻¹ • (1 + (s : ℂ) • P.toMatrix) =
              ((2 : ℂ)⁻¹ • (1 + (s : ℂ) • P.toMatrix))ᴴ *
                ((2 : ℂ)⁻¹ • (1 + (s : ℂ) • P.toMatrix)) by rw [hH.eq, hmul]]
          exact Matrix.posSemidef_conjTranspose_mul_self _
        simpa [smul_smul] using h2.smul (by norm_num : (0 : ℂ) ≤ (2 : ℂ))
      have htr_pos := trace_mul_nonneg_of_posSemidef (hpm 1 (Or.inl rfl)) hρ.posSemidef
      have htr_neg := trace_mul_nonneg_of_posSemidef (hpm (-1) (Or.inr rfl)) hρ.posSemidef
      rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
        hρ.trace_eq_one, smul_eq_mul, Complex.ofReal_one, one_mul] at htr_pos
      rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
        hρ.trace_eq_one, smul_eq_mul, Complex.ofReal_neg, Complex.ofReal_one,
        neg_one_mul] at htr_neg
      have h1 : (0 : ℝ) ≤ 1 + μ := by
        simpa [μ] using (Complex.le_def.mp htr_pos).1
      have h2 : (0 : ℝ) ≤ 1 - μ := by
        simpa [μ, sub_eq_add_neg] using (Complex.le_def.mp htr_neg).1
      rw [abs_le]; constructor <;> linarith
    have hclamp (x : ℝ) : |max (-1) (min 1 x) - μ| ≤ |x - μ| := by
      have hμ1 : -1 ≤ μ := (abs_le.mp hμ_bound).1
      have hμ2 : μ ≤ 1 := (abs_le.mp hμ_bound).2
      rcases le_total x 1 with hx1 | hx1
      · rw [min_eq_right hx1]
        rcases le_total (-1) x with hx2 | hx2
        · rw [max_eq_right hx2]
        · rw [max_eq_left hx2, abs_le]
          constructor <;> linarith [le_abs_self (x - μ), neg_abs_le (x - μ)]
      · rw [min_eq_left hx1, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1), abs_le]
        constructor <;> linarith [le_abs_self (x - μ), neg_abs_le (x - μ)]
    have hbad_block : (p_block.toOuterMeasure {u : Fin K → Ω |
        η₀ < |(K : ℝ)⁻¹ * (∑ l : Fin K, shadowEstimator P (u l)) - μ|}).toReal ≤ 1 / 3 := by
      have hvar : ∑ s : Ω, (shadowPMF ρ hρ s).toReal * (shadowEstimator P s - μ) ^ 2 ≤
          (3 : ℝ) ^ k := by
        have hexp_eq : ∑ s : Ω, (shadowPMF ρ hρ s).toReal * (shadowEstimator P s - μ) ^ 2 =
            (3 : ℝ) ^ P.degree - μ ^ 2 := by
          have h1 : ∀ s, (shadowEstimator P s - μ) ^ 2 =
              shadowEstimator P s ^ 2 - 2 * μ * shadowEstimator P s + μ ^ 2 := fun s => by ring
          simp_rw [h1, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
          rw [shadowEstimator_sq_expect]
          have h2 : ∑ s : Ω, (shadowPMF ρ hρ s).toReal * (2 * μ * shadowEstimator P s) =
              2 * μ ^ 2 := by
            have : ∀ s, (shadowPMF ρ hρ s).toReal * (2 * μ * shadowEstimator P s) =
                2 * μ * ((shadowPMF ρ hρ s).toReal * shadowEstimator P s) := fun _ => by ring
            simp_rw [this]
            rw [← Finset.mul_sum, shadowEstimator_expect]
            dsimp only [μ]; ring
          have h3 : ∑ s : Ω, (shadowPMF ρ hρ s).toReal * μ ^ 2 = μ ^ 2 := by
            rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
          rw [h2, h3]; ring
        rw [hexp_eq]
        have hdeg : P.degree ≤ k := (Finset.mem_filter.mp hP).2
        have hpow : (3 : ℝ) ^ P.degree ≤ (3 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hdeg
        nlinarith [sq_nonneg μ]
      have hmean_var := pmf_pi_mean_var_le (shadowPMF ρ hρ) (shadowEstimator P)
        (shadowEstimator_expect ρ hρ P) hvar (by omega : 1 ≤ K)
      have hmarkov : η₀ ^ 2 * (p_block.toOuterMeasure {u : Fin K → Ω |
          η₀ < |(K : ℝ)⁻¹ * (∑ l : Fin K, shadowEstimator P (u l)) - μ|}).toReal ≤
          (3 : ℝ) ^ k / (K : ℝ) := by
        rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.mul_sum]
        refine (Finset.sum_le_sum fun u _ => ?_).trans hmean_var
        split_ifs with hgt
        · simp only [Set.mem_ofPred_eq] at hgt
          have hsq : η₀ ^ 2 ≤ ((K : ℝ)⁻¹ * (∑ l : Fin K, shadowEstimator P (u l)) - μ) ^ 2 := by
            rw [← sq_abs ((K : ℝ)⁻¹ * (∑ l : Fin K, shadowEstimator P (u l)) - μ)]
            exact pow_le_pow_left₀ hη₀.le hgt.le 2
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left hsq ENNReal.toReal_nonneg
        · rw [mul_zero]
          exact mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
      have hK_ge : 3 * (3 : ℝ) ^ k / η₀ ^ 2 ≤ (K : ℝ) := by
        have h1 : 3 * (3 : ℝ) ^ k / η₀ ^ 2 ≤ (Nat.ceil (3 * (3 : ℝ) ^ k / η₀ ^ 2) : ℝ) :=
          Nat.le_ceil _
        have h2 : (Nat.ceil (3 * (3 : ℝ) ^ k / η₀ ^ 2) : ℝ) ≤ (K : ℝ) := by
          dsimp [K]; push_cast; linarith
        exact h1.trans h2
      have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
      have hdiv : (3 : ℝ) ^ k / (K : ℝ) ≤ η₀ ^ 2 / 3 := by
        rw [div_le_div_iff₀ hK_pos (by norm_num)]
        have := (div_le_iff₀ (sq_pos_of_pos hη₀)).mp hK_ge
        linarith
      nlinarith [sq_pos_of_pos hη₀]
    let score : (Fin K → Ω) → ℝ := fun u =>
      if η₀ < |(K : ℝ)⁻¹ * (∑ l : Fin K, shadowEstimator P (u l)) - μ| then 1 else 0
    have hscore : ∀ (i : Fin (2 * r)) (u : Fin K → Ω),
        u ∈ p_block.support → score u ∈ Set.Icc 0 1 := by
      intro _ u _; dsimp [score]; split_ifs <;> norm_num
    have hscore_mean : ∑ _ : Fin (2 * r), ∑ u : Fin K → Ω, (p_block u).toReal * score u ≤
        (2 * (r : ℝ) / 3) := by
      have h1 : ∑ u : Fin K → Ω, (p_block u).toReal * score u =
          (p_block.toOuterMeasure {u : Fin K → Ω |
            η₀ < |(K : ℝ)⁻¹ * (∑ l : Fin K, shadowEstimator P (u l)) - μ|}).toReal := by
        rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
        rfl
      simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have : ((2 * r : ℕ) : ℝ) = 2 * (r : ℝ) := by push_cast; ring
      rw [this]
      nlinarith [show (0 : ℝ) ≤ (r : ℝ) from Nat.cast_nonneg r]
    have hchernoff := Cslib.Probability.PMF.pi_sum_ge_one_add_mul_of_le_one
      (fun _ : Fin (2 * r) => p_block) (fun _ => score) hscore
      (μ := 2 * (r : ℝ) / 3) (δ := 1 / 2) hscore_mean (by norm_num) (by norm_num)
    have hsub_ev : {ω | η₀ < |est P ω - μ|} ⊆
        {ω | (1 + (1 / 2 : ℝ)) * (2 * (r : ℝ) / 3) ≤ ∑ i : Fin (2 * r), score (ω i)} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have hmed_gt : η₀ < |Cslib.median (fun i =>
          (K : ℝ)⁻¹ * ∑ l : Fin K, shadowEstimator P (ω i l)) - μ| :=
        lt_of_lt_of_le hω (hclamp _)
      have hge_r : r ≤ #{i : Fin (2 * r) |
          η₀ < |(K : ℝ)⁻¹ * (∑ l : Fin K, shadowEstimator P (ω i l)) - μ|} := by
        by_contra hlt
        push Not at hlt
        let a : Fin (2 * r) → ℝ := fun i => (K : ℝ)⁻¹ * ∑ l : Fin K, shadowEstimator P (ω i l)
        change #{i : Fin (2 * r) | η₀ < |a i - μ|} < r at hlt
        have hgood : r + 1 ≤ #{i : Fin (2 * r) | |a i - μ| ≤ η₀} := by
          have htot := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin (2 * r)))) (fun i => η₀ < |a i - μ|)
          simp only [Finset.card_univ, Fintype.card_fin, not_lt] at htot
          omega
        have habs : |Cslib.median a - μ| ≤ η₀ :=
          Cslib.abs_median_sub_le (by rw [Fintype.card_fin]; omega)
        exact not_le_of_gt hmed_gt habs
      have hsum_score : (r : ℝ) ≤ ∑ i : Fin (2 * r), score (ω i) := by
        simp only [score, Finset.sum_boole]
        exact_mod_cast hge_r
      linarith
    have hprob_le : (p_all.toOuterMeasure {ω | η₀ < |est P ω - μ|}).toReal ≤
        Real.exp (-((1 / 2 : ℝ) ^ 2 * (2 * (r : ℝ) / 3) / 3)) := by
      refine (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top p_all _)
        (p_all.toOuterMeasure.mono hsub_ev)).trans hchernoff
    refine hprob_le.trans ?_
    have hr_ge : 18 * Real.log (((lowDegreePaulis m k).card : ℝ) / δ) ≤ (r : ℝ) := by
      have h1 : 18 * Real.log (((lowDegreePaulis m k).card : ℝ) / δ) ≤
          (Nat.ceil (18 * Real.log (((lowDegreePaulis m k).card : ℝ) / δ)) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (18 * Real.log (((lowDegreePaulis m k).card : ℝ) / δ)) : ℝ) ≤
          (r : ℝ) := by
        dsimp [r]; push_cast; linarith
      exact h1.trans h2
    have hdiv_pos : (0 : ℝ) < ((lowDegreePaulis m k).card : ℝ) / δ := by positivity
    calc Real.exp (-((1 / 2 : ℝ) ^ 2 * (2 * (r : ℝ) / 3) / 3))
        = Real.exp (-(r : ℝ) / 18) := by congr 1; ring
      _ ≤ Real.exp (-Real.log (((lowDegreePaulis m k).card : ℝ) / δ)) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = (((lowDegreePaulis m k).card : ℝ) / δ)⁻¹ := by
          rw [Real.exp_neg, Real.exp_log hdiv_pos]
      _ = δ / ((lowDegreePaulis m k).card : ℝ) := by rw [inv_div]
  calc (p_all.toOuterMeasure {ω | ∃ P ∈ lowDegreePaulis m k,
          η₀ < |est P ω - (P.toMatrix * ρ).trace.re|}).toReal
      ≤ ∑ P ∈ lowDegreePaulis m k,
          (p_all.toOuterMeasure {ω | η₀ < |est P ω - (P.toMatrix * ρ).trace.re|}).toReal := hunion
    _ ≤ ∑ _P ∈ lowDegreePaulis m k, δ / ((lowDegreePaulis m k).card : ℝ) :=
        Finset.sum_le_sum hsingle
    _ = δ := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)]

end Papers.arxiv_2311_09631
