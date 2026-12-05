module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis Drouot, Xiaowen Zhu, "Topological
   Edge Spectrum Along Curved Interfaces", arXiv:2311.00918, https://arxiv.org/abs/2311.00918,
   DOI: https://doi.org/10.1093/imrn/rnae212. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorIdeal.ProjectionPairIndex
public import Papers.arxiv_2311_00918.BulkConductanceCrescent
public import Papers.arxiv_2311_00918.SpectralProjections
public import Papers.arxiv_2311_00918.TraceEstimates
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.Fredholm.CompactPerturbation
import TauCeti.Analysis.OperatorIdeal.Nuclear.Basic

/-!
# Laughlin Unitary Trace Formula and Fredholm Index Invariance

This module proves the trace-class factorization, compact perturbation invariance of the Fredholm
index, and triple-site trace expansions needed for Remark `\label{rmk: interger_conductance}`
(`\cite{EGS05}*{Proposition 3}`) under standard Lean axioms.

## Main declarations

- `laughlinUnitaryAt`, `laughlinUnitary`: the unitary Laughlin phase multiplication operators
  $U_\xi$ ($\xi \in \mathbb{R}^2$) and $U_0$ on $\ell^2(\mathbb{Z}^2, \mathbb{C}^d)$.
- `mem_traceClass_laughlinConj_sub_cube`, `operatorTrace_laughlinConj_sub_cube_eq_index`:
  Hilbert–Schmidt factorization showing $(U_\xi P U_\xi^* - P)^3$ is trace-class with trace
  constant in $\xi$ and equal to $\mathrm{ind}(P U_0 P)$ via compact perturbation invariance.
- `switchAreaFactor`: the discrete area kernel arising from the double switch commutator
  $P [[P, \Lambda_1(\cdot - n_1)], [P, \Lambda_2(\cdot - n_2)]]$.
- `operatorTrace_laughlinConj_sub_cube_eq_tsum`, `operatorTrace_proj_comm_switch_eq_tsum`:
  triple-site trace expansions in terms of `crescentFactor` and `switchAreaFactor`.

## Source correspondence

Corresponds to `main2.tex` (`arXiv:2311.00918`):
- Section 1.2 & Remark 1 (citing `[EGS05, Proposition 3]`).
-/

public section

noncomputable section

namespace Papers.arxiv_2311_00918

open Filter Set Topology ContinuousLinearMap
open scoped ENNReal NNReal InnerProductSpace lp

/-! ### 1. Laughlin Unitary, Conjugated Kernel Decay, and Trace-Class Cube -/

private lemma memℓp_unitPhase {d : ℕ} {φ : ℤ × ℤ → ℂ} (hφ : ∀ x, ‖φ x‖ = 1)
    (u : LatticeL2 d) : Memℓp (fun x : ℤ × ℤ ↦ φ x • u x) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  exact (u.2.summable (by norm_num)).congr fun x ↦ by simp [norm_smul, hφ x]

/-- The unitary Laughlin phase multiplication operator $(U_\xi u)(\mathbf{x}) =
u_\xi(\mathbf{x}) u(\mathbf{x})$ centered at $\xi \in \mathbb{R}^2$. -/
def laughlinUnitaryAt (d : ℕ) (ξ : ℝ × ℝ) : LatticeL2 d ≃ₗᵢ[ℂ] LatticeL2 d where
  toFun u := ⟨fun x ↦ laughlinPhase ξ x • u x, memℓp_unitPhase (norm_laughlinPhase ξ) u⟩
  map_add' _ _ := lp.ext (funext fun _ ↦ smul_add _ _ _)
  map_smul' c u := lp.ext (funext fun x ↦ smul_comm (laughlinPhase ξ x) c (u x))
  invFun u := ⟨fun x ↦ star (laughlinPhase ξ x) • u x,
    memℓp_unitPhase (fun x ↦ by rw [norm_star, norm_laughlinPhase]) u⟩
  left_inv u := lp.ext (funext fun x ↦ by
    change star (laughlinPhase ξ x) • (laughlinPhase ξ x • u x) = u x
    rw [smul_smul, star_laughlinPhase_mul_self, one_smul])
  right_inv u := lp.ext (funext fun x ↦ by
    change laughlinPhase ξ x • (star (laughlinPhase ξ x) • u x) = u x
    rw [smul_smul, laughlinPhase_mul_star_self, one_smul])
  norm_map' u := by
    let v : LatticeL2 d :=
      ⟨fun x ↦ laughlinPhase ξ x • u x, memℓp_unitPhase (norm_laughlinPhase ξ) u⟩
    change ‖v‖ = ‖u‖
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    have h1 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) v
    have h2 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) u
    have h3 : (∑' x : ℤ × ℤ, ‖v x‖ ^ (2 : ℝ)) = ∑' x : ℤ × ℤ, ‖u x‖ ^ (2 : ℝ) :=
      tsum_congr fun x ↦ by simp [v, norm_smul, norm_laughlinPhase]
    simpa [Real.rpow_two] using h1.trans (h3.trans h2.symm)

@[simp]
theorem laughlinUnitaryAt_apply (d : ℕ) (ξ : ℝ × ℝ) (u : LatticeL2 d) (x : ℤ × ℤ) :
    laughlinUnitaryAt d ξ u x = laughlinPhase ξ x • u x := by rfl

@[simp]
theorem laughlinUnitaryAt_symm_apply (d : ℕ) (ξ : ℝ × ℝ) (u : LatticeL2 d) (x : ℤ × ℤ) :
    (laughlinUnitaryAt d ξ).symm u x = star (laughlinPhase ξ x) • u x := by rfl

theorem laughlinUnitaryAt_coe (d : ℕ) (ξ : ℝ × ℝ) :
    (laughlinUnitaryAt d ξ : LatticeL2 d →L[ℂ] LatticeL2 d) =
      mulOp d (laughlinPhase ξ) zero_le_one (fun x ↦ (norm_laughlinPhase ξ x).le) := by
  ext u x; simp

/-- The unitary Laughlin phase multiplication operator $U_0$ centered at the origin. -/
def laughlinUnitary (d : ℕ) : LatticeL2 d ≃ₗᵢ[ℂ] LatticeL2 d := laughlinUnitaryAt d 0

theorem laughlinUnitary_def (d : ℕ) : laughlinUnitary d = laughlinUnitaryAt d 0 := by rfl

@[simp]
theorem laughlinUnitary_apply (d : ℕ) (u : LatticeL2 d) (x : ℤ × ℤ) :
    laughlinUnitary d u x = laughlinPhase 0 x • u x := by rfl

@[simp]
theorem laughlinUnitary_symm_apply (d : ℕ) (u : LatticeL2 d) (x : ℤ × ℤ) :
    (laughlinUnitary d).symm u x = star (laughlinPhase 0 x) • u x := by rfl

private lemma norm_opBlock_mul_le {d : ℕ} (A B : LatticeL2 d →L[ℂ] LatticeL2 d)
    {x z : ℤ × ℤ} (hsum : Summable fun y : ℤ × ℤ ↦ ‖opBlock A x y‖ * ‖opBlock B y z‖) :
    ‖opBlock (A * B) x z‖ ≤ ∑' y : ℤ × ℤ, ‖opBlock A x y‖ * ‖opBlock B y z‖ := by
  refine opNorm_le_bound _ (tsum_nonneg fun _ ↦ by positivity) fun v ↦ ?_
  have hpt (y : ℤ × ℤ) : ‖opBlock A x y (opBlock B y z v)‖ ≤
      (‖opBlock A x y‖ * ‖opBlock B y z‖) * ‖v‖ :=
    ((opBlock A x y).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left ((opBlock B y z).le_opNorm v) (norm_nonneg _)).trans_eq
        (by ring))
  have hs_v : Summable fun y : ℤ × ℤ ↦ opBlock A x y (opBlock B y z v) :=
    .of_norm (.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt (hsum.mul_right ‖v‖))
  rw [← (hasSum_opBlock_comp_apply A B x z v).tsum_eq]
  exact (norm_tsum_le_tsum_norm hs_v.norm).trans
    ((hs_v.norm.tsum_le_tsum hpt (hsum.mul_right ‖v‖)).trans_eq tsum_mul_right)

private lemma opBlock_laughlinConj_sub_self {d : ℕ} (P : LatticeL2 d →L[ℂ] LatticeL2 d)
    (ξ : ℝ × ℝ) (x y : ℤ × ℤ) :
    opBlock ((laughlinUnitaryAt d ξ).conjStarAlgEquiv P - P) x y =
      (laughlinPhase ξ x * star (laughlinPhase ξ y) - 1) • opBlock P x y := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [opBlock_sub, sub_apply, smul_apply, opBlock_apply, opBlock_apply,
    LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, laughlinUnitaryAt_apply]
  have hsym : (laughlinUnitaryAt d ξ).symm (lp.single 2 y v) =
      star (laughlinPhase ξ y) • lp.single 2 y v := by
    refine lp.ext (funext fun z ↦ ?_)
    rw [laughlinUnitaryAt_symm_apply, lp.coeFn_smul, Pi.smul_apply]
    by_cases hzy : z = y
    · subst hzy; rfl
    · rw [lp.single_apply_ne (E := fun _ : ℤ × ℤ ↦ FiberSpace d) 2 y v hzy, smul_zero, smul_zero]
  rw [hsym, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_smul, sub_smul, one_smul]

theorem one_add_l1Norm_le_mul_shift (ξ : ℝ × ℝ) (x : ℤ × ℤ) :
    1 + (l1Norm x : ℝ) ≤ (1 + |ξ.1| + |ξ.2|) * (1 + |(x.1 : ℝ) - ξ.1| + |(x.2 : ℝ) - ξ.2|) := by
  have h1 : |(x.1 : ℝ)| ≤ |(x.1 : ℝ) - ξ.1| + |ξ.1| := by
    simpa [sub_add_cancel] using abs_add_le ((x.1 : ℝ) - ξ.1) ξ.1
  have h2 : |(x.2 : ℝ)| ≤ |(x.2 : ℝ) - ξ.2| + |ξ.2| := by
    simpa [sub_add_cancel] using abs_add_le ((x.2 : ℝ) - ξ.2) ξ.2
  rw [l1Norm_cast_real]
  have := abs_nonneg ξ.1; have := abs_nonneg ξ.2
  have := abs_nonneg ((x.1 : ℝ) - ξ.1); have := abs_nonneg ((x.2 : ℝ) - ξ.2); nlinarith

private lemma one_add_l1Norm_le_mul_dist (x y : ℤ × ℤ) :
    1 + (l1Norm y : ℝ) ≤ (1 + (l1Norm x : ℝ)) * (1 + l1Dist x y) := by
  have h1 : |(y.1 : ℝ)| ≤ |(x.1 : ℝ)| + |(x.1 : ℝ) - y.1| := by
    simpa [sub_add_cancel, abs_sub_comm, add_comm] using abs_add_le ((y.1 : ℝ) - x.1) (x.1 : ℝ)
  have h2 : |(y.2 : ℝ)| ≤ |(x.2 : ℝ)| + |(x.2 : ℝ) - y.2| := by
    simpa [sub_add_cancel, abs_sub_comm, add_comm] using abs_add_le ((y.2 : ℝ) - x.2) (x.2 : ℝ)
  rw [l1Norm_cast_real, l1Norm_cast_real, l1Dist_eq_abs_add_abs]
  have : 0 ≤ |(x.1 : ℝ)| + |(x.2 : ℝ)| := by positivity
  have : 0 ≤ |(x.1 : ℝ) - y.1| + |(x.2 : ℝ) - y.2| := by positivity
  nlinarith

private lemma one_add_pow_mul_exp_le {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) (k : ℕ) :
    (1 + t) ^ k * Real.exp (-(k : ℝ) * a * t) ≤ (1 + a⁻¹) ^ k := by
  have hge : 1 + t ≤ (1 + a⁻¹) * (1 + a * t) := by
    have ha1 : a⁻¹ * (a * t) = t := by field_simp [ha.ne']
    nlinarith [inv_pos.2 ha]
  have h1 : 1 + t ≤ (1 + a⁻¹) * Real.exp (a * t) :=
    hge.trans (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (a * t)])
      (by positivity))
  have hpow : (1 + t) ^ k ≤ (1 + a⁻¹) ^ k * Real.exp ((k : ℝ) * (a * t)) := by
    rw [Real.exp_nat_mul, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) h1 k
  refine (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add, show (k : ℝ) * (a * t) + -(k : ℝ) * a * t = 0 by ring,
    Real.exp_zero, mul_one]

private lemma one_add_pow_mul_exp_two_le {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) (k : ℕ) :
    (1 + t) ^ k * Real.exp (-2 * (k : ℝ) * a * t) ≤
      (1 + a⁻¹) ^ k * Real.exp (-(k : ℝ) * a * t) := by
  rw [show -2 * (k : ℝ) * a * t = -(k : ℝ) * a * t + -(k : ℝ) * a * t by ring, Real.exp_add,
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (one_add_pow_mul_exp_le ha ht k) (Real.exp_pos _).le

private lemma one_add_mul_exp_two_le {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    (1 + t) * Real.exp (-2 * a * t) ≤ (1 + a⁻¹) * Real.exp (-a * t) := by
  simpa only [pow_one, Nat.cast_one, mul_one, neg_mul, one_mul] using
    one_add_pow_mul_exp_two_le ha ht 1

private lemma summable_exp_neg_l1Norm {β : ℝ} (hβ : 0 < β) :
    Summable fun u : ℤ × ℤ ↦ Real.exp (-β * (l1Norm u : ℝ)) :=
  (summable_exp_neg_two_mul_l1Norm (by positivity : 0 < β / 2)).congr fun _ ↦ by congr 1; ring

theorem summable_exp_neg_l1Dist {β : ℝ} (hβ : 0 < β) (x : ℤ × ℤ) :
    Summable fun y : ℤ × ℤ ↦ Real.exp (-β * l1Dist x y) := by
  refine ((Equiv.subLeft x).summable_iff.2 (summable_exp_neg_l1Norm hβ)).congr fun y ↦ ?_
  simp only [Function.comp_apply, Equiv.subLeft_apply, l1Dist_def]

theorem tsum_exp_neg_l1Dist_le {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (x : ℤ × ℤ) :
    (∑' y : ℤ × ℤ, Real.exp (-β * l1Dist x y)) ≤ 4 / (β / 2) ^ 2 := by
  have heq : (fun y : ℤ × ℤ ↦ Real.exp (-β * l1Dist x y)) =
      fun y : ℤ × ℤ ↦ Real.exp (-2 * (β / 2) * (l1Norm (Equiv.subLeft x y) : ℝ)) := by
    ext y; rw [Equiv.subLeft_apply, l1Dist_def]; congr 1; ring
  rw [heq, (Equiv.subLeft x).tsum_eq fun u : ℤ × ℤ ↦ Real.exp (-2 * (β / 2) * (l1Norm u : ℝ))]
  exact tsum_exp_neg_two_mul_l1Norm_le (by positivity) (by linarith)

private lemma tsum_exp_neg_l1Norm_le {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    (∑' u : ℤ × ℤ, Real.exp (-β * (l1Norm u : ℝ))) ≤ 4 / (β / 2) ^ 2 := by
  simpa only [l1Dist_def, zero_sub, l1Norm_neg] using tsum_exp_neg_l1Dist_le hβ0 hβ1 0

private lemma summable_invCube_mul_exp {β : ℝ} (hβ : 0 < β) :
    Summable fun p : (ℤ × ℤ) × (ℤ × ℤ) ↦
      ((1 + (l1Norm p.1 : ℝ)) ^ 3)⁻¹ * Real.exp (-β * l1Dist p.1 p.2) := by
  let e : ((ℤ × ℤ) × (ℤ × ℤ)) ≃ ((ℤ × ℤ) × (ℤ × ℤ)) :=
    { toFun := fun p ↦ (p.1, p.2 - p.1), invFun := fun q ↦ (q.1, q.1 + q.2),
      left_inv := fun ⟨_, _⟩ ↦ by ext <;> simp, right_inv := fun ⟨_, _⟩ ↦ by ext <;> simp }
  rw [← e.symm.summable_iff]
  refine (summable_mul_of_summable_norm summable_inv_one_add_l1Norm_cube.norm
    (summable_exp_neg_l1Norm hβ).norm).congr fun ⟨x, u⟩ ↦ ?_
  simp only [Function.comp_apply, e, Equiv.coe_fn_symm_mk, l1Dist_def, sub_add_cancel_left,
    l1Norm_neg]

private def tripleShiftEquiv :
    ((ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) ≃ ((ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) where
  toFun t := (t.1, t.2.1 - t.1, t.2.2 - t.1)
  invFun s := (s.1, s.1 + s.2.1, s.1 + s.2.2)
  left_inv := fun ⟨_, _, _⟩ ↦ by ext <;> simp
  right_inv := fun ⟨_, _, _⟩ ↦ by ext <;> simp

theorem summable_weight_mul_exp_triple {β : ℝ} (hβ : 0 < β) {w : ℤ × ℤ → ℝ}
    (hws : Summable w) :
    Summable fun t : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) ↦
      w t.1 * (Real.exp (-β * l1Dist t.1 t.2.1) * Real.exp (-β * l1Dist t.2.2 t.1)) := by
  rw [← tripleShiftEquiv.symm.summable_iff]
  have hs_exp := summable_exp_neg_l1Norm hβ
  have hs_uv := summable_mul_of_summable_norm hs_exp.norm hs_exp.norm
  refine (summable_mul_of_summable_norm hws.norm hs_uv.norm).congr fun ⟨x, u, v⟩ ↦ ?_
  simp only [Function.comp_apply, tripleShiftEquiv, Equiv.coe_fn_symm_mk, l1Dist_def,
    sub_add_cancel_left, l1Norm_neg, add_sub_cancel_left]

theorem tsum_weight_mul_exp_triple_le {β : ℝ} (hβ : β ∈ Set.Ioc (0 : ℝ) 1)
    {w : ℤ × ℤ → ℝ} (hw : ∀ x, 0 ≤ w x) (hws : Summable w) :
    (∑' t : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ),
        w t.1 * (Real.exp (-β * l1Dist t.1 t.2.1) * Real.exp (-β * l1Dist t.2.2 t.1))) ≤
      (∑' x : ℤ × ℤ, w x) * (4 / (β / 2) ^ 2) ^ 2 := by
  have hs_exp := summable_exp_neg_l1Norm hβ.1
  have hs_uv := summable_mul_of_summable_norm hs_exp.norm hs_exp.norm
  have hcomp : (fun s : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) ↦
      w (tripleShiftEquiv.symm s).1 *
        (Real.exp (-β * l1Dist (tripleShiftEquiv.symm s).1 (tripleShiftEquiv.symm s).2.1) *
          Real.exp (-β * l1Dist (tripleShiftEquiv.symm s).2.2
            (tripleShiftEquiv.symm s).1))) =
      fun s ↦ w s.1 * (Real.exp (-β * (l1Norm s.2.1 : ℝ)) *
        Real.exp (-β * (l1Norm s.2.2 : ℝ))) := by
    ext ⟨x, u, v⟩
    simp only [tripleShiftEquiv, Equiv.coe_fn_symm_mk, l1Dist_def, sub_add_cancel_left, l1Norm_neg,
      add_sub_cancel_left]
  rw [← tripleShiftEquiv.symm.tsum_eq, hcomp, ← tsum_mul_tsum_of_summable_norm hws.norm hs_uv.norm,
    ← tsum_mul_tsum_of_summable_norm hs_exp.norm hs_exp.norm,
    ← sq (∑' u : ℤ × ℤ, Real.exp (-β * (l1Norm u : ℝ)))]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (tsum_nonneg fun _ ↦ (Real.exp_pos _).le)
    (tsum_exp_neg_l1Norm_le hβ.1 hβ.2) 2) (tsum_nonneg hw)

private lemma norm_opBlock_conjSub_le_left {d : ℕ} {P : LatticeL2 d →L[ℂ] LatticeL2 d}
    {C β : ℝ} (hC : 0 < C) (hβ0 : 0 < β)
    (hP : ∀ x y : ℤ × ℤ, ‖opBlock P x y‖ ≤ C * Real.exp (-2 * β * l1Dist x y))
    (ξ : ℝ × ℝ) (x y : ℤ × ℤ) :
    ‖opBlock ((laughlinUnitaryAt d ξ).conjStarAlgEquiv P - P) x y‖ ≤
      (6 * C * (1 + |ξ.1| + |ξ.2|) * (1 + β⁻¹)) * (1 + (l1Norm x : ℝ))⁻¹ *
        Real.exp (-β * l1Dist x y) := by
  rw [opBlock_laughlinConj_sub_self, norm_smul]
  have hinv : (1 + |(x.1 : ℝ) - ξ.1| + |(x.2 : ℝ) - ξ.2|)⁻¹ ≤
      (1 + |ξ.1| + |ξ.2|) * (1 + (l1Norm x : ℝ))⁻¹ := by
    rw [le_mul_inv_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
    exact (one_add_l1Norm_le_mul_shift ξ x).trans_eq (mul_comm _ _)
  have h1 : ‖laughlinPhase ξ x * star (laughlinPhase ξ y) - 1‖ ≤
      6 * (1 + |ξ.1| + |ξ.2|) * (1 + (l1Norm x : ℝ))⁻¹ * (1 + l1Dist x y) :=
    ((norm_laughlinPhase_mul_star_sub_one_le ξ x y).trans_eq (div_eq_mul_inv _ _)).trans
      ((mul_le_mul_of_nonneg_left hinv (by positivity [l1Dist_nonneg x y])).trans_eq (by ring))
  have hpoly := one_add_mul_exp_two_le hβ0 (l1Dist_nonneg x y)
  have hmul := mul_le_mul h1 (hP x y) (norm_nonneg _) (by positivity [l1Dist_nonneg x y])
  calc ‖laughlinPhase ξ x * star (laughlinPhase ξ y) - 1‖ * ‖opBlock P x y‖
      ≤ (6 * C * (1 + |ξ.1| + |ξ.2|)) * (1 + (l1Norm x : ℝ))⁻¹ *
          ((1 + l1Dist x y) * Real.exp (-2 * β * l1Dist x y)) := hmul.trans_eq (by ring)
    _ ≤ (6 * C * (1 + |ξ.1| + |ξ.2|)) * (1 + (l1Norm x : ℝ))⁻¹ *
          ((1 + β⁻¹) * Real.exp (-β * l1Dist x y)) := by gcongr
    _ = _ := by ring

private lemma norm_opBlock_conjSub_le_right {d : ℕ} {P : LatticeL2 d →L[ℂ] LatticeL2 d}
    {C β : ℝ} (hC : 0 < C) (hβ0 : 0 < β)
    (hP : ∀ x y : ℤ × ℤ, ‖opBlock P x y‖ ≤ C * Real.exp (-2 * β * l1Dist x y))
    (ξ : ℝ × ℝ) (x y : ℤ × ℤ) :
    ‖opBlock ((laughlinUnitaryAt d ξ).conjStarAlgEquiv P - P) x y‖ ≤
      (6 * C * (1 + |ξ.1| + |ξ.2|) * (1 + β⁻¹) * (1 + (β / 2)⁻¹)) * (1 + (l1Norm y : ℝ))⁻¹ *
        Real.exp (-(β / 2) * l1Dist x y) := by
  have hinv : (1 + (l1Norm x : ℝ))⁻¹ ≤ (1 + l1Dist x y) * (1 + (l1Norm y : ℝ))⁻¹ := by
    rw [le_mul_inv_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
    exact one_add_l1Norm_le_mul_dist x y
  have hpoly : (1 + l1Dist x y) * Real.exp (-β * l1Dist x y) ≤
      (1 + (β / 2)⁻¹) * Real.exp (-(β / 2) * l1Dist x y) := by
    rw [show -β * l1Dist x y = -2 * (β / 2) * l1Dist x y by ring]
    exact one_add_mul_exp_two_le (by positivity) (l1Dist_nonneg x y)
  set K₀ := 6 * C * (1 + |ξ.1| + |ξ.2|) * (1 + β⁻¹)
  calc ‖opBlock ((laughlinUnitaryAt d ξ).conjStarAlgEquiv P - P) x y‖
      ≤ K₀ * (1 + (l1Norm x : ℝ))⁻¹ * Real.exp (-β * l1Dist x y) :=
        norm_opBlock_conjSub_le_left hC hβ0 hP ξ x y
    _ ≤ K₀ * ((1 + l1Dist x y) * (1 + (l1Norm y : ℝ))⁻¹) * Real.exp (-β * l1Dist x y) := by gcongr
    _ = K₀ * (1 + (l1Norm y : ℝ))⁻¹ * ((1 + l1Dist x y) * Real.exp (-β * l1Dist x y)) := by ring
    _ ≤ K₀ * (1 + (l1Norm y : ℝ))⁻¹ *
          ((1 + (β / 2)⁻¹) * Real.exp (-(β / 2) * l1Dist x y)) := by gcongr
    _ = _ := by dsimp [K₀]; ring

private lemma norm_opBlock_conjSub_sq_le {d : ℕ} {P : LatticeL2 d →L[ℂ] LatticeL2 d}
    {C β : ℝ} (hC : 0 < C) (hβ : β ∈ Set.Ioc (0 : ℝ) 1)
    (hP : ∀ x y : ℤ × ℤ, ‖opBlock P x y‖ ≤ C * Real.exp (-2 * β * l1Dist x y))
    (ξ : ℝ × ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y z : ℤ × ℤ,
      ‖opBlock (((laughlinUnitaryAt d ξ).conjStarAlgEquiv P - P) *
          ((laughlinUnitaryAt d ξ).conjStarAlgEquiv P - P)) y z‖ ≤
        K * ((1 + (l1Norm y : ℝ)) ^ 2)⁻¹ * Real.exp (-(β / 2) * l1Dist y z) := by
  have hβ0 : 0 < β := hβ.1; have hβ1 : β ≤ 1 := hβ.2
  set D := (laughlinUnitaryAt d ξ).conjStarAlgEquiv P - P
  set K₁ := 6 * C * (1 + |ξ.1| + |ξ.2|) * (1 + β⁻¹)
  refine ⟨K₁ ^ 2 * (1 + (β / 2)⁻¹) * (4 / (β / 4) ^ 2), by positivity, fun y z ↦ ?_⟩
  have hpt (w : ℤ × ℤ) : ‖opBlock D y w‖ * ‖opBlock D w z‖ ≤
      K₁ ^ 2 * (1 + (β / 2)⁻¹) * ((1 + (l1Norm y : ℝ)) ^ 2)⁻¹ *
        Real.exp (-(β / 2) * l1Dist y z) * Real.exp (-(β / 2) * l1Dist z w) := by
    have hinv : (1 + (l1Norm w : ℝ))⁻¹ ≤ (1 + l1Dist y w) * (1 + (l1Norm y : ℝ))⁻¹ := by
      rw [le_mul_inv_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
      exact (one_add_l1Norm_le_mul_dist w y).trans_eq (by rw [l1Dist_comm])
    have hpoly : (1 + l1Dist y w) * Real.exp (-β * l1Dist y w) ≤
        (1 + (β / 2)⁻¹) * Real.exp (-(β / 2) * l1Dist y w) := by
      rw [show -β * l1Dist y w = -2 * (β / 2) * l1Dist y w by ring]
      exact one_add_mul_exp_two_le (by positivity) (l1Dist_nonneg y w)
    have htri : Real.exp (-(β / 2) * l1Dist y w) * Real.exp (-β * l1Dist w z) ≤
        Real.exp (-(β / 2) * l1Dist y z) * Real.exp (-(β / 2) * l1Dist z w) := by
      rw [← Real.exp_add, ← Real.exp_add, l1Dist_comm z w]
      exact Real.exp_le_exp.2 (by nlinarith [l1Dist_triangle y w z])
    calc ‖opBlock D y w‖ * ‖opBlock D w z‖
        ≤ (K₁ * (1 + (l1Norm y : ℝ))⁻¹ * Real.exp (-β * l1Dist y w)) *
            (K₁ * (1 + (l1Norm w : ℝ))⁻¹ * Real.exp (-β * l1Dist w z)) :=
          mul_le_mul (norm_opBlock_conjSub_le_left hC hβ0 hP ξ y w)
            (norm_opBlock_conjSub_le_left hC hβ0 hP ξ w z) (norm_nonneg _) (by positivity)
      _ ≤ (K₁ * (1 + (l1Norm y : ℝ))⁻¹ * Real.exp (-β * l1Dist y w)) *
            (K₁ * ((1 + l1Dist y w) * (1 + (l1Norm y : ℝ))⁻¹) * Real.exp (-β * l1Dist w z)) := by
          gcongr
      _ = K₁ ^ 2 * ((1 + (l1Norm y : ℝ)) ^ 2)⁻¹ *
            ((1 + l1Dist y w) * Real.exp (-β * l1Dist y w)) * Real.exp (-β * l1Dist w z) := by
          rw [sq (1 + (l1Norm y : ℝ)), mul_inv]; ring
      _ ≤ K₁ ^ 2 * ((1 + (l1Norm y : ℝ)) ^ 2)⁻¹ *
            ((1 + (β / 2)⁻¹) * Real.exp (-(β / 2) * l1Dist y w)) * Real.exp (-β * l1Dist w z) := by
          gcongr
      _ = K₁ ^ 2 * (1 + (β / 2)⁻¹) * ((1 + (l1Norm y : ℝ)) ^ 2)⁻¹ *
            (Real.exp (-(β / 2) * l1Dist y w) * Real.exp (-β * l1Dist w z)) := by ring
      _ ≤ K₁ ^ 2 * (1 + (β / 2)⁻¹) * ((1 + (l1Norm y : ℝ)) ^ 2)⁻¹ *
            (Real.exp (-(β / 2) * l1Dist y z) * Real.exp (-(β / 2) * l1Dist z w)) :=
          mul_le_mul_of_nonneg_left htri (by positivity)
      _ = _ := by ring
  have hs_dom := (summable_exp_neg_l1Dist (by positivity : 0 < β / 2) z).mul_left
    (K₁ ^ 2 * (1 + (β / 2)⁻¹) * ((1 + (l1Norm y : ℝ)) ^ 2)⁻¹ * Real.exp (-(β / 2) * l1Dist y z))
  have hs_prod := Summable.of_nonneg_of_le (fun _ ↦ by positivity) hpt hs_dom
  have htsum_le : (∑' w : ℤ × ℤ, Real.exp (-(β / 2) * l1Dist z w)) ≤ 4 / (β / 4) ^ 2 := by
    simpa only [show β / 2 / 2 = β / 4 by ring] using
      tsum_exp_neg_l1Dist_le (β := β / 2) (by positivity) (by linarith) z
  exact (norm_opBlock_mul_le D D hs_prod).trans
    (((hs_prod.tsum_le_tsum hpt hs_dom).trans_eq tsum_mul_left).trans
      ((mul_le_mul_of_nonneg_left htsum_le (by positivity)).trans_eq (by ring)))

/-- Trace-class membership of $(U_\xi P U_\xi^* - P)^3$ for every exponentially localized
operator $P$ and every vortex center $\xi \in \mathbb{R}^2$. -/
theorem mem_traceClass_laughlinConj_sub_cube {d : ℕ} {P : LatticeL2 d →L[ℂ] LatticeL2 d}
    {C β : ℝ} (hC : 0 < C) (hβ : β ∈ Set.Ioc (0 : ℝ) 1)
    (hP : ∀ x y : ℤ × ℤ, ‖opBlock P x y‖ ≤ C * Real.exp (-2 * β * l1Dist x y))
    (ξ : ℝ × ℝ) :
    ((laughlinUnitaryAt d ξ).conjStarAlgEquiv P - P) ^ 3 ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        (LatticeL2 d) (LatticeL2 d)).finiteSubmodule := by
  have hβ0 : 0 < β := hβ.1; have hβ1 : β ≤ 1 := hβ.2
  set D := (laughlinUnitaryAt d ξ).conjStarAlgEquiv P - P
  let finv : ℤ × ℤ → ℂ := fun y ↦ ((Real.sqrt (1 + (l1Norm y : ℝ)))⁻¹ : ℂ)
  have hfinv_le (y : ℤ × ℤ) : ‖finv y‖ ≤ 1 := by
    have h1 : (1 : ℝ) ≤ Real.sqrt (1 + (l1Norm y : ℝ)) := by
      conv_lhs => rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) (l1Norm y)])
    dsimp only [finv]; rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact inv_le_one_of_one_le₀ h1
  let X : LatticeL2 d →L[ℂ] LatticeL2 d := D * mulOp d finv zero_le_one hfinv_le
  have hsq_exp {t : ℝ} : (Real.exp (-(β / 2) * t)) ^ 2 = Real.exp (-β * t) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hX_hs : X.IsHilbertSchmidt := by
    refine isHilbertSchmidt_of_summable_opBlock_sq X ?_
    set KX := 6 * C * (1 + |ξ.1| + |ξ.2|) * (1 + β⁻¹) * (1 + (β / 2)⁻¹)
    have hprod : Summable fun p : (ℤ × ℤ) × (ℤ × ℤ) ↦
        KX ^ 2 * (((1 + (l1Norm p.2 : ℝ)) ^ 3)⁻¹ * Real.exp (-β * l1Dist p.2 p.1)) := by
      simpa only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap] using
        ((summable_invCube_mul_exp hβ0).mul_left (KX ^ 2)).prod_symm
    refine .of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun ⟨x, y⟩ ↦ ?_) hprod
    rw [show X = D * mulOp d finv zero_le_one hfinv_le from rfl, opBlock_mul_mulOp, norm_smul]
    have hr : 0 < 1 + (l1Norm y : ℝ) := by positivity
    have hmul : ‖finv y‖ * ‖opBlock D x y‖ ≤
        KX * ((Real.sqrt (1 + (l1Norm y : ℝ)))⁻¹ * (1 + (l1Norm y : ℝ))⁻¹) *
          Real.exp (-(β / 2) * l1Dist y x) := by
      dsimp only [finv]
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), l1Dist_comm y x]
      exact (mul_le_mul_of_nonneg_left (norm_opBlock_conjSub_le_right hC hβ0 hP ξ x y)
        (inv_nonneg.2 (Real.sqrt_nonneg _))).trans_eq (by dsimp [KX]; ring)
    refine (pow_le_pow_left₀ (by positivity) hmul 2).trans_eq ?_
    simp_rw [mul_pow, inv_pow, Real.sq_sqrt hr.le, hsq_exp]; field_simp [hr.ne']
  obtain ⟨KY, hKY0, hD2⟩ := norm_opBlock_conjSub_sq_le hC hβ hP ξ
  let K_Y : ℤ × ℤ → ℤ × ℤ → FiberSpace d →L[ℂ] FiberSpace d := fun y z ↦
    ((Real.sqrt (1 + (l1Norm y : ℝ)) : ℝ) : ℂ) • opBlock (D * D) y z
  have hKY_le (y z : ℤ × ℤ) : ‖K_Y y z‖ ≤
      KY * (Real.sqrt (1 + (l1Norm y : ℝ)) * ((1 + (l1Norm y : ℝ)) ^ 2)⁻¹) *
        Real.exp (-(β / 2) * l1Dist y z) := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (hD2 y z) (Real.sqrt_nonneg _)).trans_eq (by ring)
  have hKY_exp (y z : ℤ × ℤ) : ‖K_Y y z‖ ≤ KY * Real.exp (-(β / 2) * l1Dist y z) := by
    have hr : 1 ≤ 1 + (l1Norm y : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (l1Norm y)]
    have hrt : Real.sqrt (1 + (l1Norm y : ℝ)) ≤ 1 + (l1Norm y : ℝ) := by
      nlinarith [Real.sq_sqrt (by linarith : 0 ≤ 1 + (l1Norm y : ℝ)),
        Real.sqrt_nonneg (1 + (l1Norm y : ℝ))]
    have hcoeff : Real.sqrt (1 + (l1Norm y : ℝ)) * ((1 + (l1Norm y : ℝ)) ^ 2)⁻¹ ≤ 1 :=
      ((mul_le_mul_of_nonneg_right hrt (by positivity)).trans_eq (by
        field_simp [(by linarith : (0 : ℝ) < 1 + (l1Norm y : ℝ)).ne'])).trans
        (inv_le_one_of_one_le₀ hr)
    exact (hKY_le y z).trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hKY0 hcoeff)
      (Real.exp_pos _).le)
  have htsum_exp (a : ℤ × ℤ) (g : ℤ × ℤ → FiberSpace d →L[ℂ] FiberSpace d)
      (hg : ∀ b, ‖g b‖ ≤ KY * Real.exp (-(β / 2) * l1Dist a b)) :
      Summable (fun b ↦ ‖g b‖) ∧ ∑' b, ‖g b‖ ≤ KY * (4 / (β / 4) ^ 2) := by
    have hs_e := (summable_exp_neg_l1Dist (by positivity : 0 < β / 2) a).mul_left KY
    have hs := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hg hs_e
    have hbd : (∑' b : ℤ × ℤ, Real.exp (-(β / 2) * l1Dist a b)) ≤ 4 / (β / 4) ^ 2 := by
      simpa only [show β / 2 / 2 = β / 4 by ring] using
        tsum_exp_neg_l1Dist_le (β := β / 2) (by positivity) (by linarith) a
    exact ⟨hs, (hs.tsum_le_tsum hg hs_e).trans
      ((tsum_mul_left (f := fun b ↦ Real.exp (-(β / 2) * l1Dist a b))).trans_le
        (mul_le_mul_of_nonneg_left hbd hKY0))⟩
  let Y : LatticeL2 d →L[ℂ] LatticeL2 d := mkOfBlockKernel K_Y (by positivity) (by positivity)
    (fun y ↦ htsum_exp y (K_Y y) (hKY_exp y))
    (fun z ↦ htsum_exp z (fun y ↦ K_Y y z) fun y ↦ by simpa [l1Dist_comm] using hKY_exp y z)
  have hY_hs : Y.IsHilbertSchmidt := by
    refine isHilbertSchmidt_of_summable_opBlock_sq Y ?_
    refine .of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun ⟨y, z⟩ ↦ ?_)
      ((summable_invCube_mul_exp hβ0).mul_left (KY ^ 2))
    rw [opBlock_mkOfBlockKernel]
    have hr : 0 < 1 + (l1Norm y : ℝ) := by positivity
    refine (pow_le_pow_left₀ (norm_nonneg _) (hKY_le y z) 2).trans_eq ?_
    simp_rw [mul_pow, inv_pow, Real.sq_sqrt hr.le, hsq_exp]; field_simp [hr.ne']
  have hfac : D ^ 3 = X ∘L Y := by
    rw [← ContinuousLinearMap.mul_def]
    refine ext_opBlock fun x z ↦ ContinuousLinearMap.ext fun v ↦ ?_
    have hL := hasSum_opBlock_comp_apply D (D * D) x z v
    have hR := hasSum_opBlock_comp_apply X Y x z v
    rw [show D ^ 3 = D * (D * D) by rw [pow_succ', pow_two]]
    refine hL.unique (hR.congr_fun fun y ↦ ?_)
    rw [show X = D * mulOp d finv zero_le_one hfinv_le from rfl, opBlock_mul_mulOp,
      opBlock_mkOfBlockKernel]
    simp only [K_Y, finv, smul_apply, map_smul, smul_smul]
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (Real.sqrt_pos.2 (by positivity)).ne', Complex.ofReal_one, one_smul]
  rw [hfac]; exact hX_hs.comp_mem_traceClass hY_hs

/-! ### 2. Compact Perturbation and Constant Fredholm Index -/

private lemma isCompactOperator_laughlinUnitaryAt_sub_zero (d : ℕ) (ξ : ℝ × ℝ) :
    IsCompactOperator ((laughlinUnitaryAt d ξ : LatticeL2 d →L[ℂ] LatticeL2 d) -
      (laughlinUnitary d : LatticeL2 d →L[ℂ] LatticeL2 d)) := by
  let Uξ : LatticeL2 d →L[ℂ] LatticeL2 d := laughlinUnitaryAt d ξ
  let U0 : LatticeL2 d →L[ℂ] LatticeL2 d := laughlinUnitary d
  let K : ℕ → LatticeL2 d →L[ℂ] LatticeL2 d := fun R ↦ (Uξ - U0) * indOp d (l1Ball 0 (R : ℝ))
  have hUξ : ‖Uξ‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun u ↦ by
    change ‖laughlinUnitaryAt d ξ u‖ ≤ 1 * ‖u‖; rw [(laughlinUnitaryAt d ξ).norm_map u, one_mul]
  have hU0 : ‖U0‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun u ↦ by
    change ‖laughlinUnitary d u‖ ≤ 1 * ‖u‖; rw [(laughlinUnitary d).norm_map u, one_mul]
  have hK_comp (R : ℕ) : IsCompactOperator (K R) := by
    have htc : K R ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        (LatticeL2 d) (LatticeL2 d)).finiteSubmodule := by
      refine mem_traceClass_of_opBlock_le_exp (K R) zero_lt_one (K := 2 * Real.exp (2 * (R : ℝ)))
        fun x y ↦ ?_
      rw [show K R = (Uξ - U0) * indOp d (l1Ball 0 (R : ℝ)) from rfl, opBlock_mul_indOp, norm_smul]
      by_cases hxy : x = y
      · subst hxy; by_cases hy : x ∈ l1Ball 0 (R : ℝ)
        · have hyR : (l1Norm x : ℝ) ≤ R := by simpa [l1Ball_def, l1Dist_def] using hy
          have hop : ‖opBlock (Uξ - U0) x x‖ ≤ 2 := by
            rw [opBlock_sub]; exact (norm_sub_le _ _).trans (by
              linarith [norm_opBlock_le Uξ x x, norm_opBlock_le U0 x x])
          have hexp : 1 ≤ Real.exp (2 * (R : ℝ)) *
              Real.exp (-1 * (l1Norm x : ℝ) - 1 * (l1Norm x : ℝ)) := by
            rw [← Real.exp_add, Real.one_le_exp_iff]; linarith
          rw [Set.indicator_of_mem hy, Pi.one_apply, norm_one, one_mul]; linarith
        · rw [Set.indicator_of_notMem hy, norm_zero, zero_mul]; positivity
      · have hzero : opBlock (Uξ - U0) x y = 0 := by
          rw [opBlock_sub,
            show Uξ = (laughlinUnitaryAt d ξ : LatticeL2 d →L[ℂ] LatticeL2 d) from rfl,
            show U0 = (laughlinUnitary d : LatticeL2 d →L[ℂ] LatticeL2 d) from rfl,
            laughlinUnitary_def, laughlinUnitaryAt_coe, laughlinUnitaryAt_coe,
            opBlock_mulOp_of_ne _ _ _ hxy, opBlock_mulOp_of_ne _ _ _ hxy, sub_self]
        rw [hzero, norm_zero, mul_zero]; positivity
    rw [TauCeti.OperatorGauge.mem_finiteSubmodule, TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass] at htc
    exact ContinuousLinearMap.isCompactOperator_of_nuclearENorm_ne_top htc.ne
  have hK_tend : Tendsto K atTop (𝓝 (Uξ - U0)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_le (R : ℕ) : ‖K R - (Uξ - U0)‖ ≤ 6 * (1 + |ξ.1| + |ξ.2|) / ((R : ℝ) + 1) := by
      rw [norm_sub_rev]
      let g : ℤ × ℤ → ℂ := fun x ↦
        (l1Ball 0 (R : ℝ))ᶜ.indicator (1 : ℤ × ℤ → ℂ) x * (laughlinPhase ξ x - laughlinPhase 0 x)
      have hg_le (x : ℤ × ℤ) : ‖g x‖ ≤ 6 * (1 + |ξ.1| + |ξ.2|) / ((R : ℝ) + 1) := by
        by_cases hx : x ∈ l1Ball 0 (R : ℝ)
        · have hx0 : g x = 0 := by
            simp only [g, Set.indicator_of_notMem (Set.notMem_compl_iff.2 hx), zero_mul]
          rw [hx0, norm_zero]; positivity
        · have hxR : (R : ℝ) < (l1Norm x : ℝ) := by
            simpa [l1Ball_def, l1Dist_def, not_le] using hx
          simp only [g, Set.indicator_of_mem (Set.mem_compl hx), Pi.one_apply, one_mul]
          exact (norm_laughlinPhase_sub_zero_le ξ x).trans (div_le_div_of_nonneg_left
            (by positivity [abs_nonneg ξ.1, abs_nonneg ξ.2]) (by positivity) (by linarith))
      have heq : (Uξ - U0) - K R = mulOp d g (by positivity) hg_le := by
        refine ContinuousLinearMap.ext fun u ↦ lp.ext (funext fun x ↦ ?_)
        simp only [K, Uξ, U0, sub_apply, mul_apply_eq_comp, lp.coeFn_sub, Pi.sub_apply,
          mulOp_apply, g]
        by_cases hx : x ∈ l1Ball 0 (R : ℝ) <;> simp [hx, sub_smul]
      rw [heq]; exact norm_mulOp_le d g (by positivity) hg_le
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hnorm_le (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  exact isCompactOperator_of_tendsto hK_tend (Eventually.of_forall hK_comp)

/-- Constancy of $\mathrm{Tr}((U_\xi P U_\xi^* - P)^3) = \mathrm{ind}(P U_0 P)$ in $\xi \in
\mathbb{R}^2$. -/
theorem operatorTrace_laughlinConj_sub_cube_eq_index {d : ℕ} {P : LatticeL2 d →L[ℂ] LatticeL2 d}
    (hP_proj : IsStarProjection P) {C β : ℝ} (hC : 0 < C) (hβ : β ∈ Set.Ioc (0 : ℝ) 1)
    (hP : ∀ x y : ℤ × ℤ, ‖opBlock P x y‖ ≤ C * Real.exp (-2 * β * l1Dist x y))
    (ξ : ℝ × ℝ) :
    (((laughlinUnitaryAt d ξ).conjStarAlgEquiv P - P) ^ 3).operatorTrace =
      ((ContinuousLinearMap.projConjMap P (laughlinUnitary d)).index : ℂ) := by
  have htr0 := mem_traceClass_laughlinConj_sub_cube hC hβ hP 0
  have htrξ := mem_traceClass_laughlinConj_sub_cube hC hβ hP ξ
  have hfred0 := hP_proj.isFredholm_projConjMap (laughlinUnitary d) (m := 1) htr0
  let V := LinearMap.range (P : LatticeL2 d →ₗ[ℂ] LatticeL2 d)
  let Udiff : LatticeL2 d →L[ℂ] LatticeL2 d :=
    (laughlinUnitaryAt d ξ : LatticeL2 d →L[ℂ] LatticeL2 d) -
      (laughlinUnitary d : LatticeL2 d →L[ℂ] LatticeL2 d)
  let Kconj : V →L[ℂ] V := (P.comp (Udiff.comp V.subtypeL)).codRestrict V
    fun x ↦ ⟨Udiff x.1, rfl⟩
  have hKconj_comp : IsCompactOperator Kconj :=
    (((isCompactOperator_laughlinUnitaryAt_sub_zero d ξ).comp_clm V.subtypeL).clm_comp
      P).codRestrict (V := V) (fun x ↦ ⟨Udiff x.1, rfl⟩) hP_proj.isClosed_range
  have hdiff_eq : ContinuousLinearMap.projConjMap P (laughlinUnitaryAt d ξ) =
      ContinuousLinearMap.projConjMap P (laughlinUnitary d) + Kconj := by
    refine ContinuousLinearMap.ext fun x ↦ Subtype.ext ?_
    have hK_val : (Kconj x : LatticeL2 d) = P (Udiff x.1) := rfl
    rw [add_apply, Submodule.coe_add, coe_projConjMap_apply, coe_projConjMap_apply, hK_val,
      ← map_add]; congr 1; simp [Udiff, sub_apply]
  have hV_complete : CompleteSpace V := hP_proj.isClosed_range.completeSpace_coe
  have hidx_eq : (ContinuousLinearMap.projConjMap P (laughlinUnitaryAt d ξ)).index =
      (ContinuousLinearMap.projConjMap P (laughlinUnitary d)).index := by
    rw [hdiff_eq]; exact ContinuousLinearMap.index_add_of_isCompactOperator hfred0 hKconj_comp
  rw [← hidx_eq]
  exact (hP_proj.index_projConjMap_eq_operatorTrace_pow_odd (laughlinUnitaryAt d ξ)
    (m := 1) htrξ).symm

/-! ### 3. Triple-Site Trace Expansion and Switch Area Kernel -/

/-- Discrete area kernel associated to the double switch commutator
$P [[P, \Lambda_1(\cdot - n_1)], [P, \Lambda_2(\cdot - n_2)]]$. -/
def switchAreaFactor (n x y z : ℤ × ℤ) : ℂ :=
  ((if n.1 ≤ z.1 then (1 : ℂ) else 0) - (if n.1 ≤ y.1 then 1 else 0)) *
      ((if n.2 ≤ x.2 then 1 else 0) - (if n.2 ≤ z.2 then 1 else 0)) -
    ((if n.2 ≤ z.2 then 1 else 0) - (if n.2 ≤ y.2 then 1 else 0)) *
      ((if n.1 ≤ x.1 then 1 else 0) - (if n.1 ≤ z.1 then 1 else 0))

theorem switchAreaFactor_def (n x y z : ℤ × ℤ) :
    switchAreaFactor n x y z =
      ((if n.1 ≤ z.1 then (1 : ℂ) else 0) - (if n.1 ≤ y.1 then 1 else 0)) *
          ((if n.2 ≤ x.2 then 1 else 0) - (if n.2 ≤ z.2 then 1 else 0)) -
        ((if n.2 ≤ z.2 then 1 else 0) - (if n.2 ≤ y.2 then 1 else 0)) *
          ((if n.1 ≤ x.1 then 1 else 0) - (if n.1 ≤ z.1 then 1 else 0)) := by rfl

private lemma norm_fiberTrace_sum_le (d : ℕ) (M : FiberSpace d →L[ℂ] FiberSpace d) :
    ‖∑ j : Fin d, ⟪EuclideanSpace.basisFun (Fin d) ℂ j,
        M (EuclideanSpace.basisFun (Fin d) ℂ j)⟫_ℂ‖ ≤ (d : ℝ) * ‖M‖ := by
  calc ‖∑ j : Fin d, ⟪EuclideanSpace.basisFun (Fin d) ℂ j,
          M (EuclideanSpace.basisFun (Fin d) ℂ j)⟫_ℂ‖
      ≤ ∑ j : Fin d, ‖⟪EuclideanSpace.basisFun (Fin d) ℂ j,
          M (EuclideanSpace.basisFun (Fin d) ℂ j)⟫_ℂ‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin d, ‖M‖ := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hb : ‖EuclideanSpace.basisFun (Fin d) ℂ j‖ = 1 :=
          (EuclideanSpace.basisFun (Fin d) ℂ).orthonormal.1 j
        exact (norm_inner_le_norm _ _).trans
          (by rw [hb, one_mul]; exact (M.le_opNorm _).trans_eq (by rw [hb, mul_one]))
    _ = (d : ℝ) * ‖M‖ := by simp [Finset.sum_const, nsmul_eq_mul]

private def fiberTraceCLM (d : ℕ) : (FiberSpace d →L[ℂ] FiberSpace d) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ ∑ j : Fin d, ⟪EuclideanSpace.basisFun (Fin d) ℂ j,
        M (EuclideanSpace.basisFun (Fin d) ℂ j)⟫_ℂ
      map_add' := fun _ _ ↦ by simp only [add_apply, inner_add_right, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [smul_apply, inner_smul_right, RingHom.id_apply, smul_eq_mul, Finset.mul_sum] }
    (d : ℝ) (norm_fiberTrace_sum_le d)

private lemma fiberTraceCLM_apply (d : ℕ) (M : FiberSpace d →L[ℂ] FiberSpace d) :
    fiberTraceCLM d M =
      ∑ j : Fin d, ⟪EuclideanSpace.basisFun (Fin d) ℂ j,
        M (EuclideanSpace.basisFun (Fin d) ℂ j)⟫_ℂ := rfl

theorem norm_fiberTrace_triple_le {d : ℕ} (M₀ M₁ M₂ : FiberSpace d →L[ℂ] FiberSpace d) :
    ‖∑ j : Fin d, ⟪EuclideanSpace.basisFun (Fin d) ℂ j,
        (M₀ * M₁ * M₂) (EuclideanSpace.basisFun (Fin d) ℂ j)⟫_ℂ‖ ≤
      (d : ℝ) * (‖M₀‖ * ‖M₁‖ * ‖M₂‖) := by
  have hnorm_op : ‖M₀ * M₁ * M₂‖ ≤ ‖M₀‖ * ‖M₁‖ * ‖M₂‖ :=
    (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right (opNorm_comp_le _ _) (norm_nonneg _))
  exact (norm_fiberTrace_sum_le d _).trans (mul_le_mul_of_nonneg_left hnorm_op (Nat.cast_nonneg d))

private lemma norm_fiberTraceCLM_triple_le {d : ℕ}
    (M₀ M₁ M₂ : FiberSpace d →L[ℂ] FiberSpace d) :
    ‖fiberTraceCLM d (M₀ * M₁ * M₂)‖ ≤ (d : ℝ) * (‖M₀‖ * ‖M₁‖ * ‖M₂‖) :=
  norm_fiberTrace_triple_le M₀ M₁ M₂

private lemma operatorTrace_mul_three_eq_tsum {d : ℕ}
    (A B C : LatticeL2 d →L[ℂ] LatticeL2 d)
    (hABC_tc : A * B * C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (LatticeL2 d) (LatticeL2 d)).finiteSubmodule)
    (hsum : Summable fun t : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) ↦
      ‖opBlock A t.1 t.2.1‖ * ‖opBlock B t.2.1 t.2.2‖ * ‖opBlock C t.2.2 t.1‖) :
    (A * B * C).operatorTrace =
      ∑' t : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ),
        fiberTraceCLM d (opBlock A t.1 t.2.1 * opBlock B t.2.1 t.2.2 * opBlock C t.2.2 t.1) := by
  have htr := (ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass
    hABC_tc (latticeBasis d)).symm
  have hinner_sum : Summable fun p : (ℤ × ℤ) × Fin d ↦
      ⟪latticeBasis d p, (A * B * C) (latticeBasis d p)⟫_ℂ :=
    (ContinuousLinearMap.summable_norm_inner_apply_of_mem_traceClass
      hABC_tc (latticeBasis d)).of_norm
  have hdiag (x : ℤ × ℤ) (j : Fin d) :
      ⟪latticeBasis d (x, j), (A * B * C) (latticeBasis d (x, j))⟫_ℂ =
        ⟪EuclideanSpace.basisFun (Fin d) ℂ j,
          opBlock (A * B * C) x x (EuclideanSpace.basisFun (Fin d) ℂ j)⟫_ℂ := by
    rw [latticeBasis_apply, lp.inner_eq_tsum, tsum_eq_single x]
    · simp only [lp.single_apply_self, ← opBlock_apply]
    · intro y hy
      rw [lp.single_apply_ne (E := fun _ : ℤ × ℤ ↦ FiberSpace d) 2 x _ hy, inner_zero_left]
  have hrow_norm := ((summable_prod_of_nonneg (f := fun t : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) ↦
    ‖opBlock A t.1 t.2.1‖ * ‖opBlock B t.2.1 t.2.2‖ * ‖opBlock C t.2.2 t.1‖)
    (fun _ ↦ by positivity)).1 hsum).1
  have hq_norm_bound (x : ℤ × ℤ) (v : FiberSpace d) (q : (ℤ × ℤ) × (ℤ × ℤ)) :
      ‖(opBlock A x q.1 * opBlock B q.1 q.2 * opBlock C q.2 x) v‖ ≤
        (‖opBlock A x q.1‖ * ‖opBlock B q.1 q.2‖ * ‖opBlock C q.2 x‖) * ‖v‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      ((opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right (opNorm_comp_le _ _)
        (norm_nonneg _))) (norm_nonneg _))
  have hx_vec (x : ℤ × ℤ) (v : FiberSpace d) : Summable fun q : (ℤ × ℤ) × (ℤ × ℤ) ↦
      (opBlock A x q.1 * opBlock B q.1 q.2 * opBlock C q.2 x) v :=
    .of_norm (.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hq_norm_bound x v)
      ((hrow_norm x).mul_right ‖v‖))
  have hx_expand (x : ℤ × ℤ) (v : FiberSpace d) :
      opBlock (A * B * C) x x v = ∑' q : (ℤ × ℤ) × (ℤ × ℤ),
        (opBlock A x q.1 * opBlock B q.1 q.2 * opBlock C q.2 x) v := by
    have h_inner := fun y ↦ (((summable_prod_of_nonneg (f := fun q : (ℤ × ℤ) × (ℤ × ℤ) ↦
      ‖(opBlock A x q.1 * opBlock B q.1 q.2 * opBlock C q.2 x) v‖)
      (fun _ ↦ norm_nonneg _)).1 (hx_vec x v).norm).1 y).of_norm
    rw [(hx_vec x v).tsum_prod' h_inner, mul_assoc,
      ← (hasSum_opBlock_comp_apply A (B * C) x x v).tsum_eq]
    refine tsum_congr fun y ↦ ?_
    have hBC := hasSum_opBlock_comp_apply B C y x v
    rw [← hBC.tsum_eq, (opBlock A x y).map_tsum hBC.summable]; rfl
  have hx_fiber (x : ℤ × ℤ) :
      (∑ j : Fin d, ⟪latticeBasis d (x, j), (A * B * C) (latticeBasis d (x, j))⟫_ℂ) =
        ∑' q : (ℤ × ℤ) × (ℤ × ℤ),
          fiberTraceCLM d (opBlock A x q.1 * opBlock B q.1 q.2 * opBlock C q.2 x) := by
    have hj_sum (j : Fin d) : Summable fun q : (ℤ × ℤ) × (ℤ × ℤ) ↦
        ⟪EuclideanSpace.basisFun (Fin d) ℂ j,
          (opBlock A x q.1 * opBlock B q.1 q.2 * opBlock C q.2 x)
            (EuclideanSpace.basisFun (Fin d) ℂ j)⟫_ℂ := by
      refine .of_norm (.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun q ↦ ?_) (hrow_norm x))
      have hb : ‖EuclideanSpace.basisFun (Fin d) ℂ j‖ = 1 :=
        (EuclideanSpace.basisFun (Fin d) ℂ).orthonormal.1 j
      exact (norm_inner_le_norm _ _).trans (by
        rw [hb, one_mul]; exact (hq_norm_bound x _ q).trans_eq (by rw [hb, mul_one]))
    have h_eq : (∑ j : Fin d, ⟪latticeBasis d (x, j), (A * B * C) (latticeBasis d (x, j))⟫_ℂ) =
        ∑ j ∈ Finset.univ, ∑' q : (ℤ × ℤ) × (ℤ × ℤ),
          ⟪EuclideanSpace.basisFun (Fin d) ℂ j,
            (opBlock A x q.1 * opBlock B q.1 q.2 * opBlock C q.2 x)
              (EuclideanSpace.basisFun (Fin d) ℂ j)⟫_ℂ :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [hdiag x j, hx_expand x (EuclideanSpace.basisFun (Fin d) ℂ j)]
        exact (innerSL ℂ (EuclideanSpace.basisFun (Fin d) ℂ j)).map_tsum (hx_vec x _)
    rw [h_eq, ← Summable.tsum_finsetSum (fun j _ ↦ hj_sum j)]; rfl
  have hf_norm : Summable fun t : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) ↦
      ‖fiberTraceCLM d (opBlock A t.1 t.2.1 * opBlock B t.2.1 t.2.2 * opBlock C t.2.2 t.1)‖ :=
    .of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun t ↦ norm_fiberTraceCLM_triple_le _ _ _) (hsum.mul_left (d : ℝ))
  have hf_row := fun x ↦ (((summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).1 hf_norm).1 x).of_norm
  rw [htr, hinner_sum.tsum_prod' (fun _ ↦ Summable.of_finite)]
  have houter : (∑' x : ℤ × ℤ, ∑' j : Fin d,
      ⟪latticeBasis d (x, j), (A * B * C) (latticeBasis d (x, j))⟫_ℂ) =
      ∑' x : ℤ × ℤ, ∑' q : (ℤ × ℤ) × (ℤ × ℤ),
        fiberTraceCLM d (opBlock A x q.1 * opBlock B q.1 q.2 * opBlock C q.2 x) :=
    tsum_congr fun x ↦ by rw [tsum_fintype, hx_fiber x]
  rw [houter, ← hf_norm.of_norm.tsum_prod' hf_row]

theorem summable_invCube_mul_exp_triple {β : ℝ} (hβ : 0 < β) :
    Summable fun t : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) ↦
      ((1 + (l1Norm t.1 : ℝ)) ^ 3)⁻¹ *
        Real.exp (-β * l1Dist t.1 t.2.1) * Real.exp (-β * l1Dist t.2.2 t.1) :=
  (summable_weight_mul_exp_triple hβ summable_inv_one_add_l1Norm_cube).congr fun _ ↦ by ring

private lemma norm_poly_mul_opBlock_triple_le {d : ℕ} {P : LatticeL2 d →L[ℂ] LatticeL2 d}
    {C a : ℝ} (hC : 0 < C) (ha : 0 < a)
    (hP : ∀ x y : ℤ × ℤ, ‖opBlock P x y‖ ≤ C * Real.exp (-2 * a * l1Dist x y))
    (x y z : ℤ × ℤ) :
    (1 + l1Dist x y) ^ 2 * (1 + l1Dist y z) * (1 + l1Dist z x) *
        (‖opBlock P x y‖ * ‖opBlock P y z‖ * ‖opBlock P z x‖) ≤
      C ^ 3 * (1 + (a / 2)⁻¹) ^ 2 * (1 + (2 * a)⁻¹) * (1 + a⁻¹) *
        Real.exp (-a * l1Dist x y) * Real.exp (-a * l1Dist z x) := by
  have h1 : (1 + l1Dist x y) ^ 2 * Real.exp (-2 * a * l1Dist x y) ≤
      (1 + (a / 2)⁻¹) ^ 2 * Real.exp (-a * l1Dist x y) := by
    rw [show -2 * a * l1Dist x y = -2 * ((2 : ℕ) : ℝ) * (a / 2) * l1Dist x y by push_cast; ring,
      show -a * l1Dist x y = -((2 : ℕ) : ℝ) * (a / 2) * l1Dist x y by push_cast; ring]
    exact one_add_pow_mul_exp_two_le (by positivity) (l1Dist_nonneg x y) 2
  have h2 : (1 + l1Dist y z) * Real.exp (-2 * a * l1Dist y z) ≤ 1 + (2 * a)⁻¹ := by
    simpa [pow_one, neg_mul] using
      one_add_pow_mul_exp_le (by positivity : 0 < 2 * a) (l1Dist_nonneg y z) 1
  have h3 := one_add_mul_exp_two_le ha (l1Dist_nonneg z x)
  have := l1Dist_nonneg x y; have := l1Dist_nonneg y z; have := l1Dist_nonneg z x
  have hblk : ‖opBlock P x y‖ * ‖opBlock P y z‖ * ‖opBlock P z x‖ ≤
      C ^ 3 * Real.exp (-2 * a * l1Dist x y) * Real.exp (-2 * a * l1Dist y z) *
        Real.exp (-2 * a * l1Dist z x) :=
    (mul_le_mul (mul_le_mul (hP x y) (hP y z) (norm_nonneg _) (by positivity))
      (hP z x) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hmul : (1 + l1Dist x y) ^ 2 * Real.exp (-2 * a * l1Dist x y) *
      ((1 + l1Dist y z) * Real.exp (-2 * a * l1Dist y z)) *
      ((1 + l1Dist z x) * Real.exp (-2 * a * l1Dist z x)) ≤
      ((1 + (a / 2)⁻¹) ^ 2 * Real.exp (-a * l1Dist x y)) * (1 + (2 * a)⁻¹) *
        ((1 + a⁻¹) * Real.exp (-a * l1Dist z x)) :=
    mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 (by positivity) (by positivity)
  calc (1 + l1Dist x y) ^ 2 * (1 + l1Dist y z) * (1 + l1Dist z x) *
        (‖opBlock P x y‖ * ‖opBlock P y z‖ * ‖opBlock P z x‖)
      ≤ (1 + l1Dist x y) ^ 2 * (1 + l1Dist y z) * (1 + l1Dist z x) *
          (C ^ 3 * Real.exp (-2 * a * l1Dist x y) * Real.exp (-2 * a * l1Dist y z) *
            Real.exp (-2 * a * l1Dist z x)) := mul_le_mul_of_nonneg_left hblk (by positivity)
    _ = C ^ 3 * ((1 + l1Dist x y) ^ 2 * Real.exp (-2 * a * l1Dist x y) *
          ((1 + l1Dist y z) * Real.exp (-2 * a * l1Dist y z)) *
          ((1 + l1Dist z x) * Real.exp (-2 * a * l1Dist z x))) := by ring
    _ ≤ C ^ 3 * (((1 + (a / 2)⁻¹) ^ 2 * Real.exp (-a * l1Dist x y)) * (1 + (2 * a)⁻¹) *
          ((1 + a⁻¹) * Real.exp (-a * l1Dist z x))) :=
        mul_le_mul_of_nonneg_left hmul (by positivity)
    _ = _ := by ring

theorem norm_poly_mul_fiberTrace_le {d : ℕ} {P : LatticeL2 d →L[ℂ] LatticeL2 d}
    {C β : ℝ} (hC : 0 < C) (hβ0 : 0 < β)
    (hP : ∀ x y : ℤ × ℤ, ‖opBlock P x y‖ ≤ C * Real.exp (-2 * β * l1Dist x y))
    (x y z : ℤ × ℤ) :
    (1 + l1Dist x y) ^ 2 * (1 + l1Dist y z) * (1 + l1Dist z x) *
        ‖∑ j : Fin d, ⟪EuclideanSpace.basisFun (Fin d) ℂ j,
          (opBlock P x y * opBlock P y z * opBlock P z x)
            (EuclideanSpace.basisFun (Fin d) ℂ j)⟫_ℂ‖ ≤
      (d : ℝ) * (C ^ 3 * (1 + (β / 2)⁻¹) ^ 2 * (1 + (2 * β)⁻¹) * (1 + β⁻¹)) *
        (Real.exp (-β * l1Dist x y) * Real.exp (-β * l1Dist z x)) := by
  have := l1Dist_nonneg x y; have := l1Dist_nonneg y z; have := l1Dist_nonneg z x
  calc (1 + l1Dist x y) ^ 2 * (1 + l1Dist y z) * (1 + l1Dist z x) *
        ‖∑ j : Fin d, ⟪EuclideanSpace.basisFun (Fin d) ℂ j,
          (opBlock P x y * opBlock P y z * opBlock P z x)
            (EuclideanSpace.basisFun (Fin d) ℂ j)⟫_ℂ‖
      ≤ (1 + l1Dist x y) ^ 2 * (1 + l1Dist y z) * (1 + l1Dist z x) *
          ((d : ℝ) * (‖opBlock P x y‖ * ‖opBlock P y z‖ * ‖opBlock P z x‖)) :=
        mul_le_mul_of_nonneg_left (norm_fiberTrace_triple_le _ _ _) (by positivity)
    _ = (d : ℝ) * ((1 + l1Dist x y) ^ 2 * (1 + l1Dist y z) * (1 + l1Dist z x) *
          (‖opBlock P x y‖ * ‖opBlock P y z‖ * ‖opBlock P z x‖)) := by ring
    _ ≤ (d : ℝ) * (C ^ 3 * (1 + (β / 2)⁻¹) ^ 2 * (1 + (2 * β)⁻¹) * (1 + β⁻¹) *
          Real.exp (-β * l1Dist x y) * Real.exp (-β * l1Dist z x)) :=
        mul_le_mul_of_nonneg_left (norm_poly_mul_opBlock_triple_le hC hβ0 hP x y z)
          (Nat.cast_nonneg d)
    _ = _ := by ring

private lemma norm_crescentFactor_mul_opBlock_triple_le {d : ℕ}
    {P : LatticeL2 d →L[ℂ] LatticeL2 d} {C β : ℝ} (hC : 0 < C) (hβ0 : 0 < β)
    (hP : ∀ x y : ℤ × ℤ, ‖opBlock P x y‖ ≤ C * Real.exp (-2 * β * l1Dist x y))
    (ξ : ℝ × ℝ) (x y z : ℤ × ℤ) :
    ‖crescentFactor ξ x y z‖ * (‖opBlock P x y‖ * ‖opBlock P y z‖ * ‖opBlock P z x‖) ≤
      (216 * C ^ 3 * (1 + (β / 2)⁻¹) ^ 2 * (1 + (2 * β)⁻¹) * (1 + β⁻¹) *
          (1 + |ξ.1| + |ξ.2|) ^ 3) *
        ((1 + (l1Norm x : ℝ)) ^ 3)⁻¹ *
          Real.exp (-β * l1Dist x y) * Real.exp (-β * l1Dist z x) := by
  have hinv : ((1 + |(x.1 : ℝ) - ξ.1| + |(x.2 : ℝ) - ξ.2|) ^ 3)⁻¹ ≤
      (1 + |ξ.1| + |ξ.2|) ^ 3 * ((1 + (l1Norm x : ℝ)) ^ 3)⁻¹ := by
    rw [← inv_pow, ← inv_pow, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 3
    rw [le_mul_inv_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
    exact (one_add_l1Norm_le_mul_shift ξ x).trans_eq (mul_comm _ _)
  have := l1Dist_nonneg x y; have := l1Dist_nonneg y z; have := l1Dist_nonneg z x
  have hc' : ‖crescentFactor ξ x y z‖ ≤
      216 * (1 + l1Dist x y) ^ 2 * (1 + l1Dist y z) * (1 + l1Dist z x) *
        ((1 + |ξ.1| + |ξ.2|) ^ 3 * ((1 + (l1Norm x : ℝ)) ^ 3)⁻¹) :=
    ((norm_crescentFactor_le ξ x y z).trans_eq (div_eq_mul_inv _ _)).trans
      (mul_le_mul_of_nonneg_left hinv (by positivity))
  have h1 := mul_le_mul_of_nonneg_right hc'
    (show 0 ≤ ‖opBlock P x y‖ * ‖opBlock P y z‖ * ‖opBlock P z x‖ by positivity)
  have h2 := mul_le_mul_of_nonneg_left (norm_poly_mul_opBlock_triple_le hC hβ0 hP x y z)
    (show 0 ≤ 216 * (1 + |ξ.1| + |ξ.2|) ^ 3 * ((1 + (l1Norm x : ℝ)) ^ 3)⁻¹ by positivity)
  calc ‖crescentFactor ξ x y z‖ * (‖opBlock P x y‖ * ‖opBlock P y z‖ * ‖opBlock P z x‖)
      ≤ 216 * (1 + |ξ.1| + |ξ.2|) ^ 3 * ((1 + (l1Norm x : ℝ)) ^ 3)⁻¹ *
          ((1 + l1Dist x y) ^ 2 * (1 + l1Dist y z) * (1 + l1Dist z x) *
            (‖opBlock P x y‖ * ‖opBlock P y z‖ * ‖opBlock P z x‖)) := h1.trans_eq (by ring)
    _ ≤ _ := h2.trans_eq (by ring)

/-- Triple-site trace expansion of $(U_\xi P U_\xi^* - P)^3$ in terms of the crescent factor. -/
theorem operatorTrace_laughlinConj_sub_cube_eq_tsum {d : ℕ}
    {P : LatticeL2 d →L[ℂ] LatticeL2 d} {C β : ℝ} (hC : 0 < C) (hβ : β ∈ Set.Ioc (0 : ℝ) 1)
    (hP : ∀ x y : ℤ × ℤ, ‖opBlock P x y‖ ≤ C * Real.exp (-2 * β * l1Dist x y))
    (ξ : ℝ × ℝ) :
    (((laughlinUnitaryAt d ξ).conjStarAlgEquiv P - P) ^ 3).operatorTrace =
      ∑' t : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ),
        crescentFactor ξ t.1 t.2.1 t.2.2 *
          ∑ j : Fin d, ⟪EuclideanSpace.basisFun (Fin d) ℂ j,
            (opBlock P t.1 t.2.1 * opBlock P t.2.1 t.2.2 * opBlock P t.2.2 t.1)
              (EuclideanSpace.basisFun (Fin d) ℂ j)⟫_ℂ := by
  set D := (laughlinUnitaryAt d ξ).conjStarAlgEquiv P - P
  have hD3 : D ^ 3 = D * D * D := by rw [pow_succ, pow_two, mul_assoc]
  have htc : D * D * D ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (LatticeL2 d) (LatticeL2 d)).finiteSubmodule := by
    rw [← hD3]; exact mem_traceClass_laughlinConj_sub_cube hC hβ hP ξ
  have hblock (x y z : ℤ × ℤ) :
      opBlock D x y * opBlock D y z * opBlock D z x =
        crescentFactor ξ x y z • (opBlock P x y * opBlock P y z * opBlock P z x) := by
    simp only [D, opBlock_laughlinConj_sub_self, smul_mul_assoc, mul_smul_comm, smul_smul,
      crescentFactor_def]; congr 1; ring
  have hsum : Summable fun t : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) ↦
      ‖opBlock D t.1 t.2.1‖ * ‖opBlock D t.2.1 t.2.2‖ * ‖opBlock D t.2.2 t.1‖ := by
    refine .of_nonneg_of_le (fun _ ↦ by positivity) (fun t ↦ ?_)
      ((summable_invCube_mul_exp_triple hβ.1).mul_left
        (216 * C ^ 3 * (1 + (β / 2)⁻¹) ^ 2 * (1 + (2 * β)⁻¹) * (1 + β⁻¹) *
          (1 + |ξ.1| + |ξ.2|) ^ 3))
    have hnorm : ‖opBlock D t.1 t.2.1‖ * ‖opBlock D t.2.1 t.2.2‖ * ‖opBlock D t.2.2 t.1‖ =
        ‖crescentFactor ξ t.1 t.2.1 t.2.2‖ *
          (‖opBlock P t.1 t.2.1‖ * ‖opBlock P t.2.1 t.2.2‖ * ‖opBlock P t.2.2 t.1‖) := by
      simp only [D, opBlock_laughlinConj_sub_self, norm_smul, crescentFactor_def, norm_mul]; ring
    rw [hnorm]
    exact (norm_crescentFactor_mul_opBlock_triple_le hC hβ.1 hP ξ t.1 t.2.1 t.2.2).trans_eq
      (by ring)
  rw [hD3, operatorTrace_mul_three_eq_tsum D D D htc hsum]
  refine tsum_congr fun t ↦ ?_
  change fiberTraceCLM d (opBlock D t.1 t.2.1 * opBlock D t.2.1 t.2.2 * opBlock D t.2.2 t.1) =
    crescentFactor ξ t.1 t.2.1 t.2.2 *
      fiberTraceCLM d (opBlock P t.1 t.2.1 * opBlock P t.2.1 t.2.2 * opBlock P t.2.2 t.1)
  rw [hblock t.1 t.2.1 t.2.2, map_smul, smul_eq_mul]

private lemma mem_traceClass_proj_switch_triples {d : ℕ} {P : LatticeL2 d →L[ℂ] LatticeL2 d}
    {C β : ℝ} (hC : 0 < C) (hβ : β ∈ Set.Ioc (0 : ℝ) 1)
    (hP : ∀ x y : ℤ × ℤ, ‖opBlock P x y‖ ≤ C * Real.exp (-2 * β * l1Dist x y))
    (n : ℤ × ℤ) :
    (P * opComm P (switchOp₁ d n.1) * opComm P (switchOp₂ d n.2) ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        (LatticeL2 d) (LatticeL2 d)).finiteSubmodule) ∧
    (P * opComm P (switchOp₂ d n.2) * opComm P (switchOp₁ d n.1) ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        (LatticeL2 d) (LatticeL2 d)).finiteSubmodule) := by
  let U := translateOp d n; let Uinv := adjoint (translateOp d n); let Q := Uinv * P * U
  have hQ (x y : ℤ × ℤ) : ‖opBlock Q x y‖ ≤ C * Real.exp (-2 * β * l1Dist x y) := by
    rw [opBlock_conj_translateOp]
    simpa only [show l1Dist (x + n) (y + n) = l1Dist x y by simp [l1Dist_def]] using
      hP (x + n) (y + n)
  have hQ_ball : ∀ x ∈ l1Ball 0 (2 * 1), ∀ y ∈ l1Ball 0 (2 * 1), ‖opBlock Q x y‖ ≤ C * 1 :=
    fun x _ y _ ↦ ((hQ x y).trans (mul_le_of_le_one_right hC.le (Real.exp_le_one_iff.2
      (mul_nonpos_of_nonpos_of_nonneg (by linarith [hβ.1]) (l1Dist_nonneg x y))))).trans_eq
      (mul_one C).symm
  have hQ₁ := (traceClass_and_norm_operatorTrace_triple_le zero_lt_one hC zero_lt_one hβ
    Q Q Q hQ hQ hQ (Or.inl hQ_ball)).1
  have hQ₂ := (traceClass_and_norm_operatorTrace_triple_swap_le zero_lt_one hC zero_lt_one hβ
    Q Q Q hQ hQ hQ (Or.inl hQ_ball)).1
  have hconj_mul (X Y : LatticeL2 d →L[ℂ] LatticeL2 d) :
      (U * X * Uinv) * (U * Y * Uinv) = U * (X * Y) * Uinv := by
    calc (U * X * Uinv) * (U * Y * Uinv) = U * X * (Uinv * U) * Y * Uinv := by simp [mul_assoc]
      _ = U * (X * Y) * Uinv := by rw [adjoint_mul_translateOp d n, mul_one]; simp [mul_assoc]
  have hconj_comm (X Y : LatticeL2 d →L[ℂ] LatticeL2 d) :
      U * opComm X Y * Uinv = opComm (U * X * Uinv) (U * Y * Uinv) := by
    simp only [opComm_def, mul_sub, sub_mul, hconj_mul]
  have hs1 : U * switchOp₁ d 0 * Uinv = switchOp₁ d n.1 := by
    simpa [U, Uinv] using conj_translateOp_switchOp₁ d n 0
  have hs2 : U * switchOp₂ d 0 * Uinv = switchOp₂ d n.2 := by
    simpa [U, Uinv] using conj_translateOp_switchOp₂ d n 0
  have hPQ : U * Q * Uinv = P := by
    calc U * (Uinv * P * U) * Uinv = (U * Uinv) * P * (U * Uinv) := by simp [mul_assoc]
      _ = P := by rw [translateOp_mul_adjoint d n, one_mul, mul_one]
  have h_conj_tc {T : LatticeL2 d →L[ℂ] LatticeL2 d}
      (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        (LatticeL2 d) (LatticeL2 d)).finiteSubmodule) :
      U * T * Uinv ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        (LatticeL2 d) (LatticeL2 d)).finiteSubmodule := by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def]
    exact (TauCeti.OperatorIdealFamily.traceClass ℂ).comp_right_mem_finiteSubmodule
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).comp_left_mem_finiteSubmodule U hT) Uinv
  refine ⟨?_, ?_⟩
  · rw [show P * opComm P (switchOp₁ d n.1) * opComm P (switchOp₂ d n.2) =
        U * (Q * opComm Q (switchOp₁ d 0) * opComm Q (switchOp₂ d 0)) * Uinv by
      rw [← hconj_mul, ← hconj_mul, hconj_comm, hconj_comm, hs1, hs2, hPQ]]; exact h_conj_tc hQ₁
  · rw [show P * opComm P (switchOp₂ d n.2) * opComm P (switchOp₁ d n.1) =
        U * (Q * opComm Q (switchOp₂ d 0) * opComm Q (switchOp₁ d 0)) * Uinv by
      rw [← hconj_mul, ← hconj_mul, hconj_comm, hconj_comm, hs1, hs2, hPQ]]; exact h_conj_tc hQ₂

private lemma abs_sub_eq_abs_sub_add_abs_sub_coord {a b n : ℤ}
    (h : (n ≤ a ∧ ¬ n ≤ b) ∨ (¬ n ≤ a ∧ n ≤ b)) :
    |(a : ℝ) - b| = |(a : ℝ) - n| + |(b : ℝ) - n| := by
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have ha' : (n : ℝ) ≤ a := Int.cast_le.2 ha
    have hb' : (b : ℝ) < n := Int.cast_lt.2 (lt_of_not_ge hb)
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_neg (by linarith)]; ring
  · have ha' : (a : ℝ) < n := Int.cast_lt.2 (lt_of_not_ge ha)
    have hb' : (n : ℝ) ≤ b := Int.cast_le.2 hb
    rw [abs_of_neg (by linarith), abs_of_neg (by linarith), abs_of_nonneg (by linarith)]; ring

private lemma norm_opBlock_opComm_switchOp₁_shift_le {d : ℕ}
    {A : LatticeL2 d →L[ℂ] LatticeL2 d} {C β : ℝ} (n₁ : ℤ) {x y : ℤ × ℤ}
    (hA : ‖opBlock A x y‖ ≤ C * Real.exp (-2 * β * l1Dist x y)) :
    ‖opBlock (opComm A (switchOp₁ d n₁)) x y‖ ≤
      C * Real.exp (-2 * β * |(x.1 : ℝ) - n₁| - 2 * β * |(y.1 : ℝ) - n₁| -
        2 * β * |(x.2 : ℝ) - y.2|) := by
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hA) (Real.exp_pos _)
  rw [switchOp₁_def, opBlock_opComm_indOp, norm_smul]
  by_cases h : (n₁ ≤ x.1 ∧ ¬ n₁ ≤ y.1) ∨ (¬ n₁ ≤ x.1 ∧ n₁ ≤ y.1)
  · have hind : ‖{z : ℤ × ℤ | n₁ ≤ z.1}.indicator (1 : ℤ × ℤ → ℂ) y -
        {z : ℤ × ℤ | n₁ ≤ z.1}.indicator (1 : ℤ × ℤ → ℂ) x‖ = 1 := by
      rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> simp [hx, hy]
    have hdist : l1Dist x y = |(x.1 : ℝ) - n₁| + |(y.1 : ℝ) - n₁| + |(x.2 : ℝ) - y.2| := by
      rw [l1Dist_eq_abs_add_abs, abs_sub_eq_abs_sub_add_abs_sub_coord h]
    rw [hind, one_mul]; exact hA.trans_eq (by rw [hdist]; congr 2; ring)
  · have h0 : {z : ℤ × ℤ | n₁ ≤ z.1}.indicator (1 : ℤ × ℤ → ℂ) y -
        {z : ℤ × ℤ | n₁ ≤ z.1}.indicator (1 : ℤ × ℤ → ℂ) x = 0 := by
      by_cases hx : n₁ ≤ x.1 <;> by_cases hy : n₁ ≤ y.1 <;> simp_all
    rw [h0, norm_zero, zero_mul]; positivity

private lemma norm_opBlock_opComm_switchOp₂_shift_le {d : ℕ}
    {A : LatticeL2 d →L[ℂ] LatticeL2 d} {C β : ℝ} (n₂ : ℤ) {x y : ℤ × ℤ}
    (hA : ‖opBlock A x y‖ ≤ C * Real.exp (-2 * β * l1Dist x y)) :
    ‖opBlock (opComm A (switchOp₂ d n₂)) x y‖ ≤
      C * Real.exp (-2 * β * |(x.2 : ℝ) - n₂| - 2 * β * |(y.2 : ℝ) - n₂| -
        2 * β * |(x.1 : ℝ) - y.1|) := by
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hA) (Real.exp_pos _)
  rw [switchOp₂_def, opBlock_opComm_indOp, norm_smul]
  by_cases h : (n₂ ≤ x.2 ∧ ¬ n₂ ≤ y.2) ∨ (¬ n₂ ≤ x.2 ∧ n₂ ≤ y.2)
  · have hind : ‖{z : ℤ × ℤ | n₂ ≤ z.2}.indicator (1 : ℤ × ℤ → ℂ) y -
        {z : ℤ × ℤ | n₂ ≤ z.2}.indicator (1 : ℤ × ℤ → ℂ) x‖ = 1 := by
      rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> simp [hx, hy]
    have hdist : l1Dist x y = |(x.1 : ℝ) - y.1| + (|(x.2 : ℝ) - n₂| + |(y.2 : ℝ) - n₂|) := by
      rw [l1Dist_eq_abs_add_abs, abs_sub_eq_abs_sub_add_abs_sub_coord h]
    rw [hind, one_mul]; exact hA.trans_eq (by rw [hdist]; congr 2; ring)
  · have h0 : {z : ℤ × ℤ | n₂ ≤ z.2}.indicator (1 : ℤ × ℤ → ℂ) y -
        {z : ℤ × ℤ | n₂ ≤ z.2}.indicator (1 : ℤ × ℤ → ℂ) x = 0 := by
      by_cases hx : n₂ ≤ x.2 <;> by_cases hy : n₂ ≤ y.2 <;> simp_all
    rw [h0, norm_zero, zero_mul]; positivity

theorem summable_exp_triple_localized {β : ℝ} (hβ : 0 < β) (n : ℤ × ℤ) :
    Summable fun t : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) ↦
      Real.exp (-β * l1Dist t.1 n) *
        Real.exp (-β * l1Dist t.1 t.2.1) * Real.exp (-β * l1Dist t.2.2 t.1) :=
  (summable_weight_mul_exp_triple hβ
    ((summable_exp_neg_l1Dist hβ n).congr fun x ↦ by rw [l1Dist_comm])).congr fun _ ↦ by ring

private lemma exp_triple_switch_le {β : ℝ} (hβ0 : 0 < β) (x₁ x₂ y₁ y₂ z₁ z₂ n₁ n₂ : ℝ) :
    Real.exp (-2 * β * (|x₁ - y₁| + |x₂ - y₂|)) *
        Real.exp (-2 * β * |y₁ - n₁| - 2 * β * |z₁ - n₁| - 2 * β * |y₂ - z₂|) *
        Real.exp (-2 * β * |z₂ - n₂| - 2 * β * |x₂ - n₂| - 2 * β * |z₁ - x₁|) ≤
      Real.exp (-β * (|x₁ - n₁| + |x₂ - n₂|)) *
        Real.exp (-β * (|x₁ - y₁| + |x₂ - y₂|)) *
        Real.exp (-β * (|z₁ - x₁| + |z₂ - x₂|)) := by
  have h1 : |x₁ - n₁| ≤ |x₁ - y₁| + |y₁ - n₁| := by
    simpa [sub_add_sub_cancel] using abs_add_le (x₁ - y₁) (y₁ - n₁)
  have h2 : |z₂ - x₂| ≤ |z₂ - n₂| + |x₂ - n₂| := by
    simpa [sub_add_sub_cancel, abs_sub_comm n₂ x₂] using abs_add_le (z₂ - n₂) (n₂ - x₂)
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have := abs_nonneg (x₁ - y₁); have := abs_nonneg (y₁ - n₁); have := abs_nonneg (z₂ - n₂)
  have := abs_nonneg (y₂ - z₂); have := abs_nonneg (z₁ - n₁); have := abs_nonneg (x₂ - n₂)
  have := abs_nonneg (x₂ - y₂); have := abs_nonneg (z₁ - x₁); nlinarith

private lemma norm_triple_switch₁₂_le {d : ℕ} {P : LatticeL2 d →L[ℂ] LatticeL2 d}
    {C β : ℝ} (hC : 0 < C) (hβ0 : 0 < β)
    (hP : ∀ x y : ℤ × ℤ, ‖opBlock P x y‖ ≤ C * Real.exp (-2 * β * l1Dist x y))
    (n x y z : ℤ × ℤ) :
    ‖opBlock P x y‖ * ‖opBlock (opComm P (switchOp₁ d n.1)) y z‖ *
        ‖opBlock (opComm P (switchOp₂ d n.2)) z x‖ ≤
      C ^ 3 * (Real.exp (-β * l1Dist x n) *
        Real.exp (-β * l1Dist x y) * Real.exp (-β * l1Dist z x)) := by
  have he := mul_le_mul (mul_le_mul (hP x y) (norm_opBlock_opComm_switchOp₁_shift_le n.1 (hP y z))
    (norm_nonneg _) (by positivity)) (norm_opBlock_opComm_switchOp₂_shift_le n.2 (hP z x))
    (norm_nonneg _) (by positivity)
  have hexp := exp_triple_switch_le hβ0 x.1 x.2 y.1 y.2 z.1 z.2 n.1 n.2
  simp only [← l1Dist_eq_abs_add_abs] at hexp
  exact (he.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left hexp (by positivity))

private lemma norm_triple_switch₂₁_le {d : ℕ} {P : LatticeL2 d →L[ℂ] LatticeL2 d}
    {C β : ℝ} (hC : 0 < C) (hβ0 : 0 < β)
    (hP : ∀ x y : ℤ × ℤ, ‖opBlock P x y‖ ≤ C * Real.exp (-2 * β * l1Dist x y))
    (n x y z : ℤ × ℤ) :
    ‖opBlock P x y‖ * ‖opBlock (opComm P (switchOp₂ d n.2)) y z‖ *
        ‖opBlock (opComm P (switchOp₁ d n.1)) z x‖ ≤
      C ^ 3 * (Real.exp (-β * l1Dist x n) *
        Real.exp (-β * l1Dist x y) * Real.exp (-β * l1Dist z x)) := by
  have he := mul_le_mul (mul_le_mul (hP x y) (norm_opBlock_opComm_switchOp₂_shift_le n.2 (hP y z))
    (norm_nonneg _) (by positivity)) (norm_opBlock_opComm_switchOp₁_shift_le n.1 (hP z x))
    (norm_nonneg _) (by positivity)
  have hexp := exp_triple_switch_le hβ0 x.2 x.1 y.2 y.1 z.2 z.1 n.2 n.1
  rw [add_comm |(x.2 : ℝ) - y.2|, add_comm |(x.2 : ℝ) - n.2|, add_comm |(z.2 : ℝ) - x.2|] at hexp
  simp only [← l1Dist_eq_abs_add_abs] at hexp
  exact (he.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left hexp (by positivity))

private lemma fiberTraceCLM_switch_diff {d : ℕ} (P : LatticeL2 d →L[ℂ] LatticeL2 d)
    (n x y z : ℤ × ℤ) :
    fiberTraceCLM d (opBlock P x y * opBlock (opComm P (switchOp₁ d n.1)) y z *
        opBlock (opComm P (switchOp₂ d n.2)) z x) -
      fiberTraceCLM d (opBlock P x y * opBlock (opComm P (switchOp₂ d n.2)) y z *
        opBlock (opComm P (switchOp₁ d n.1)) z x) =
      switchAreaFactor n x y z *
        fiberTraceCLM d (opBlock P x y * opBlock P y z * opBlock P z x) := by
  have hind₁ (a : ℤ × ℤ) : {w : ℤ × ℤ | n.1 ≤ w.1}.indicator (1 : ℤ × ℤ → ℂ) a =
      if n.1 ≤ a.1 then (1 : ℂ) else 0 := by by_cases h : n.1 ≤ a.1 <;> simp [h]
  have hind₂ (a : ℤ × ℤ) : {w : ℤ × ℤ | n.2 ≤ w.2}.indicator (1 : ℤ × ℤ → ℂ) a =
      if n.2 ≤ a.2 then (1 : ℂ) else 0 := by by_cases h : n.2 ≤ a.2 <;> simp [h]
  simp only [switchOp₁_def, switchOp₂_def, opBlock_opComm_indOp, hind₁, hind₂,
    mul_smul_comm, smul_mul_assoc, smul_smul, map_smul, smul_eq_mul, switchAreaFactor_def]; ring

/-- Triple-site trace expansion of $P [[P, \Lambda_1(\cdot - n_1)], [P, \Lambda_2(\cdot - n_2)]]$
in terms of the switch area kernel `switchAreaFactor`. -/
theorem operatorTrace_proj_comm_switch_eq_tsum {d : ℕ}
    {P : LatticeL2 d →L[ℂ] LatticeL2 d} {C β : ℝ} (hC : 0 < C) (hβ : β ∈ Set.Ioc (0 : ℝ) 1)
    (hP : ∀ x y : ℤ × ℤ, ‖opBlock P x y‖ ≤ C * Real.exp (-2 * β * l1Dist x y))
    (n : ℤ × ℤ) :
    (P * opComm (opComm P (switchOp₁ d n.1)) (opComm P (switchOp₂ d n.2))).operatorTrace =
      ∑' t : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ),
        switchAreaFactor n t.1 t.2.1 t.2.2 *
          ∑ j : Fin d, ⟪EuclideanSpace.basisFun (Fin d) ℂ j,
            (opBlock P t.1 t.2.1 * opBlock P t.2.1 t.2.2 * opBlock P t.2.2 t.1)
              (EuclideanSpace.basisFun (Fin d) ℂ j)⟫_ℂ := by
  have hsplit : P * opComm (opComm P (switchOp₁ d n.1)) (opComm P (switchOp₂ d n.2)) =
      P * opComm P (switchOp₁ d n.1) * opComm P (switchOp₂ d n.2) -
        P * opComm P (switchOp₂ d n.2) * opComm P (switchOp₁ d n.1) := by
    rw [opComm_def (opComm P (switchOp₁ d n.1)) (opComm P (switchOp₂ d n.2)), mul_sub,
      ← mul_assoc, ← mul_assoc]
  obtain ⟨hT₁, hT₂⟩ := mem_traceClass_proj_switch_triples hC hβ hP n
  let b := (exists_hilbertBasis ℂ (LatticeL2 d)).choose_spec.choose
  have htr_sub := ContinuousLinearMap.operatorTrace_sub
    (ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass hT₁ b)
    (ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass hT₂ b)
  have hsum1 : Summable fun t : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) ↦
      ‖opBlock P t.1 t.2.1‖ * ‖opBlock (opComm P (switchOp₁ d n.1)) t.2.1 t.2.2‖ *
        ‖opBlock (opComm P (switchOp₂ d n.2)) t.2.2 t.1‖ :=
    .of_nonneg_of_le (fun _ ↦ by positivity)
      (fun t ↦ norm_triple_switch₁₂_le hC hβ.1 hP n t.1 t.2.1 t.2.2)
      ((summable_exp_triple_localized hβ.1 n).mul_left (C ^ 3))
  have hsum2 : Summable fun t : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) ↦
      ‖opBlock P t.1 t.2.1‖ * ‖opBlock (opComm P (switchOp₂ d n.2)) t.2.1 t.2.2‖ *
        ‖opBlock (opComm P (switchOp₁ d n.1)) t.2.2 t.1‖ :=
    .of_nonneg_of_le (fun _ ↦ by positivity)
      (fun t ↦ norm_triple_switch₂₁_le hC hβ.1 hP n t.1 t.2.1 t.2.2)
      ((summable_exp_triple_localized hβ.1 n).mul_left (C ^ 3))
  have hf1 : Summable fun t : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) ↦
      fiberTraceCLM d (opBlock P t.1 t.2.1 * opBlock (opComm P (switchOp₁ d n.1)) t.2.1 t.2.2 *
        opBlock (opComm P (switchOp₂ d n.2)) t.2.2 t.1) :=
    .of_norm (.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun t ↦ (norm_fiberTraceCLM_triple_le _ _ _).trans_eq (by ring)) (hsum1.mul_left (d : ℝ)))
  have hf2 : Summable fun t : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) ↦
      fiberTraceCLM d (opBlock P t.1 t.2.1 * opBlock (opComm P (switchOp₂ d n.2)) t.2.1 t.2.2 *
        opBlock (opComm P (switchOp₁ d n.1)) t.2.2 t.1) :=
    .of_norm (.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun t ↦ (norm_fiberTraceCLM_triple_le _ _ _).trans_eq (by ring)) (hsum2.mul_left (d : ℝ)))
  rw [hsplit, htr_sub, operatorTrace_mul_three_eq_tsum P (opComm P (switchOp₁ d n.1))
      (opComm P (switchOp₂ d n.2)) hT₁ hsum1,
    operatorTrace_mul_three_eq_tsum P (opComm P (switchOp₂ d n.2))
      (opComm P (switchOp₁ d n.1)) hT₂ hsum2, ← hf1.tsum_sub hf2]
  exact tsum_congr fun ⟨x, y, z⟩ ↦ by rw [fiberTraceCLM_switch_diff, fiberTraceCLM_apply]

end Papers.arxiv_2311_00918
