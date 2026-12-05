module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantin Bacuta, Daniel Hayes, Tyler
   O'Grady, "Notes on Finite Element Discretization for a Model Convection-Diffusion Problem",
   arXiv:2302.07809, https://arxiv.org/abs/2302.07809. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_07809.AbstractSPLS
public import Papers.arxiv_2302_07809.MeshDefs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.LaxMilgram

/-!
# Linear `P^1` Discretization and Stiffness/Convection Assembly (`arXiv:2302.07809`)

Formalization of the first half of Section 4 (`\ref{sec:1d-lin-discrete}`), Subsection 4.1
(`\ref{sec:LinP1}`), covering:

1. Uniform-mesh cell calculus, nodal evaluation, linear independence of `hatBasisH01 n`, and
   `finrank_p1Subspace`.
2. Stiffness matrix assembly `a_0(φ_j, φ_i) = (1 / h) S_{ji}`, convection matrix assembly
   `(φ_i', φ_j) = C_{ji}`, and equivalence between `\eqref{dVF}` and `\eqref{1d-LS}`.
3. Lax–Milgram well-posedness and `H_0^1(0, 1)` stability for `IsDiscreteLinear1D` (`0 < ε`),
   plus invertibility of `(ε / h) S + C`.
4. Zero-padded nodal vectors `uPad` and unit forcing `constOneL2` with load vector
   `standardLoadVec n constOneL2 = fun _ ↦ meshStep n`.

## Source correspondence

`NotesArxivFE4CD-V2.tex` (`arXiv:2302.07809`), Section 4 and
Subsection 4.1 (`\eqref{dVF}`–`\eqref{1d-LS}`, lines 596–636 and 680).
-/

public section

noncomputable section

namespace Papers.arxiv_2302_07809

open MeasureTheory Set Matrix TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

local instance instIsFiniteMeasureIoo01Linear1D :
    IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
  Real.isFiniteMeasure_restrict_Ioo 0 1

/-! ### 1. Uniform-Mesh Cell Helpers -/

/-- Strictly increasing consecutive nodes `meshNode n j < meshNode n (j + 1)` when `1 ≤ n`. -/
theorem meshNode_lt_succ {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    meshNode n j < meshNode n (j + 1) := by
  rw [meshNode_def, meshNode_def]
  exact Real.uniformMeshNode_strictMono zero_lt_one hn (Nat.lt_succ_self j)

/-- Monotonicity of uniform mesh nodes `meshNode n i ≤ meshNode n j` for `i ≤ j`. -/
theorem meshNode_mono {n i j : ℕ} (hij : i ≤ j) : meshNode n i ≤ meshNode n j := by
  rw [meshNode_def, meshNode_def]; exact Real.uniformMeshNode_mono zero_le_one n hij

/-- Nonnegativity `0 ≤ meshNode n j`. -/
theorem meshNode_nonneg (n j : ℕ) : 0 ≤ meshNode n j := by
  simp only [meshNode_eq]; positivity

/-- Upper bound `meshNode n j ≤ 1` for `j ≤ n` when `1 ≤ n`. -/
theorem meshNode_le_one {n : ℕ} (hn : 1 ≤ n) {j : ℕ} (hj : j ≤ n) :
    meshNode n j ≤ 1 := by
  rw [← meshNode_self hn]; exact meshNode_mono hj

/-- Each open mesh cell `(x_m, x_{m+1})` is contained in `(0, 1)`. -/
theorem meshCell_subset_Ioo {n : ℕ} (hn : 1 ≤ n) (m : Fin n) :
    Ioo (meshNode n m.1) (meshNode n (m.1 + 1)) ⊆ Ioo 0 1 :=
  Ioo_subset_Ioo (meshNode_nonneg n m.1) (meshNode_le_one hn m.isLt)

/-- Disjointness of an open cell `(x_a, x_{a+1})` from any distinct closed cell
`[x_b, x_{b+1}]`. -/
theorem meshCell_notMem_Icc {n a b : ℕ} (hab : a ≠ b) {x : ℝ}
    (ha : x ∈ Ioo (meshNode n a) (meshNode n (a + 1))) :
    x ∉ Icc (meshNode n b) (meshNode n (b + 1)) := fun hb ↦ by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · linarith [meshNode_mono (n := n) hlt, ha.2, hb.1]
  · linarith [meshNode_mono (n := n) hgt, hb.2, ha.1]

/-- Decomposition of an interval integral on `[0, 1]` into the sum over the `n` uniform cells. -/
theorem sum_intervalIntegral_mesh {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) :
    ∑ m : Fin n, ∫ x in meshNode n m.1..meshNode n (m.1 + 1), f x = ∫ x in (0 : ℝ)..1, f x := by
  have hmem : ∀ r ≤ n, meshNode n r ∈ uIcc (0 : ℝ) 1 := fun r hr ↦
    uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ⟨meshNode_nonneg n r, meshNode_le_one hn hr⟩
  rw [Fin.sum_univ_eq_sum_range (fun m ↦ ∫ x in meshNode n m..meshNode n (m + 1), f x),
    intervalIntegral.sum_integral_adjacent_intervals fun m hm ↦
      hf.mono_set (uIcc_subset_uIcc (hmem m (by omega)) (hmem (m + 1) (by omega))),
    meshNode_zero, meshNode_self hn]

private lemma integral_on_meshCell {n : ℕ} (hn : 1 ≤ n) (m : Fin n) {f g : ℝ → ℝ}
    (h : f =ᵐ[volume.restrict (Ioo (meshNode n m.1) (meshNode n (m.1 + 1)))] g) :
    (∫ x in meshNode n m.1..meshNode n (m.1 + 1), f x) =
      ∫ x in meshNode n m.1..meshNode n (m.1 + 1), g x := by
  have hle := (meshNode_lt_succ hn m.1).le
  rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae h

private lemma intervalIntegrable_unitIntervalL2_mul (g₁ g₂ : UnitIntervalL2) :
    IntervalIntegrable (fun x ↦ (g₁ : ℝ → ℝ) x * (g₂ : ℝ → ℝ) x) volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
    ((Lp.memLp g₁).integrable_mul (Lp.memLp g₂))

private lemma intervalIntegrable_unitIntervalL2_mul_h01Rep (g : UnitIntervalL2) (v : H01) :
    IntervalIntegrable (fun x ↦ (g : ℝ → ℝ) x * h01Rep v x) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  refine (integrable_congr ?_).mp ((Lp.memLp g).integrable_mul (Lp.memLp (h01ValueL v)))
  filter_upwards [h01ValueL_ae_eq_h01Rep v] with x hx; rw [Pi.mul_apply, hx]

/-- Cellwise constant value of `hatDerivFun n (r + 1)` on `(x_m, x_{m+1})`. -/
theorem hatDerivFun_on_cell {n : ℕ} (m : Fin n) (r : ℕ) {x : ℝ}
    (hx : x ∈ Ioo (meshNode n m.1) (meshNode n (m.1 + 1))) :
    hatDerivFun n (r + 1) x =
      if m.1 = r then (n : ℝ) else if m.1 = r + 1 then -(n : ℝ) else 0 := by
  rw [hatDerivFun_def]
  simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel]
  have hnot : ∀ a : ℕ, m.1 ≠ a → x ∉ Ioo (meshNode n a) (meshNode n (a + 1)) :=
    fun a hma ha ↦ meshCell_notMem_Icc hma hx (Ioo_subset_Icc_self ha)
  by_cases hmr : m.1 = r
  · simp [hmr, Set.indicator_of_mem (hmr ▸ hx),
      Set.indicator_of_notMem (hnot (r + 1) (by omega))]
  · by_cases hmr1 : m.1 = r + 1
    · simp [hmr1, Set.indicator_of_mem (hmr1 ▸ hx), Set.indicator_of_notMem (hnot r hmr)]
    · simp [hmr, hmr1, Set.indicator_of_notMem (hnot r hmr),
        Set.indicator_of_notMem (hnot (r + 1) hmr1)]

private lemma hatFun_on_cell_right {n : ℕ} (hn : 1 ≤ n) (m : ℕ) {x : ℝ}
    (hx : x ∈ Icc (meshNode n m) (meshNode n (m + 1))) :
    hatFun n m x = (meshNode n (m + 1) - x) / meshStep n := by
  have hh := meshStep_pos hn; have hdiff := meshNode_succ_sub n m
  rw [hatFun_def, Real.hatBasisFun_def, ← meshNode_def, ← meshStep_def,
    abs_of_nonneg (sub_nonneg.mpr hx.1),
    show 1 - (x - meshNode n m) / meshStep n = (meshNode n (m + 1) - x) / meshStep n by
      rw [eq_div_iff hh.ne']; linarith [div_mul_cancel₀ (x - meshNode n m) hh.ne'],
    max_eq_right (div_nonneg (sub_nonneg.mpr hx.2) hh.le)]

private lemma hatFun_on_cell_left {n : ℕ} (hn : 1 ≤ n) (m : ℕ) {x : ℝ}
    (hx : x ∈ Icc (meshNode n m) (meshNode n (m + 1))) :
    hatFun n (m + 1) x = (x - meshNode n m) / meshStep n := by
  have hh := meshStep_pos hn; have hdiff := meshNode_succ_sub n m
  rw [hatFun_def, Real.hatBasisFun_def, ← meshNode_def, ← meshStep_def, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr hx.2),
    show 1 - (meshNode n (m + 1) - x) / meshStep n = (x - meshNode n m) / meshStep n by
      rw [eq_div_iff hh.ne']; linarith [div_mul_cancel₀ (meshNode n (m + 1) - x) hh.ne'],
    max_eq_right (div_nonneg (sub_nonneg.mpr hx.1) hh.le)]

private lemma hatFun_on_cell_other {n : ℕ} (hn : 1 ≤ n) (m r : ℕ) (hrm : r ≠ m)
    (hrm1 : r ≠ m + 1) {x : ℝ} (hx : x ∈ Icc (meshNode n m) (meshNode n (m + 1))) :
    hatFun n r x = 0 := by
  rw [hatFun_def]
  rcases lt_or_gt_of_ne hrm with hlt | hgt
  · have hle : Real.uniformMeshNode 0 1 n (r + 1) ≤ x := by
      rw [← meshNode_def]; exact (meshNode_mono (by omega : r + 1 ≤ m)).trans hx.1
    exact Real.hatBasisFun_eq_zero_of_succ_le zero_lt_one hn r hle
  · have hle : x ≤ Real.uniformMeshNode 0 1 n (r - 1) := by
      rw [← meshNode_def]; exact hx.2.trans (meshNode_mono (by omega : m + 1 ≤ r - 1))
    exact Real.hatBasisFun_eq_zero_of_le_pred zero_lt_one hn (by omega) hle

/-! ### 2. Matrix Assembly, Linear `P^1` Discretization, and Well-Posedness -/

private lemma intervalIntegral_hatBasisH01_hatDeriv (n : ℕ) (j i : Fin (n - 1)) :
    h01InnerForm (hatBasisH01 n j) (hatBasisH01 n i) =
      ∑ m : Fin n, ∫ _x in meshNode n m.1..meshNode n (m.1 + 1),
        (if m.1 = j.1 then (n : ℝ) else if m.1 = j.1 + 1 then -(n : ℝ) else 0) *
          (if m.1 = i.1 then (n : ℝ) else if m.1 = i.1 + 1 then -(n : ℝ) else 0) := by
  have hj_lt := j.isLt; have hn : 1 ≤ n := by omega
  rw [h01InnerForm_eq_intervalIntegral,
    ← sum_intervalIntegral_mesh hn (intervalIntegrable_unitIntervalL2_mul _ _)]
  refine Finset.sum_congr rfl fun m _ ↦ integral_on_meshCell hn m ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (meshCell_subset_Ioo hn m)
      (hatBasisH01_coe_ae n j),
    ae_restrict_of_ae_restrict_of_subset (meshCell_subset_Ioo hn m) (hatBasisH01_coe_ae n i),
    ae_restrict_mem measurableSet_Ioo] with x hxj hxi hxm
  change ((hatBasisH01 n j : UnitIntervalL2) : ℝ → ℝ) x = hatDerivFun n (j.1 + 1) x at hxj
  change ((hatBasisH01 n i : UnitIntervalL2) : ℝ → ℝ) x = hatDerivFun n (i.1 + 1) x at hxi
  change ((hatBasisH01 n j : UnitIntervalL2) : ℝ → ℝ) x *
      ((hatBasisH01 n i : UnitIntervalL2) : ℝ → ℝ) x = _
  rw [hxj, hxi, hatDerivFun_on_cell m j.1 hxm, hatDerivFun_on_cell m i.1 hxm]

/-- Exact stiffness matrix assembly `a_0(φ_j, φ_i) = (1 / h) S_{ji}` on the uniform `P^1`
basis. -/
theorem h01InnerForm_hatBasisH01 (n : ℕ) (j i : Fin (n - 1)) :
    h01InnerForm (hatBasisH01 n j) (hatBasisH01 n i) =
      (1 / meshStep n) * stiffnessMatrixS n j i := by
  have hj_lt := j.isLt; have hn : 1 ≤ n := by omega
  rw [intervalIntegral_hatBasisH01_hatDeriv, stiffnessMatrixS_apply, meshStep_eq, one_div_one_div]
  simp_rw [intervalIntegral.integral_const, smul_eq_mul, meshNode_succ_sub, meshStep_eq]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  by_cases hji : j.1 = i.1
  · have heq : j = i := Fin.ext hji; subst heq; simp only [↓reduceIte]
    let m0 : Fin n := ⟨j.1, by omega⟩; let m1 : Fin n := ⟨j.1 + 1, by omega⟩
    have hmne : m0 ≠ m1 := fun h ↦ Nat.ne_of_lt (Nat.lt_succ_self j.1) (congrArg Fin.val h)
    rw [← Finset.sum_subset (Finset.subset_univ ({m0, m1} : Finset (Fin n)))]
    · rw [Finset.sum_pair hmne]
      simp only [m0, m1, ↓reduceIte, Nat.ne_of_gt (Nat.lt_succ_self j.1)]
      field_simp [hn0]; ring
    · intro m _ hmn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmn
      have hm0 : m.1 ≠ j.1 := fun h ↦ hmn.1 (Fin.ext h)
      have hm1 : m.1 ≠ j.1 + 1 := fun h ↦ hmn.2 (Fin.ext h)
      simp [hm0, hm1]
  · simp only [hji, ↓reduceIte]
    by_cases hadj : j.1 + 1 = i.1 ∨ i.1 + 1 = j.1
    · simp only [hadj, ↓reduceIte]
      let m : Fin n := ⟨min j.1 i.1 + 1, by omega⟩
      rw [Finset.sum_eq_single m]
      · rcases hadj with h1 | h2
        · have hm1 : m.1 = i.1 := by dsimp [m]; omega
          simp [hm1, h1.symm]; field_simp [hn0]
        · have hm1 : m.1 = j.1 := by dsimp [m]; omega
          simp [hm1, h2.symm]; field_simp [hn0]
      · intro r _ hrm
        have hne := Fin.val_ne_of_ne hrm; dsimp [m] at hne
        have hc : (r.1 ≠ j.1 ∧ r.1 ≠ j.1 + 1) ∨ (r.1 ≠ i.1 ∧ r.1 ≠ i.1 + 1) := by omega
        rcases hc with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [ha, hb]
      · exact fun h ↦ absurd (Finset.mem_univ m) h
    · simp only [hadj, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      have hc : (m.1 ≠ j.1 ∧ m.1 ≠ j.1 + 1) ∨ (m.1 ≠ i.1 ∧ m.1 ≠ i.1 + 1) := by omega
      rcases hc with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [ha, hb]

private lemma intervalIntegral_hatFun_succ_cell {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    ∫ x in meshNode n (j + 1)..meshNode n (j + 2), (n : ℝ) * hatFun n (j + 1) x = 1 / 2 := by
  set a := meshNode n (j + 1); set b := meshNode n (j + 2)
  have hab : a < b := meshNode_lt_succ hn (j + 1)
  have hba : b - a = 1 / (n : ℝ) := by simp [a, b]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hcongr : ∫ x in a..b, (n : ℝ) * hatFun n (j + 1) x =
      ∫ x in a..b, (n : ℝ) * ((b - x) / (1 / (n : ℝ))) :=
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [hatFun_on_cell_right hn (j + 1) ((uIcc_of_le hab.le) ▸ hx), meshStep_eq]
  have hprim : ∀ x, HasDerivAt (fun t ↦ -(n : ℝ) ^ 2 * (b - t) ^ 2 / 2)
      ((n : ℝ) * ((b - x) / (1 / (n : ℝ)))) x := fun x ↦ by
    convert (((hasDerivAt_id' x).const_sub b).pow 2 |>.const_mul (-(n : ℝ) ^ 2)).div_const 2
      using 1
    field_simp [hn0]; ring
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hprim x)
    ((by fun_prop : Continuous fun x ↦ (n : ℝ) * ((b - x) / (1 / (n : ℝ)))).intervalIntegrable
      a b),
    sub_self, zero_pow two_ne_zero, mul_zero, zero_div, zero_sub, hba]
  field_simp [hn0]

/-- Exact convection matrix assembly `(φ_i', φ_j) = C_{ji}` on the uniform `P^1` basis. -/
theorem convectionForm_hatBasisH01 (n : ℕ) (j i : Fin (n - 1)) :
    convectionForm (hatBasisH01 n j) (hatBasisH01 n i) = convectionMatrixC n j i := by
  have hj_lt := j.isLt; have hn : 1 ≤ n := by omega
  rw [convectionMatrixC_apply]
  by_cases hji : j = i
  · subst hji; simp only [Nat.add_eq_left, one_ne_zero, ↓reduceIte]; exact convectionForm_self _
  · have hcell_eval : ∀ (a b : Fin (n - 1)), a.1 + 1 = b.1 →
        convectionForm (hatBasisH01 n a) (hatBasisH01 n b) = 1 / 2 := fun a b hab ↦ by
      rw [convectionForm_eq_intervalIntegral]
      have hcongr0 : ∫ x in (0 : ℝ)..1,
            (hatBasisH01 n b : ℝ → ℝ) x * h01Rep (hatBasisH01 n a) x =
          ∫ x in (0 : ℝ)..1, hatDerivFun n (b.1 + 1) x * hatFun n (a.1 + 1) x := by
        rw [intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_of_le zero_le_one,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        refine integral_congr_ae ?_
        filter_upwards [hatBasisH01_coe_ae n b, ae_restrict_mem measurableSet_Ioo] with x hxb hxm
        change ((hatBasisH01 n b : UnitIntervalL2) : ℝ → ℝ) x = hatDerivFun n (b.1 + 1) x at hxb
        change ((hatBasisH01 n b : UnitIntervalL2) : ℝ → ℝ) x * h01Rep (hatBasisH01 n a) x = _
        rw [hxb, h01Rep_hatBasisH01 n a (Ioo_subset_Icc_self hxm)]
      have hint : IntervalIntegrable
          (fun x ↦ hatDerivFun n (b.1 + 1) x * hatFun n (a.1 + 1) x) volume 0 1 := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
        refine (integrable_congr ?_).mp ((intervalIntegrable_iff_integrableOn_Ioo_of_le
          zero_le_one).mp (intervalIntegrable_unitIntervalL2_mul_h01Rep
            (hatBasisH01 n b : UnitIntervalL2) (hatBasisH01 n a)))
        filter_upwards [hatBasisH01_coe_ae n b, ae_restrict_mem measurableSet_Ioo] with x hxb hxm
        change ((hatBasisH01 n b : UnitIntervalL2) : ℝ → ℝ) x = hatDerivFun n (b.1 + 1) x at hxb
        rw [hxb, h01Rep_hatBasisH01 n a (Ioo_subset_Icc_self hxm)]
      rw [hcongr0, ← sum_intervalIntegral_mesh hn hint]
      let m0 : Fin n := ⟨a.1 + 1, by omega⟩
      rw [Finset.sum_eq_single m0]
      · refine (integral_on_meshCell hn m0 (ae_restrict_of_forall_mem measurableSet_Ioo
          fun x hx ↦ ?_)).trans (intervalIntegral_hatFun_succ_cell hn a.1)
        rw [hatDerivFun_on_cell m0 b.1 hx, ite_eq_left_iff.mpr (by dsimp [m0]; omega)]
      · intro m _ hmm
        rw [intervalIntegral.integral_of_le (meshNode_lt_succ hn m.1).le,
          integral_Ioc_eq_integral_Ioo]
        refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
        have hne := Fin.val_ne_of_ne hmm; dsimp [m0] at hne
        by_cases hm_eq : m.1 = a.1
        · rw [hatDerivFun_on_cell m b.1 hx, ite_eq_right_iff.mpr (by omega),
            ite_eq_right_iff.mpr (by omega), zero_mul]
        · rw [hatFun_on_cell_other hn m.1 (a.1 + 1) (by omega) (by omega)
            (Ioo_subset_Icc_self hx), mul_zero]
      · exact fun h ↦ absurd (Finset.mem_univ m0) h
    by_cases hij1 : j.1 + 1 = i.1
    · simp only [hij1, ↓reduceIte]; exact hcell_eval j i hij1
    · simp only [hij1, ↓reduceIte]
      by_cases hij2 : i.1 + 1 = j.1
      · simp only [hij2, ↓reduceIte]; rw [convectionForm_skew]
        exact congrArg Neg.neg (hcell_eval i j hij2)
      · simp only [hij2, ↓reduceIte, convectionForm_eq_intervalIntegral]
        rw [← sum_intervalIntegral_mesh hn (intervalIntegrable_unitIntervalL2_mul_h01Rep
          (hatBasisH01 n i : UnitIntervalL2) (hatBasisH01 n j))]
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        rw [intervalIntegral.integral_of_le (meshNode_lt_succ hn m.1).le,
          integral_Ioc_eq_integral_Ioo]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset (meshCell_subset_Ioo hn m)
            (hatBasisH01_coe_ae n i), ae_restrict_mem measurableSet_Ioo] with x hxi hxm
        change ((hatBasisH01 n i : UnitIntervalL2) : ℝ → ℝ) x = hatDerivFun n (i.1 + 1) x at hxi
        change ((hatBasisH01 n i : UnitIntervalL2) : ℝ → ℝ) x * h01Rep (hatBasisH01 n j) x = 0
        rw [hxi, hatDerivFun_on_cell m i.1 hxm,
          h01Rep_hatBasisH01 n j (Ioo_subset_Icc_self (meshCell_subset_Ioo hn m hxm))]
        have hne : j.1 ≠ i.1 := fun h ↦ hji (Fin.ext h)
        by_cases h12 : m.1 = i.1 ∨ m.1 = i.1 + 1
        · rw [hatFun_on_cell_other hn m.1 (j.1 + 1) (by omega) (by omega)
            (Ioo_subset_Icc_self hxm), mul_zero]
        · have ⟨h1, h2⟩ := not_or.mp h12; simp [h1, h2]

/-- Exact convection-diffusion bilinear form assembly
`b_ε(φ_j, φ_i) = (ε / h) S_{ji} + C_{ji}`. -/
theorem convDiffForm_hatBasisH01 (n : ℕ) (ε : ℝ) (j i : Fin (n - 1)) :
    convDiffForm ε (hatBasisH01 n j) (hatBasisH01 n i) =
      (ε / meshStep n) * stiffnessMatrixS n j i + convectionMatrixC n j i := by
  rw [convDiffForm_apply, real_inner_comm, ← h01InnerForm_apply, h01InnerForm_hatBasisH01,
    convectionForm_hatBasisH01]
  ring

/-- Nodal evaluation `h01Rep (∑ i, U i • φ_i) x_{k+1} = U k`. -/
theorem h01Rep_sum_hatBasisH01_node (n : ℕ) (U : Fin (n - 1) → ℝ) (k : Fin (n - 1)) :
    h01Rep (∑ i : Fin (n - 1), U i • hatBasisH01 n i) (meshNode n (k.1 + 1)) = U k := by
  have hk_lt := k.isLt; have hn : 1 ≤ n := by omega
  have hmem : meshNode n (k.1 + 1) ∈ Icc (0 : ℝ) 1 :=
    ⟨meshNode_nonneg n (k.1 + 1), meshNode_le_one hn (by omega)⟩
  rw [h01Rep_sum]
  simp_rw [h01Rep_smul, h01Rep_hatBasisH01 n _ hmem, hatFun_node hn]
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hik; simp [Fin.val_ne_of_ne hik]
  · exact fun h ↦ absurd (Finset.mem_univ k) h

/-- Linear independence of the uniform `P^1` interior nodal hat basis `hatBasisH01 n` in
`H_0^1(0, 1)`. -/
theorem linearIndependent_hatBasisH01 (n : ℕ) : LinearIndependent ℝ (hatBasisH01 n) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  have hk := congrArg (fun u ↦ h01Rep u (meshNode n (k.1 + 1))) hc
  rwa [h01Rep_sum_hatBasisH01_node, h01Rep_zero_fun] at hk

/-- Exact dimension `dim ℳ_h = n - 1` of the `P^1` subspace `p1Subspace n`. -/
theorem finrank_p1Subspace (n : ℕ) : Module.finrank ℝ (p1Subspace n) = n - 1 := by
  rw [p1Subspace_def, finrank_span_eq_card (linearIndependent_hatBasisH01 n), Fintype.card_fin]

/-- For `2 ≤ n`, the `P^1` subspace `p1Subspace n` is nontrivial. -/
theorem nontrivial_p1Subspace {n : ℕ} (hn : 2 ≤ n) : Nontrivial (p1Subspace n) :=
  Module.nontrivial_of_finrank_pos (by rw [finrank_p1Subspace]; omega)

/-- Unique nodal basis coordinate expansion for elements of `p1Subspace n`. -/
theorem mem_p1Subspace_iff_existsUnique_coord (n : ℕ) (u_h : H01) :
    u_h ∈ p1Subspace n ↔
      ∃! U : Fin (n - 1) → ℝ, u_h = ∑ i : Fin (n - 1), U i • hatBasisH01 n i := by
  constructor
  · intro hu
    rw [p1Subspace_def, Submodule.mem_span_range_iff_exists_fun] at hu
    obtain ⟨U, rfl⟩ := hu
    refine ⟨U, rfl, fun V hV ↦ funext fun k ↦ ?_⟩
    have hk := congrArg (fun u ↦ h01Rep u (meshNode n (k.1 + 1))) hV
    rw [h01Rep_sum_hatBasisH01_node, h01Rep_sum_hatBasisH01_node] at hk
    exact hk.symm
  · rintro ⟨U, rfl, -⟩
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hatBasisH01_mem_p1Subspace n i)

/-- Standard `P^1` discrete variational formulation `\eqref{dVF}`:
`u_h ∈ ℳ_h` and `b_ε(v_h, u_h) = (f, v_h)` for all `v_h ∈ ℳ_h`. -/
def IsDiscreteLinear1D (n : ℕ) (ε : ℝ) (f : UnitIntervalL2) (u_h : H01) : Prop :=
  u_h ∈ p1Subspace n ∧ ∀ v_h ∈ p1Subspace n, convDiffForm ε v_h u_h = l2Forcing f v_h

/-- Unfolding identity for `IsDiscreteLinear1D`. -/
theorem isDiscreteLinear1D_def (n : ℕ) (ε : ℝ) (f : UnitIntervalL2) (u_h : H01) :
    IsDiscreteLinear1D n ε f u_h =
      (u_h ∈ p1Subspace n ∧ ∀ v_h ∈ p1Subspace n, convDiffForm ε v_h u_h = l2Forcing f v_h) :=
  by rfl

/-- Equivalence characterization of `IsDiscreteLinear1D`. -/
@[simp, grind =]
theorem isDiscreteLinear1D_iff (n : ℕ) (ε : ℝ) (f : UnitIntervalL2) (u_h : H01) :
    IsDiscreteLinear1D n ε f u_h ↔
      u_h ∈ p1Subspace n ∧ ∀ v_h ∈ p1Subspace n, convDiffForm ε v_h u_h = l2Forcing f v_h :=
  by rfl

/-- Equivalence between the discrete variational formulation `\eqref{dVF}` and the linear
algebraic system `\eqref{1d-LS}` for a nodal coordinate vector `U`. -/
theorem isDiscreteLinear1D_sum_iff_matrixEq (n : ℕ) (ε : ℝ) (f : UnitIntervalL2)
    (U : Fin (n - 1) → ℝ) :
    IsDiscreteLinear1D n ε f (∑ i : Fin (n - 1), U i • hatBasisH01 n i) ↔
      ((ε / meshStep n) • stiffnessMatrixS n + convectionMatrixC n) *ᵥ U =
        standardLoadVec n f := by
  have humem : (∑ i : Fin (n - 1), U i • hatBasisH01 n i) ∈ p1Subspace n :=
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hatBasisH01_mem_p1Subspace n i)
  rw [isDiscreteLinear1D_iff]
  have hcoord : (∀ j : Fin (n - 1),
      convDiffForm ε (hatBasisH01 n j) (∑ i : Fin (n - 1), U i • hatBasisH01 n i) =
        l2Forcing f (hatBasisH01 n j)) ↔
      ((ε / meshStep n) • stiffnessMatrixS n + convectionMatrixC n) *ᵥ U =
        standardLoadVec n f := by
    refine ⟨fun h ↦ funext fun j ↦ ?_, fun h j ↦ ?_⟩
    · have hj := h j
      rw [map_sum] at hj
      simp_rw [map_smul, smul_eq_mul, convDiffForm_hatBasisH01] at hj
      simpa [Matrix.mulVec, dotProduct, standardLoadVec_apply, mul_comm (U _)] using hj
    · have hj := congrFun h j
      rw [map_sum]
      simp_rw [map_smul, smul_eq_mul, convDiffForm_hatBasisH01]
      simpa [Matrix.mulVec, dotProduct, standardLoadVec_apply, mul_comm (U _)] using hj
  refine ⟨fun ⟨_, hvar⟩ ↦ hcoord.mp fun j ↦ hvar _ (hatBasisH01_mem_p1Subspace n j),
    fun hmat ↦ ⟨humem, fun v_h hv_h ↦ ?_⟩⟩
  rw [p1Subspace_def, Submodule.mem_span_range_iff_exists_fun] at hv_h
  obtain ⟨V, rfl⟩ := hv_h
  have hcol := hcoord.mpr hmat
  have hsum : convDiffForm ε (∑ j : Fin (n - 1), V j • hatBasisH01 n j) =
      ∑ j : Fin (n - 1), V j • convDiffForm ε (hatBasisH01 n j) := by
    rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul]
  rw [hsum, sum_apply, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [smul_apply, smul_eq_mul, hcol j, map_smul, smul_eq_mul]

/-- Full equivalence between `\eqref{dVF}` and `\eqref{1d-LS}`. -/
theorem isDiscreteLinear1D_iff_matrixEq (n : ℕ) (ε : ℝ) (f : UnitIntervalL2) (u_h : H01) :
    IsDiscreteLinear1D n ε f u_h ↔
      ∃ U : Fin (n - 1) → ℝ, u_h = ∑ i : Fin (n - 1), U i • hatBasisH01 n i ∧
        ((ε / meshStep n) • stiffnessMatrixS n + convectionMatrixC n) *ᵥ U =
          standardLoadVec n f := by
  constructor
  · intro hu
    obtain ⟨U, hU, -⟩ := (mem_p1Subspace_iff_existsUnique_coord n u_h).mp hu.1
    exact ⟨U, hU, (isDiscreteLinear1D_sum_iff_matrixEq n ε f U).mp (hU ▸ hu)⟩
  · rintro ⟨U, rfl, hmat⟩; exact (isDiscreteLinear1D_sum_iff_matrixEq n ε f U).mpr hmat

/-- Existence and uniqueness of the standard `P^1` discrete solution `\eqref{dVF}` for `0 < ε`. -/
theorem existsUnique_isDiscreteLinear1D (n : ℕ) {ε : ℝ} (hε : 0 < ε) (f : UnitIntervalL2) :
    ∃! u_h : H01, IsDiscreteLinear1D n ε f u_h := by
  let B : p1Subspace n →L[ℝ] p1Subspace n →L[ℝ] ℝ :=
    ((convDiffForm ε).bilinearComp (p1Subspace n).subtypeL (p1Subspace n).subtypeL).flip
  have hcoer : IsCoercive B := ⟨ε, hε, fun v ↦ by
    change ε * ‖v‖ * ‖v‖ ≤ convDiffForm ε v.1 v.1
    rw [convDiffForm_self, Submodule.norm_coe, mul_assoc, ← sq]⟩
  let ℓ : StrongDual ℝ (p1Subspace n) :=
    LinearMap.mkContinuous ((l2Forcing f).toLinearMap.comp (p1Subspace n).subtype)
      ‖l2Forcing f‖ fun v ↦ by
        simpa [Real.norm_eq_abs, Submodule.norm_coe] using (l2Forcing f).le_opNorm v.1
  obtain ⟨u_sub, hu_sub, huniq⟩ := hcoer.existsUnique_forall_eq ℓ
  refine ⟨u_sub.1, ⟨u_sub.2, fun v_h hv_h ↦ ?_⟩, fun u' ⟨hu'_mem, hu'_var⟩ ↦ ?_⟩
  · simpa [B, ℓ] using hu_sub ⟨v_h, hv_h⟩
  · exact congrArg Subtype.val (huniq ⟨u', hu'_mem⟩ fun v_sub ↦ by
      simpa [B, ℓ] using hu'_var v_sub.1 v_sub.2)

/-- `H_0^1(0, 1)` energy stability `‖u_h‖ ≤ ‖f‖ / (ε π)` for the standard `P^1` solution. -/
theorem norm_discreteLinear1D_le {n : ℕ} {ε : ℝ} (hε : 0 < ε) {f : UnitIntervalL2}
    {u_h : H01} (hu : IsDiscreteLinear1D n ε f u_h) : ‖u_h‖ ≤ ‖f‖ / (ε * Real.pi) := by
  by_cases hu0 : ‖u_h‖ = 0
  · rw [hu0]; positivity
  · have hpos : 0 < ‖u_h‖ := lt_of_le_of_ne (norm_nonneg u_h) (Ne.symm hu0)
    have hmul : (ε * Real.pi) * ‖u_h‖ ^ 2 ≤ ‖f‖ * ‖u_h‖ := by
      have h1 : ε * ‖u_h‖ ^ 2 = ⟪f, h01ValueL u_h⟫_ℝ := by
        rw [← convDiffForm_self ε u_h, hu.2 u_h hu.1, l2Forcing_apply]
      have h2 : ⟪f, h01ValueL u_h⟫_ℝ ≤ ‖f‖ * ((1 / Real.pi) * ‖u_h‖) :=
        (real_inner_le_norm f (h01ValueL u_h)).trans
          (mul_le_mul_of_nonneg_left (poincare_h01ValueL_le u_h) (norm_nonneg f))
      have hpi : 0 < Real.pi := Real.pi_pos
      calc (ε * Real.pi) * ‖u_h‖ ^ 2 = Real.pi * (ε * ‖u_h‖ ^ 2) := by ring
        _ ≤ Real.pi * (‖f‖ * ((1 / Real.pi) * ‖u_h‖)) :=
            mul_le_mul_of_nonneg_left (h1.trans_le h2) hpi.le
        _ = ‖f‖ * ‖u_h‖ := by field_simp [hpi.ne']
    exact (le_div_iff₀' (mul_pos hε Real.pi_pos)).mpr
      (le_of_mul_le_mul_right (by simpa [sq, mul_assoc] using hmul) hpos)

/-- Bijectivity of `((ε / h) S + C) *ᵥ ·` on `Fin (n - 1) → ℝ` for `0 < ε`. -/
theorem bijective_mulVec_convDiffMatrix (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Function.Bijective
      (((ε / meshStep n) • stiffnessMatrixS n + convectionMatrixC n).mulVecLin) := by
  let A := (ε / meshStep n) • stiffnessMatrixS n + convectionMatrixC n
  have hinj : Function.Injective A.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro U hU
    have hload0 : standardLoadVec n 0 = 0 := by ext j; simp [standardLoadVec_apply]
    have hsol := (isDiscreteLinear1D_sum_iff_matrixEq n ε 0 U).mpr (hload0 ▸ hU)
    have hzero : IsDiscreteLinear1D n ε 0 0 := ⟨(p1Subspace n).zero_mem, fun _ _ ↦ by simp⟩
    obtain ⟨_, _, huniq⟩ := existsUnique_isDiscreteLinear1D n hε 0
    exact funext ((Fintype.linearIndependent_iff.mp (linearIndependent_hatBasisH01 n)) U
      ((huniq _ hsol).trans (huniq 0 hzero).symm))
  exact ⟨hinj, A.mulVecLin.surjective_of_injective hinj⟩

/-- Invertibility of `(ε / h) S + C` (`IsUnit det`) for `0 < ε`. -/
theorem isUnit_det_convDiffMatrix (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    IsUnit ((ε / meshStep n) • stiffnessMatrixS n + convectionMatrixC n).det := by
  let A := (ε / meshStep n) • stiffnessMatrixS n + convectionMatrixC n
  let e := LinearEquiv.ofBijective A.mulVecLin (bijective_mulVec_convDiffMatrix n hε)
  let B : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ := LinearMap.toMatrix' e.symm.toLinearMap
  have hAB : A * B = 1 := by
    ext i j
    have hv : (A * B) *ᵥ Pi.single j 1 =
        (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ) *ᵥ Pi.single j 1 := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.toLin'_apply B, Matrix.toLin'_toMatrix',
        Matrix.one_mulVec]
      exact e.apply_symm_apply (Pi.single j 1)
    simpa [Matrix.mulVec_single] using congrFun hv i
  exact isUnit_iff_exists_inv.mpr ⟨B.det, by rw [← Matrix.det_mul, hAB, Matrix.det_one]⟩

/-! ### 3. Zero-Padded Nodal Vectors and Unit Forcing -/

/-- Zero-padded nodal vector `u_0, u_1, ..., u_n` (`u_0 = u_n = 0`, `u_j = U_{j-1}` for
`1 ≤ j < n`). -/
def uPad (n : ℕ) (U : Fin (n - 1) → ℝ) (j : ℕ) : ℝ :=
  if h : 1 ≤ j ∧ j < n then U ⟨j - 1, by omega⟩ else 0

/-- Unfolding identity for `uPad`. -/
theorem uPad_def (n : ℕ) (U : Fin (n - 1) → ℝ) (j : ℕ) :
    uPad n U j = if h : 1 ≤ j ∧ j < n then U ⟨j - 1, by omega⟩ else 0 := by rfl

@[simp, grind =]
theorem uPad_zero (n : ℕ) (U : Fin (n - 1) → ℝ) : uPad n U 0 = 0 := by
  simp [uPad_def]

@[simp, grind =]
theorem uPad_self (n : ℕ) (U : Fin (n - 1) → ℝ) : uPad n U n = 0 := by
  rw [uPad_def, dite_eq_right_iff]; intro h; omega

/-- Evaluation of `uPad` at an interior index `1 ≤ j < n`. -/
theorem uPad_of_mem (n : ℕ) (U : Fin (n - 1) → ℝ) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j < n) :
    uPad n U j = U ⟨j - 1, by omega⟩ := by
  rw [uPad_def]; split_ifs with h
  · rfl
  · exact absurd ⟨hj1, hj2⟩ h

/-- Evaluation of `uPad` with an explicit interior index equality `j - 1 = k`. -/
theorem uPad_of_mem_eq (n : ℕ) (U : Fin (n - 1) → ℝ) (j k : ℕ) (hj1 : 1 ≤ j)
    (hj2 : j < n) (hk : k < n - 1) (hjk : j - 1 = k) : uPad n U j = U ⟨k, hk⟩ := by
  rw [uPad_of_mem n U hj1 hj2]; exact congrArg U (Fin.ext hjk)

/-- Constant unit function `1 ∈ L^2(0, 1)`. -/
def constOneL2 : UnitIntervalL2 :=
  (memLp_unitInterval_of_continuousOn continuousOn_const).toLp (fun _ ↦ 1)

/-- Unfolding identity for `constOneL2`. -/
theorem constOneL2_def :
    constOneL2 =
      (memLp_unitInterval_of_continuousOn continuousOn_const).toLp (fun _ ↦ 1) := by rfl

/-- Almost-everywhere evaluation `(constOneL2 : ℝ → ℝ) x = 1` on `(0, 1)`. -/
theorem constOneL2_coe_ae :
    (constOneL2 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun _ ↦ 1 := by
  rw [constOneL2_def]
  exact (memLp_unitInterval_of_continuousOn continuousOn_const).coeFn_toLp

/-- Nodal load vector for `f = 1`: `(1, φ_i) = h = meshStep n`. -/
theorem standardLoadVec_const_one (n : ℕ) (i : Fin (n - 1)) :
    standardLoadVec n constOneL2 i = meshStep n := by
  have hi_lt := i.isLt; have hn : 1 ≤ n := by omega
  have hcongr : standardLoadVec n constOneL2 i = ∫ x in (0 : ℝ)..1, hatFun n (i.1 + 1) x := by
    rw [standardLoadVec_apply, l2Forcing_eq_intervalIntegral,
      intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [constOneL2_coe_ae, ae_restrict_mem measurableSet_Ioo] with x hx hxm
    rw [hx, one_mul, h01Rep_hatBasisH01 n i (Ioo_subset_Icc_self hxm)]
  rw [hcongr, ← sum_intervalIntegral_mesh hn
    ((continuous_hatFun n (i.1 + 1)).intervalIntegrable 0 1)]
  let m0 : Fin n := ⟨i.1, by omega⟩; let m1 : Fin n := ⟨i.1 + 1, by omega⟩
  have hmne : m0 ≠ m1 := fun h ↦ Nat.ne_of_lt (Nat.lt_succ_self i.1) (congrArg Fin.val h)
  rw [← Finset.sum_subset (Finset.subset_univ ({m0, m1} : Finset (Fin n)))]
  · rw [Finset.sum_pair hmne]; have hh := (meshStep_pos hn).ne'
    have hI0 : ∫ x in meshNode n m0.1..meshNode n (m0.1 + 1), hatFun n (i.1 + 1) x =
        meshStep n / 2 := by
      set a := meshNode n m0.1; set b := meshNode n (m0.1 + 1)
      have hp : ∀ x, HasDerivAt (fun t ↦ (t - a) ^ 2 / (2 * meshStep n))
          ((x - a) / meshStep n) x := fun x ↦ by
        convert (((hasDerivAt_id' x).sub_const a).pow 2).div_const (2 * meshStep n) using 1
        norm_num; field_simp [hh]
      rw [intervalIntegral.integral_congr fun x hx ↦
          hatFun_on_cell_left hn m0.1 ((uIcc_of_le (meshNode_lt_succ hn m0.1).le) ▸ hx),
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hp x)
          ((by fun_prop : Continuous fun x ↦ (x - a) / meshStep n).intervalIntegrable a b),
        sub_self, zero_pow two_ne_zero, zero_div, sub_zero, meshNode_succ_sub n m0.1]
      field_simp [hh]
    have hI1 : ∫ x in meshNode n m1.1..meshNode n (m1.1 + 1), hatFun n (i.1 + 1) x =
        meshStep n / 2 := by
      set a := meshNode n m1.1; set b := meshNode n (m1.1 + 1)
      have hp : ∀ x, HasDerivAt (fun t ↦ -(b - t) ^ 2 / (2 * meshStep n))
          ((b - x) / meshStep n) x := fun x ↦ by
        convert ((((hasDerivAt_id' x).const_sub b).pow 2).neg).div_const (2 * meshStep n) using 1
        norm_num; field_simp [hh]
      rw [intervalIntegral.integral_congr fun x hx ↦
          hatFun_on_cell_right hn m1.1 ((uIcc_of_le (meshNode_lt_succ hn m1.1).le) ▸ hx),
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hp x)
          ((by fun_prop : Continuous fun x ↦ (b - x) / meshStep n).intervalIntegrable a b),
        sub_self, zero_pow two_ne_zero, neg_zero, zero_div, zero_sub, meshNode_succ_sub n m1.1]
      field_simp [hh]
    rw [hI0, hI1]; ring
  · intro m _ hmn; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmn
    refine (intervalIntegral.integral_congr fun x hx ↦ ?_).trans intervalIntegral.integral_zero
    exact hatFun_on_cell_other hn m.1 (i.1 + 1) (fun h ↦ hmn.2 (Fin.ext (by dsimp [m1]; omega)))
      (fun h ↦ hmn.1 (Fin.ext (by dsimp [m0]; omega)))
      ((uIcc_of_le (meshNode_lt_succ hn m.1).le) ▸ hx)

end Papers.arxiv_2302_07809

end
