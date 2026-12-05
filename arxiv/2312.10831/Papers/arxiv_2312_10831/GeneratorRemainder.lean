module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Braverman and Han L. Gan,
   "Steady-state Dirichlet approximation of the Wright-Fisher model using the prelimit generator
   comparison approach of Stein's method", arXiv:2312.10831 (v1), https://arxiv.org/abs/2312.10831.
   Original paper copyright (c) 2023 Anton Braverman and Han L. Gan, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2312_10831.GeneratorTaylor
public import Papers.arxiv_2312_10831.InterpolatorApprox

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Fourth-Order Taylor Remainder, Tail Decay, and Generator Drift-Diffusion Mismatch

Formalizes the segment mean-value theorem and local fourth-order derivative bound for the degree-7
Hermite spline interpolator `interpOp`, the fourth-order Wright–Fisher Taylor remainder bound
(`\label{eq:v4}`), the exponential decay bound for the boundary tail term, and the drift–diffusion
mismatch bound between the discrete Wright–Fisher expansion and the limiting Dirichlet generator
(`\label{eq:egstep}`) from `Prelimit_WF.tex` (`arXiv:2312.10831v1`),
all proved under standard Lean axioms.

## Main declarations

- **Local 4th-order derivative bound and segment MVT**:
  `exists_bound_partDeriv_multiPartDeriv_three_local`,
  `abs_multiPartDeriv_interpOp_segment_sub_le`.
- **Fourth-order Taylor remainder bound** (`\label{eq:v4}`):
  `interpOp_wfTaylorRem_eq_zero_of_one`, `exists_abs_interpOp_wfTaylorRem_le`.
- **Exponential tail decay bound**: `exists_tail_term_le_inv_pow_five`.
- **Drift–diffusion mismatch bound** (`\label{eq:egstep}`):
  `exists_abs_drift_diff_sub_dirichletGenerator_le`.

## Source correspondence

- `Prelimit_WF.tex` (`arXiv:2312.10831v1`):
  eq. (B.6), eq. (B.7).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2312_10831

/-! ### Segment MVT and local fourth-order derivative bound for `interpOp` -/

private lemma eq_single_three_of_apply_eq_three {d : ℕ} {a : Fin d → ℕ}
    (ha : multiIdxOrder a = 3) {j : Fin d} (haj : a j = 3) : a = Pi.single j 3 := by
  classical
  ext l; by_cases hlj : l = j
  · subst hlj; simp [haj]
  · simp only [Pi.single_eq_of_ne hlj]
    have hsum : a j + a l ≤ multiIdxOrder a := by
      rw [multiIdxOrder_def, ← Finset.sum_pair (Ne.symm hlj)]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    omega

private lemma iterate_fwdDiff1D_sum_update {ι : Type*} [Fintype ι] {d : ℕ} (δ : ℝ) (i : Fin d)
    (w : ι → ℝ) (base : ι → Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) (n : ℕ) (u : ℝ) :
    (fun h s ↦ h (s + δ) - h s)^[n]
      (fun s ↦ ∑ p : ι, w p * f (Function.update (base p) i s)) u =
      ∑ p : ι, w p * (stepFwdDiff δ i)^[n] f (Function.update (base p) i u) := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih (u + δ), ih u, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← mul_sub, Function.iterate_succ_apply', stepFwdDiff_def]
    have hupd : Function.update (base p) i u + δ • Pi.single i 1 =
        Function.update (base p) i (u + δ) := by
      classical
      ext l; by_cases hli : l = i <;> simp [hli]
    rw [hupd]

/-- Local fourth-order derivative bound for `interpOp`: for any multi-index `a` of order $3$ and
direction `l`, $|\partial_l D^{\bm{a}} (A f)(\bm{z})| \le C(d)\,\delta^{-4} M$ whenever the local
4th-order forward differences of `f` on the stencil of `z` are bounded by `M`. -/
theorem exists_bound_partDeriv_multiPartDeriv_three_local (d : ℕ) :
    ∃ C > 0, ∀ {δ : ℝ}, 0 < δ → ∀ (f : (Fin d → ℝ) → ℝ) {a : Fin d → ℕ},
      multiIdxOrder a = 3 → ∀ (l : Fin d) (z : Fin d → ℝ) {M : ℝ}, 0 ≤ M →
      (∀ (idx : Fin d → ℕ), (∀ j, idx j + (a + Pi.single (M := fun _ ↦ ℕ) l 1) j ≤ 4) →
        |multiFwdDiff δ (a + Pi.single l 1) f
          (gridPoint δ (gridFloor δ z + fun j ↦ (idx j : ℤ)))| ≤ M) →
      |partDeriv l (multiPartDeriv a (interpOp δ f)) z| ≤ C * δ⁻¹ ^ 4 * M := by
  classical
  obtain ⟨C, hC, hC_bd⟩ := exists_bound_multiPartDeriv_interpOp d
  obtain ⟨C₁, hC₁, hC₁_bd⟩ := exists_bound_deriv_interp1D
  obtain ⟨Cw0, _, hCw0_bd⟩ := abs_interpWeight_le
  let Cw : ℝ := max Cw0 1
  have hCw_ge : 1 ≤ Cw := le_max_right _ _
  let Ctot : ℝ := max C (C₁ * (5 * Cw) ^ d)
  refine ⟨Ctot, lt_of_lt_of_le hC (le_max_left _ _),
    fun {δ} hδ f {a} ha l z {M} hM hidx_bound ↦ ?_⟩
  let a1 : Fin d → ℕ := a + Pi.single l 1
  have ha_le : ∀ j, a j ≤ 3 := fun j ↦ (apply_le_multiIdxOrder a j).trans_eq ha
  have ha1_ord : multiIdxOrder a1 = 4 := by
    change multiIdxOrder (a + Pi.single l 1) = 4
    rw [multiIdxOrder_add, ha, multiIdxOrder_single]
  by_cases hal : a l ≤ 2
  · have h_eq : partDeriv l (multiPartDeriv a (interpOp δ f)) z =
        multiPartDeriv a1 (interpOp δ f) z := by
      rw [partDeriv_multiPartDeriv_interpOp_of_le_two hδ f ha_le hal z,
        multiPartDeriv_interpOp_eq_sum_of_le_three hδ f fun j ↦ by
          by_cases hjl : j = l
          · subst hjl; simp only [a1, Pi.add_apply, Pi.single_eq_same]; omega
          · simp only [a1, Pi.add_apply, Pi.single_eq_of_ne hjl, add_zero]; exact ha_le j]
    rw [h_eq]
    have hbd := hC_bd hδ f a1 (by omega) z hM hidx_bound
    rw [ha1_ord] at hbd
    exact hbd.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hM)
  · have hal3 : a l = 3 := by have := ha_le l; omega
    have ha_single : a = Pi.single l 3 := eq_single_three_of_apply_eq_three ha hal3
    have ha1_eq : a1 = Pi.single l 4 := by
      ext j; by_cases hjl : j = l <;> simp [a1, ha_single, hjl]
    let base : ({j : Fin d // j ≠ l} → Fin 5) → Fin d → ℝ := fun idx' ↦
      gridPoint δ fun j ↦ gridFloor δ z j + if h : j = l then 0 else (idx' ⟨j, h⟩ : ℤ)
    let W : ({j : Fin d // j ≠ l} → Fin 5) → ℝ := fun idx' ↦
      ∏ j : {j : Fin d // j ≠ l}, interpWeight δ (gridFloor δ z j.1) (idx' j) (z j.1)
    let g : ℝ → ℝ := fun u ↦
      ∑ idx' : {j : Fin d // j ≠ l} → Fin 5, W idx' * f (Function.update (base idx') l u)
    rw [partDeriv_multiPartDeriv_interpOp_of_eq_three hδ f ha hal3 z]
    have hg_bd : ∀ j : ℕ, j + 4 ≤ 4 →
        |(fun h s ↦ h (s + δ) - h s)^[4] g (δ * ((⌊z l / δ⌋ + (j : ℤ)) : ℝ))| ≤
          (5 * Cw) ^ d * M := fun j hj ↦ by
      rw [iterate_fwdDiff1D_sum_update]
      have hcard_le : Fintype.card {r : Fin d // r ≠ l} ≤ d := by simp
      have hterm_bd : ∀ idx' : {r : Fin d // r ≠ l} → Fin 5,
          |W idx' * (stepFwdDiff δ l)^[4] f
              (Function.update (base idx') l (δ * ((⌊z l / δ⌋ + (j : ℤ)) : ℝ)))| ≤
            Cw ^ Fintype.card {r : Fin d // r ≠ l} * M := fun idx' ↦ by
        rw [abs_mul, Finset.abs_prod]
        have hprod : ∏ r : {r : Fin d // r ≠ l},
            |interpWeight δ (gridFloor δ z r.1) (idx' r) (z r.1)| ≤
            Cw ^ Fintype.card {r : Fin d // r ≠ l} :=
          (Finset.prod_le_prod₀ (g := fun _ ↦ Cw) (fun _ _ ↦ abs_nonneg _) fun r _ ↦
            (gridFloor_apply δ z r.1 ▸ hCw0_bd hδ (z r.1) (idx' r)).trans
              (le_max_left _ _)).trans_eq (by simp)
        let idx : Fin d → ℕ := fun r ↦ if h : r = l then j else (idx' ⟨r, h⟩).1
        have hpt : Function.update (base idx') l (δ * ((⌊z l / δ⌋ + (j : ℤ)) : ℝ)) =
            gridPoint δ (gridFloor δ z + fun r ↦ (idx r : ℤ)) := by
          ext r; by_cases hrl : r = l <;> simp [hrl, base, idx, gridPoint_apply, gridFloor_apply]
        have hdiff_le : |(stepFwdDiff δ l)^[4] f
            (Function.update (base idx') l (δ * ((⌊z l / δ⌋ + (j : ℤ)) : ℝ)))| ≤ M := by
          rw [hpt, ← multiFwdDiff_single, ← ha1_eq]
          exact hidx_bound idx fun r ↦ by
            change idx r + a1 r ≤ 4
            by_cases hrl : r = l
            · subst hrl; simp only [idx, dite_true, ha1_eq, Pi.single_eq_same]; omega
            · dsimp only [idx]
              split_ifs
              rw [ha1_eq, Pi.single_eq_of_ne hrl, add_zero]
              exact Nat.le_of_lt_succ (idx' ⟨r, hrl⟩).2
        exact mul_le_mul hprod hdiff_le (abs_nonneg _) (by positivity)
      calc |∑ idx' : {r : Fin d // r ≠ l} → Fin 5, _|
          ≤ ∑ idx' : {r : Fin d // r ≠ l} → Fin 5, |_| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _idx' : {r : Fin d // r ≠ l} → Fin 5,
              (Cw ^ Fintype.card {r : Fin d // r ≠ l} * M) :=
            Finset.sum_le_sum fun idx' _ ↦ hterm_bd idx'
        _ = (5 * Cw) ^ Fintype.card {r : Fin d // r ≠ l} * M := by
            simp [Finset.sum_const, Fintype.card_fin, mul_pow, mul_assoc]
        _ ≤ (5 * Cw) ^ d * M :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) hcard_le) hM
    have h1d := hC₁_bd hδ g le_rfl (z l) (by positivity) hg_bd
    calc |(deriv^[4] (interp1D δ g)) (z l)|
        ≤ (C₁ * (5 * Cw) ^ d) * δ⁻¹ ^ 4 * M := by linarith
      _ ≤ Ctot * δ⁻¹ ^ 4 * M :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hM

private lemma abs_sub_le_of_finite_bad {φ : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn φ (Set.Icc a b)) {S : Finset ℝ}
    (hderiv : ∀ s₁ s₂, a ≤ s₁ → s₁ < s₂ → s₂ ≤ b →
      (∀ t ∈ Set.Ioo s₁ s₂, t ∉ S) →
      ∀ t ∈ Set.Ioo s₁ s₂, DifferentiableAt ℝ φ t ∧ |deriv φ t| ≤ M) :
    |φ b - φ a| ≤ M * (b - a) := by
  classical
  have hsingle : ∀ s₁ s₂, a ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ b → (∀ t ∈ Set.Ioo s₁ s₂, t ∉ S) →
      |φ s₂ - φ s₁| ≤ M * (s₂ - s₁) := fun s₁ s₂ ha1 h12 h2b hdisj ↦ by
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · simp
    · have hsub : Set.Icc s₁ s₂ ⊆ Set.Icc a b := Set.Icc_subset_Icc ha1 h2b
      have hdiff : DifferentiableOn ℝ φ (Set.Ioo s₁ s₂) := fun t ht ↦
        (hderiv s₁ s₂ ha1 hlt h2b hdisj t ht).1.differentiableWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope φ hlt (hcont.mono hsub) hdiff
      have hbd := (hderiv s₁ s₂ ha1 hlt h2b hdisj c hc).2
      have hpos : 0 < s₂ - s₁ := sub_pos.mpr hlt
      rw [show φ s₂ - φ s₁ = deriv φ c * (s₂ - s₁) by rw [hslope, div_mul_cancel₀ _ hpos.ne'],
        abs_mul, abs_of_pos hpos]
      exact mul_le_mul_of_nonneg_right hbd hpos.le
  suffices h : ∀ n : ℕ, ∀ s₁, a ≤ s₁ → s₁ ≤ b →
      (S.filter fun t ↦ s₁ < t ∧ t < b).card ≤ n → |φ b - φ s₁| ≤ M * (b - s₁) from
    h _ a le_rfl hab le_rfl
  intro n
  induction n with
  | zero =>
    intro s₁ ha1 h1b hcard
    refine hsingle s₁ b ha1 h1b le_rfl fun t ht htS ↦ ?_
    have hmem : t ∈ S.filter fun r ↦ s₁ < r ∧ r < b := Finset.mem_filter.mpr ⟨htS, ht.1, ht.2⟩
    have := Finset.card_pos.mpr ⟨t, hmem⟩; omega
  | succ n ih =>
    intro s₁ ha1 h1b hcard
    let T := S.filter fun t ↦ s₁ < t ∧ t < b
    by_cases hT : T.Nonempty
    · let c := T.min' hT
      have hcT : c ∈ T := Finset.min'_mem T hT
      have hc_gt : s₁ < c := (Finset.mem_filter.mp hcT).2.1
      have hc_lt : c < b := (Finset.mem_filter.mp hcT).2.2
      have hleft : |φ c - φ s₁| ≤ M * (c - s₁) :=
        hsingle s₁ c ha1 hc_gt.le hc_lt.le fun t ht htS ↦ by
          have htT : t ∈ T := Finset.mem_filter.mpr ⟨htS, ht.1, ht.2.trans hc_lt⟩
          exact not_le_of_gt ht.2 (Finset.min'_le T t htT)
      have hsub : (S.filter fun t ↦ c < t ∧ t < b) ⊂ T := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨fun t ht ↦ ?_, fun heq ↦ ?_⟩
        · obtain ⟨htS, htc, htb⟩ := Finset.mem_filter.mp ht
          exact Finset.mem_filter.mpr ⟨htS, hc_gt.trans htc, htb⟩
        · have : c ∈ S.filter fun t ↦ c < t ∧ t < b := heq ▸ hcT
          exact lt_irrefl c (Finset.mem_filter.mp this).2.1
      have hright : |φ b - φ c| ≤ M * (b - c) :=
        ih c (ha1.trans hc_gt.le) hc_lt.le
          (Nat.lt_succ_iff.mp ((Finset.card_lt_card hsub).trans_le hcard))
      linarith [abs_sub_le (φ b) (φ c) (φ s₁)]
    · rw [Finset.not_nonempty_iff_eq_empty] at hT
      exact hsingle s₁ b ha1 h1b le_rfl fun t ht htS ↦
        (Finset.notMem_empty t) (hT ▸ Finset.mem_filter.mpr ⟨htS, ht.1, ht.2⟩)

private lemma floor_div_eq_of_mem_Ioo {δ : ℝ} (hδ : 0 < δ) {k : ℤ} {x : ℝ}
    (hx1 : δ * (k : ℝ) < x) (hx2 : x < δ * ((k : ℝ) + 1)) : ⌊x / δ⌋ = k :=
  Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hδ).mpr (by linarith), (div_lt_iff₀ hδ).mpr (by linarith)⟩

private lemma hasDerivAt_iterate_interpWeight {δ : ℝ} (k : ℤ) (i : Fin 5) (m : ℕ) (x : ℝ) :
    HasDerivAt (deriv^[m] (interpWeight δ k i))
      ((deriv^[m + 1] (interpWeight δ k i)) x) x := by
  have hdiff : Differentiable ℝ (deriv^[m] (interpWeight δ k i)) := by
    rw [← iteratedDeriv_eq_iterate]
    exact (contDiff_interpWeight δ k i ⊤).differentiable_iteratedDeriv m (by simp)
  rw [Function.iterate_succ_apply']
  exact (hdiff x).hasDerivAt

private lemma partDeriv_multiPartDeriv_interpOp_of_open_cell {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (f : (Fin d → ℝ) → ℝ) {a : Fin d → ℕ} (ha : ∀ j, a j ≤ 3) (l : Fin d) (z : Fin d → ℝ)
    (hlo : δ * (gridFloor δ z l : ℝ) < z l) (hhi : z l < δ * ((gridFloor δ z l : ℝ) + 1)) :
    partDeriv l (multiPartDeriv a (interpOp δ f)) z =
      ∑ idx : Fin d → Fin 5,
        (∏ r : Fin d, (deriv^[(a + Pi.single (M := fun _ ↦ ℕ) l 1) r]
          (interpWeight δ (gridFloor δ z r) (idx r))) (z r)) *
          f (gridPoint δ (gridFloor δ z + fun r ↦ (idx r : ℤ))) := by
  classical
  let k : Fin d → ℤ := gridFloor δ z
  let ψ : ℝ → ℝ := fun s ↦ ∑ idx : Fin d → Fin 5,
    (deriv^[a l] (interpWeight δ (k l) (idx l))) s *
      ((∏ r ∈ Finset.univ.erase l, (deriv^[a r] (interpWeight δ (k r) (idx r))) (z r)) *
        f (gridPoint δ (k + fun r ↦ (idx r : ℤ))))
  have hev : (fun s ↦ multiPartDeriv a (interpOp δ f) (Function.update z l s)) =ᶠ[𝓝 (z l)] ψ := by
    filter_upwards [Ioo_mem_nhds hlo hhi] with s hs
    have hfl : gridFloor δ (Function.update z l s) = k := by
      ext r; by_cases hrl : r = l
      · subst hrl; simp [k, gridFloor_apply, floor_div_eq_of_mem_Ioo hδ hs.1 hs.2]
      · simp [k, gridFloor_apply, hrl]
    rw [multiPartDeriv_interpOp_eq_sum_of_le_three hδ f ha, hfl]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l), Function.update_self, mul_assoc]
    congr 2
    exact Finset.prod_congr rfl fun r hr ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
  have hderiv : HasDerivAt ψ
      (∑ idx : Fin d → Fin 5,
        (∏ r : Fin d, (deriv^[(a + Pi.single (M := fun _ ↦ ℕ) l 1) r]
          (interpWeight δ (k r) (idx r))) (z r)) *
          f (gridPoint δ (k + fun r ↦ (idx r : ℤ)))) (z l) := by
    have h1 := HasDerivAt.fun_sum fun (idx : Fin d → Fin 5) (_ : idx ∈ Finset.univ) ↦
      (hasDerivAt_iterate_interpWeight (δ := δ) (k l) (idx l) (a l) (z l)).mul_const
        ((∏ r ∈ Finset.univ.erase l, (deriv^[a r] (interpWeight δ (k r) (idx r))) (z r)) *
          f (gridPoint δ (k + fun r ↦ (idx r : ℤ))))
    refine h1.congr_deriv (Finset.sum_congr rfl fun idx _ ↦ ?_)
    rw [← mul_assoc]; congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
    simp only [Pi.add_apply, Pi.single_eq_same]
    congr 1
    exact Finset.prod_congr rfl fun r hr ↦ by
      simp [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hr)]
  rw [partDeriv_def, hev.deriv_eq, hderiv.deriv]

/-- Segment mean-value theorem for third partial derivatives of `interpOp`: if all 4th-order
partial derivatives along the open segment `(u, u + θ(y - u))` are bounded by `M`, then
$|D^{\bm{a}}(Af)(\bm{u} + \theta(\bm{y} - \bm{u})) - D^{\bm{a}}(Af)(\bm{u})| \le
M \|\bm{y} - \bm{u}\|_1$. -/
theorem abs_multiPartDeriv_interpOp_segment_sub_le {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (f : (Fin d → ℝ) → ℝ) {a : Fin d → ℕ} (ha : multiIdxOrder a = 3)
    (u y : Fin d → ℝ) {θ M : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hM : 0 ≤ M)
    (hbd : ∀ t ∈ Set.Ioo (0 : ℝ) θ, ∀ l : Fin d,
      |partDeriv l (multiPartDeriv a (interpOp δ f)) (u + t • (y - u))| ≤ M) :
    |multiPartDeriv a (interpOp δ f) (u + θ • (y - u)) -
        multiPartDeriv a (interpOp δ f) u| ≤ M * vecL1Norm (y - u) := by
  classical
  let v : Fin d → ℝ := y - u
  let φ : ℝ → ℝ := fun t ↦ multiPartDeriv a (interpOp δ f) (u + t • v)
  have ha_le : ∀ r, a r ≤ 3 := fun r ↦ (apply_le_multiIdxOrder a r).trans_eq ha
  have hφ_cont : Continuous φ :=
    ((contDiff_multiPartDeriv_of_le (m := 0) (by rw [ha]; norm_num)
      (contDiff_three_interpOp hδ f)).continuous).comp
      (continuous_const.add (continuous_id.smul continuous_const))
  let lo : Fin d → ℤ := fun r ↦ min ⌊u r / δ⌋ ⌊y r / δ⌋ - 1
  let hi : Fin d → ℤ := fun r ↦ max ⌊u r / δ⌋ ⌊y r / δ⌋ + 1
  let S : Finset ℝ :=
    (Finset.univ.biUnion fun r : Fin d ↦
      (Finset.Icc (lo r) (hi r)).image fun k : ℤ ↦ (δ * (k : ℝ) - u r) / v r).filter
      fun t ↦ 0 < t ∧ t < θ
  have hno_cross : ∀ t ∈ Set.Ioo (0 : ℝ) θ, t ∉ S → ∀ (r : Fin d), v r ≠ 0 →
      ∀ k : ℤ, u r + t * v r ≠ δ * (k : ℝ) := fun t ht htS r hvr k heq ↦ by
    have ht1 : t < 1 := lt_of_lt_of_le ht.2 hθ.2
    have hconv : u r + t * v r = (1 - t) * u r + t * y r := by simp [v]; ring
    have hmin_le : min (u r) (y r) ≤ δ * (k : ℝ) := by
      rw [← heq, hconv]; nlinarith [min_le_left (u r) (y r), min_le_right (u r) (y r), ht.1, ht1]
    have hle_max : δ * (k : ℝ) ≤ max (u r) (y r) := by
      rw [← heq, hconv]; nlinarith [le_max_left (u r) (y r), le_max_right (u r) (y r), ht.1, ht1]
    have hk_lo : lo r ≤ k := by
      have h1 : (min ⌊u r / δ⌋ ⌊y r / δ⌋ : ℝ) ≤ min (u r) (y r) / δ := by
        rw [le_div_iff₀ hδ]
        exact le_min
          ((mul_le_mul_of_nonneg_right (min_le_left _ _) hδ.le).trans
            ((le_div_iff₀ hδ).mp (Int.floor_le _)))
          ((mul_le_mul_of_nonneg_right (min_le_right _ _) hδ.le).trans
            ((le_div_iff₀ hδ).mp (Int.floor_le _)))
      have h2 : min (u r) (y r) / δ ≤ (k : ℝ) := (div_le_iff₀ hδ).mpr (by linarith)
      have h3 : min ⌊u r / δ⌋ ⌊y r / δ⌋ ≤ k := by exact_mod_cast h1.trans h2
      dsimp [lo]; omega
    have hk_hi : k ≤ hi r := by
      have h1 : (k : ℝ) ≤ max (u r) (y r) / δ := (le_div_iff₀ hδ).mpr (by linarith)
      have h2 : max (u r) (y r) / δ < (max ⌊u r / δ⌋ ⌊y r / δ⌋ : ℝ) + 1 := by
        rw [div_lt_iff₀ hδ]
        exact max_lt
          (((div_lt_iff₀ hδ).mp (Int.lt_floor_add_one (u r / δ))).trans_le
            (mul_le_mul_of_nonneg_right
              (by linarith [le_max_left (⌊u r / δ⌋ : ℝ) ⌊y r / δ⌋]) hδ.le))
          (((div_lt_iff₀ hδ).mp (Int.lt_floor_add_one (y r / δ))).trans_le
            (mul_le_mul_of_nonneg_right
              (by linarith [le_max_right (⌊u r / δ⌋ : ℝ) ⌊y r / δ⌋]) hδ.le))
      have h3 : k < max ⌊u r / δ⌋ ⌊y r / δ⌋ + 1 := by exact_mod_cast h1.trans_lt h2
      dsimp [hi]; omega
    have ht_eq : (δ * (k : ℝ) - u r) / v r = t := by
      rw [div_eq_iff hvr]; linarith
    exact htS (Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _,
      Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk_lo, hk_hi⟩, ht_eq⟩⟩, ht.1, ht.2⟩)
  have hmvt := abs_sub_le_of_finite_bad hθ.1 hφ_cont.continuousOn (S := S)
    (M := M * vecL1Norm v) fun s₁ s₂ hs₁ h12 hs₂ hdisj t₀ ht₀ ↦ by
    have ht₀_oo : t₀ ∈ Set.Ioo (0 : ℝ) θ := ⟨hs₁.trans_lt ht₀.1, ht₀.2.trans_le hs₂⟩
    let z : Fin d → ℝ := u + t₀ • v
    let k : Fin d → ℤ := gridFloor δ z
    have hcell : ∀ r : Fin d, v r ≠ 0 →
        δ * (k r : ℝ) < z r ∧ z r < δ * ((k r : ℝ) + 1) := fun r hvr ↦ by
      have hle : δ * (k r : ℝ) ≤ z r := mul_gridFloor_le hδ z r
      have hlt : z r < δ * ((k r : ℝ) + 1) := lt_mul_gridFloor_add_one hδ z r
      have hne : z r ≠ δ * (k r : ℝ) := hno_cross t₀ ht₀_oo (hdisj t₀ ht₀) r hvr (k r)
      exact ⟨lt_of_le_of_ne hle hne.symm, hlt⟩
    have hfl_const : ∀ t ∈ Set.Ioo s₁ s₂, gridFloor δ (u + t • v) = k := fun t ht ↦ by
      ext r
      by_cases hvr : v r = 0
      · simp [k, z, gridFloor_apply, hvr]
      · have hopen := hcell r hvr
        simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hopen
        have hlo : δ * (k r : ℝ) < u r + t * v r := by
          by_contra hle; push Not at hle
          let tstar : ℝ := (δ * (k r : ℝ) - u r) / v r
          have hst_eq : u r + tstar * v r = δ * (k r : ℝ) := by
            dsimp [tstar]; field_simp [hvr]; ring
          have hlt_mul : tstar * v r < t₀ * v r := by linarith [hopen.1, hst_eq]
          have hle_mul : t * v r ≤ tstar * v r := by linarith [hle, hst_eq]
          have hbetween : (t ≤ tstar ∧ tstar < t₀) ∨ (t₀ < tstar ∧ tstar ≤ t) := by
            rcases lt_or_gt_of_ne hvr with hneg | hpos
            · right; exact ⟨by nlinarith, by nlinarith⟩
            · left; exact ⟨by nlinarith, by nlinarith⟩
          have htstar_mem : tstar ∈ Set.Ioo s₁ s₂ := by
            rcases hbetween with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ⟨ht.1.trans_le h1, h2.trans ht₀.2⟩
            · exact ⟨ht₀.1.trans h1, h2.trans_lt ht.2⟩
          exact hno_cross tstar ⟨hs₁.trans_lt htstar_mem.1, htstar_mem.2.trans_le hs₂⟩
            (hdisj tstar htstar_mem) r hvr (k r) hst_eq
        have hhi : u r + t * v r < δ * ((k r : ℝ) + 1) := by
          by_contra hge; push Not at hge
          let tstar : ℝ := (δ * ((k r + 1 : ℤ) : ℝ) - u r) / v r
          have hst_eq : u r + tstar * v r = δ * ((k r + 1 : ℤ) : ℝ) := by
            dsimp [tstar]; field_simp [hvr]; ring
          have hcast : ((k r + 1 : ℤ) : ℝ) = (k r : ℝ) + 1 := by push_cast; ring
          have hst_eq' : u r + tstar * v r = δ * ((k r : ℝ) + 1) := hcast ▸ hst_eq
          have hlt_mul : t₀ * v r < tstar * v r := by linarith [hopen.2, hst_eq']
          have hle_mul : tstar * v r ≤ t * v r := by linarith [hge, hst_eq']
          have hbetween : (t ≤ tstar ∧ tstar < t₀) ∨ (t₀ < tstar ∧ tstar ≤ t) := by
            rcases lt_or_gt_of_ne hvr with hneg | hpos
            · left; exact ⟨by nlinarith, by nlinarith⟩
            · right; exact ⟨by nlinarith, by nlinarith⟩
          have htstar_mem : tstar ∈ Set.Ioo s₁ s₂ := by
            rcases hbetween with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ⟨ht.1.trans_le h1, h2.trans ht₀.2⟩
            · exact ⟨ht₀.1.trans h1, h2.trans_lt ht.2⟩
          exact hno_cross tstar ⟨hs₁.trans_lt htstar_mem.1, htstar_mem.2.trans_le hs₂⟩
            (hdisj tstar htstar_mem) r hvr (k r + 1) hst_eq
        simpa [gridFloor_apply] using floor_div_eq_of_mem_Ioo hδ hlo hhi
    let ψ : ℝ → ℝ := fun t ↦ ∑ idx : Fin d → Fin 5,
      (∏ r : Fin d, (deriv^[a r] (interpWeight δ (k r) (idx r))) (u r + t * v r)) *
        f (gridPoint δ (k + fun r ↦ (idx r : ℤ)))
    have hev : φ =ᶠ[𝓝 t₀] ψ := by
      filter_upwards [Ioo_mem_nhds ht₀.1 ht₀.2] with t ht
      simpa [φ, ψ] using
        (hfl_const t ht ▸ multiPartDeriv_interpOp_eq_sum_of_le_three hδ f ha_le (u + t • v))
    have hψ_deriv : HasDerivAt ψ
        (∑ l : Fin d, v l * partDeriv l (multiPartDeriv a (interpOp δ f)) z) t₀ := by
      have hterm (idx : Fin d → Fin 5) :
          HasDerivAt (fun t ↦ (∏ r : Fin d,
              (deriv^[a r] (interpWeight δ (k r) (idx r))) (u r + t * v r)) *
              f (gridPoint δ (k + fun r ↦ (idx r : ℤ))))
            ((∑ l : Fin d, v l * (∏ r : Fin d,
              (deriv^[(a + Pi.single (M := fun _ ↦ ℕ) l 1) r]
                (interpWeight δ (k r) (idx r))) (z r))) *
              f (gridPoint δ (k + fun r ↦ (idx r : ℤ)))) t₀ := by
        have hprod := HasDerivAt.fun_finsetProd (u := Finset.univ)
          fun r (_ : r ∈ Finset.univ) ↦ by
            have hlin : HasDerivAt (fun t ↦ u r + t * v r) (v r) t₀ := by
              simpa using ((hasDerivAt_id t₀).mul_const (v r)).const_add (u r)
            exact (hasDerivAt_iterate_interpWeight (δ := δ) (k r) (idx r) (a r)
              (u r + t₀ * v r)).comp t₀ hlin
        refine (hprod.mul_const _).congr_deriv ?_
        congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
        simp only [Pi.add_apply, Pi.single_eq_same, z, Pi.smul_apply, smul_eq_mul,
          Function.comp_apply]
        have hrest : ∏ r ∈ Finset.univ.erase l,
            (deriv^[a r + Pi.single (M := fun _ ↦ ℕ) l 1 r]
              (interpWeight δ (k r) (idx r))) (u r + t₀ * v r) =
            ∏ r ∈ Finset.univ.erase l,
              (deriv^[a r] (interpWeight δ (k r) (idx r))) (u r + t₀ * v r) :=
          Finset.prod_congr rfl fun r hr ↦ by simp [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hr)]
        rw [hrest]; ring
      have hsum := HasDerivAt.fun_sum fun idx (_ : idx ∈ Finset.univ) ↦ hterm idx
      refine hsum.congr_deriv ?_
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp_rw [mul_assoc]; rw [← Finset.mul_sum]
      by_cases hvl : v l = 0
      · simp [hvl]
      · congr 1
        have hopen := hcell l hvl
        exact (partDeriv_multiPartDeriv_interpOp_of_open_cell hδ f ha_le l z hopen.1 hopen.2).symm
    have hφ_deriv : HasDerivAt φ
        (∑ l : Fin d, v l * partDeriv l (multiPartDeriv a (interpOp δ f)) z) t₀ :=
      hψ_deriv.congr_of_eventuallyEq hev
    refine ⟨hφ_deriv.differentiableAt, ?_⟩
    rw [hφ_deriv.deriv]
    calc |∑ l : Fin d, v l * partDeriv l (multiPartDeriv a (interpOp δ f)) z|
        ≤ ∑ l : Fin d, |v l * partDeriv l (multiPartDeriv a (interpOp δ f)) z| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ l : Fin d, |v l| * M := Finset.sum_le_sum fun l _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hbd t₀ ht₀_oo l) (abs_nonneg _)
      _ = M * vecL1Norm v := by rw [← Finset.sum_mul, mul_comm, vecL1Norm_def]
  have h0 : φ 0 = multiPartDeriv a (interpOp δ f) u := by simp [φ]
  have hθ_val : φ θ = multiPartDeriv a (interpOp δ f) (u + θ • (y - u)) := rfl
  rw [h0, hθ_val, sub_zero] at hmvt
  exact hmvt.trans (mul_le_of_le_one_right (mul_nonneg hM (vecL1Norm_nonneg v)) hθ.2)

/-! ### Fourth-order Taylor remainder bound (`\label{eq:v4}`) -/

/-- When $K = 1$, the simplex has dimension $0$, so the third-order Wright–Fisher Taylor remainder
and its spline interpolant vanish identically. -/
theorem interpOp_wfTaylorRem_eq_zero_of_one {N : ℕ} {p : Fin 1 → ℝ}
    (hp_nonneg : ∀ m, 0 ≤ p m) (hp_sum : mutTotal p ≤ 1)
    (F : (Fin 0 → ℝ) → ℝ) (x : Fin 0 → ℝ) :
    interpOp (1 / (N : ℝ)) (wfTaylorRem (le_refl 1) N hp_nonneg hp_sum F) x = 0 := by
  have hrem : wfTaylorRem (le_refl 1) N hp_nonneg hp_sum F = fun _ ↦ 0 := by
    ext u; rw [wfTaylorRem_def]
    simp_rw [show ∀ y : Fin 0 → ℝ, taylor3Rem F u y = 0 from
      fun y ↦ by rw [Subsingleton.elim y u, taylor3Rem_self]]
    simp
  rw [hrem, interpOp_zero]

private lemma multiPartDeriv_three_eq {d : ℕ} {δ : ℝ} (hδ : 0 < δ) (f : (Fin d → ℝ) → ℝ)
    (i j k : Fin d) (w : Fin d → ℝ) :
    partDeriv i (partDeriv j (partDeriv k (interpOp δ f))) w =
      multiPartDeriv (Pi.single k 1 + Pi.single j 1 + Pi.single i 1) (interpOp δ f) w := by
  have hcd : ContDiff ℝ 3 (interpOp δ f) := contDiff_three_interpOp hδ f
  have hk : partDeriv k (interpOp δ f) = multiPartDeriv (Pi.single k 1) (interpOp δ f) :=
    funext fun z ↦ by rw [multiPartDeriv_single, Function.iterate_one]
  have hcd2 : ContDiff ℝ (multiIdxOrder (Pi.single k 1) + 1) (interpOp δ f) :=
    hcd.of_le (by rw [multiIdxOrder_single]; norm_num)
  have hcd3 : ContDiff ℝ (multiIdxOrder (Pi.single k 1 + Pi.single j 1) + 1) (interpOp δ f) :=
    hcd.of_le (by rw [multiIdxOrder_add, multiIdxOrder_single, multiIdxOrder_single]; norm_num)
  rw [hk, partDeriv_multiPartDeriv_of_contDiff hcd2, partDeriv_multiPartDeriv_of_contDiff hcd3]

private lemma abs_taylor3Rem_interior_le {K N : ℕ} (hK : 2 ≤ K) (hN : 0 < N)
    {C4 : ℝ} (hC4 : 0 < C4)
    (hlocal4 : ∀ {δ : ℝ}, 0 < δ → ∀ (f : (Fin (K - 1) → ℝ) → ℝ) {a : Fin (K - 1) → ℕ},
      multiIdxOrder a = 3 → ∀ (l : Fin (K - 1)) (z : Fin (K - 1) → ℝ) {M : ℝ}, 0 ≤ M →
      (∀ (idx : Fin (K - 1) → ℕ),
        (∀ j, idx j + (a + Pi.single (M := fun _ ↦ ℕ) l 1) j ≤ 4) →
        |multiFwdDiff δ (a + Pi.single l 1) f
          (gridPoint δ (gridFloor δ z + fun j ↦ (idx j : ℤ)))| ≤ M) →
      |partDeriv l (multiPartDeriv a (interpOp δ f)) z| ≤ C4 * δ⁻¹ ^ 4 * M)
    (f : (Fin (K - 1) → ℝ) → ℝ) {u y : Fin (K - 1) → ℝ}
    (hu : u ∈ wfSimplexGrid K N) (hy : y ∈ wfSimplexGrid K N)
    (hu_ge : 10 * (K : ℝ) * (Real.sqrt (N : ℝ) - 1) / (N : ℝ) ≤ 1 - ∑ j, u j)
    (hy_gt : 4 * (K : ℝ) / (N : ℝ) < 1 - ∑ j, y j) :
    let δ : ℝ := 1 / (N : ℝ)
    |taylor3Rem (interpOp δ f) u y| ≤
      (1 / 6 : ℝ) * C4 * δ⁻¹ ^ 4 * wfDiffSeminorm K N 4 f *
        ∑ i, ∑ j, ∑ k, ∑ l, |(y i - u i) * (y j - u j) * (y k - u k) * (y l - u l)| := by
  intro δ
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hδ : 0 < δ := one_div_pos.mpr hNpos
  have hu' := mem_closedSimplex_iff.mp (mem_wfSimplexGrid_iff.mp hu).1
  have hy' := mem_closedSimplex_iff.mp (mem_wfSimplexGrid_iff.mp hy).1
  have h4K_lt_N : 4 * (K : ℝ) < (N : ℝ) := by
    have hy_le1 : 1 - ∑ j, y j ≤ 1 := by
      linarith [Finset.sum_nonneg (s := Finset.univ) fun j _ ↦ hy'.1 j]
    exact (div_lt_one hNpos).mp (hy_gt.trans_le hy_le1)
  have h9leN : (9 : ℝ) ≤ (N : ℝ) := by
    have : 4 * K < N := by exact_mod_cast h4K_lt_N
    exact_mod_cast (by omega : 9 ≤ N)
  have hsqrt_ge3 : (3 : ℝ) ≤ Real.sqrt (N : ℝ) :=
    Real.le_sqrt_of_sq_le (by linarith)
  have hu_gt : 4 * (K : ℝ) / (N : ℝ) < 1 - ∑ j, u j := by
    have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
    have h1 : 4 * (K : ℝ) < 10 * (K : ℝ) * (Real.sqrt (N : ℝ) - 1) := by nlinarith
    exact (div_lt_div_of_pos_right h1 hNpos).trans_le hu_ge
  obtain ⟨θ, hθ, hrem⟩ := exists_taylor3Rem_eq_segment (contDiff_three_interpOp hδ f) u y
  let M : ℝ := C4 * δ⁻¹ ^ 4 * wfDiffSeminorm K N 4 f
  have hM : 0 ≤ M := by have := wfDiffSeminorm_nonneg K N 4 f; positivity
  have hdiff_le (i j k : Fin (K - 1)) :
      |partDeriv i (partDeriv j (partDeriv k (interpOp δ f))) (u + θ • (y - u)) -
        partDeriv i (partDeriv j (partDeriv k (interpOp δ f))) u| ≤ M * vecL1Norm (y - u) := by
    let a : Fin (K - 1) → ℕ := Pi.single k 1 + Pi.single j 1 + Pi.single i 1
    have ha : multiIdxOrder a = 3 := by simp [a, multiIdxOrder_add, multiIdxOrder_single]
    simp_rw [multiPartDeriv_three_eq hδ f i j k]
    refine abs_multiPartDeriv_interpOp_segment_sub_le hδ f ha u y hθ hM fun t ht l ↦ ?_
    let z : Fin (K - 1) → ℝ := u + t • (y - u)
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := lt_of_lt_of_le ht.2 hθ.2
    have hz_nonneg (r : Fin (K - 1)) : 0 ≤ z r := by
      have : z r = (1 - t) * u r + t * y r := by simp [z]; ring
      rw [this]; nlinarith [hu'.1 r, hy'.1 r]
    have hz_margin : 4 * (K : ℝ) / (N : ℝ) < 1 - ∑ r, z r := by
      have hsum : 1 - ∑ r, z r = (1 - t) * (1 - ∑ r, u r) + t * (1 - ∑ r, y r) := by
        simp only [z, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
          Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]; ring
      rw [hsum]; nlinarith
    have hgrid_mem : ∀ (idx' : Fin (K - 1) → ℕ), (∀ r, idx' r ≤ 4) →
        gridPoint δ (gridFloor δ z + fun r ↦ (idx' r : ℤ)) ∈ wfSimplexGrid K N := by
      intro idx' hidx'
      rw [mem_wfSimplexGrid_iff, mem_closedSimplex_iff]
      refine ⟨⟨fun r ↦ ?_, ?_⟩, gridPoint_mem_scaledGrid _ _⟩
      · have hfl : (0 : ℝ) ≤ (gridFloor δ z r : ℝ) := by
          rw [gridFloor_apply]; exact_mod_cast Int.floor_nonneg.mpr (div_nonneg (hz_nonneg r) hδ.le)
        simp only [gridPoint_apply, Pi.add_apply, Int.cast_add, Int.cast_natCast]
        exact mul_nonneg hδ.le (add_nonneg hfl (Nat.cast_nonneg _))
      · have hle : ∑ r : Fin (K - 1),
            gridPoint δ (gridFloor δ z + fun r ↦ (idx' r : ℤ)) r ≤
            ∑ r : Fin (K - 1), (z r + 4 * δ) :=
          Finset.sum_le_sum fun r _ ↦ by
            simp only [gridPoint_apply, Pi.add_apply, Int.cast_add, Int.cast_natCast, mul_add]
            refine add_le_add (mul_gridFloor_le hδ z r) ?_
            have h4 : (idx' r : ℝ) ≤ 4 := by exact_mod_cast hidx' r
            nlinarith
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul] at hle
        have hK1 : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
        have h4 : ((K - 1 : ℕ) : ℝ) * (4 * δ) ≤ 4 * (K : ℝ) / (N : ℝ) := by
          rw [hK1]; dsimp [δ]; rw [one_div]; ring_nf
          nlinarith [inv_pos.mpr hNpos]
        linarith
    refine hlocal4 hδ f ha l z (wfDiffSeminorm_nonneg K N 4 f) fun idx' hidx' ↦ ?_
    let a' : Fin (K - 1) → ℕ := a + Pi.single l 1
    have ha'_ord : multiIdxOrder a' = 4 := by simp [a', multiIdxOrder_add, ha, multiIdxOrder_single]
    have hpt1 := hgrid_mem idx' fun r ↦ by have := hidx' r; omega
    have hpt2 : gridPoint δ (gridFloor δ z + fun r ↦ (idx' r : ℤ)) +
        (fun r ↦ (1 / (N : ℝ)) * (a' r : ℝ)) ∈ wfSimplexGrid K N := by
      have heq : gridPoint δ (gridFloor δ z + fun r ↦ (idx' r : ℤ)) +
          (fun r ↦ (1 / (N : ℝ)) * (a' r : ℝ)) =
          gridPoint δ (gridFloor δ z + fun r ↦ ((idx' r + a' r : ℕ) : ℤ)) := by
        ext r; simp [gridPoint_apply, δ]; ring
      rw [heq]; exact hgrid_mem (fun r ↦ idx' r + a' r) hidx'
    exact abs_multiFwdDiff_le_wfDiffSeminorm hN ha'_ord hpt1 hpt2
  rw [hrem, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6)]
  have hsum_le : |∑ i, ∑ j, ∑ k, (y i - u i) * (y j - u j) * (y k - u k) *
        (partDeriv i (partDeriv j (partDeriv k (interpOp δ f))) (u + θ • (y - u)) -
          partDeriv i (partDeriv j (partDeriv k (interpOp δ f))) u)| ≤
      M * ∑ i, ∑ j, ∑ k, ∑ l, |(y i - u i) * (y j - u j) * (y k - u k) * (y l - u l)| := by
    calc _ ≤ ∑ i, ∑ j, ∑ k, |(y i - u i) * (y j - u j) * (y k - u k)| * (M * vecL1Norm (y - u)) :=
          ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _))).trans
            (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hdiff_le i j k) (abs_nonneg _))
      _ = M * ∑ i, ∑ j, ∑ k, ∑ l, |(y i - u i) * (y j - u j) * (y k - u k) * (y l - u l)| := by
          simp_rw [vecL1Norm_def, Pi.sub_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          simp only [abs_mul]; ring
  calc (1 / 6 : ℝ) * |_| ≤ (1 / 6 : ℝ) * (M * _) := mul_le_mul_of_nonneg_left hsum_le (by norm_num)
    _ = _ := by dsimp [M]; ring

private lemma abs_taylor3Rem_global_le {K N : ℕ} (hK : 2 ≤ K) (hN : 0 < N)
    {p : Fin K → ℝ} (hp_pos : ∀ m, 0 < p m) (hp_sum : mutTotal p ≤ 1)
    (h : (Fin (K - 1) → ℝ) → ℝ) {C4 : ℝ} (hC4 : 0 < C4)
    (hlocal4 : ∀ {δ : ℝ}, 0 < δ → ∀ (f : (Fin (K - 1) → ℝ) → ℝ) {a : Fin (K - 1) → ℕ},
      multiIdxOrder a = 3 → ∀ (l : Fin (K - 1)) (z : Fin (K - 1) → ℝ) {M : ℝ}, 0 ≤ M →
      (∀ (idx : Fin (K - 1) → ℕ),
        (∀ j, idx j + (a + Pi.single (M := fun _ ↦ ℕ) l 1) j ≤ 4) →
        |multiFwdDiff δ (a + Pi.single l 1) f
          (gridPoint δ (gridFloor δ z + fun j ↦ (idx j : ℤ)))| ≤ M) →
      |partDeriv l (multiPartDeriv a (interpOp δ f)) z| ≤ C4 * δ⁻¹ ^ 4 * M)
    {u y : Fin (K - 1) → ℝ} (hu : u ∈ wfSimplexGrid K N) (hy : y ∈ wfSimplexGrid K N) :
    let δ : ℝ := 1 / (N : ℝ)
    let f := steinSol (by omega) hN hp_pos hp_sum h
    |taylor3Rem (interpOp δ f) u y| ≤
      16 * C4 * (K : ℝ) ^ 5 * (N : ℝ) ^ 5 * wfDiffSeminorm K N 1 f := by
  intro δ f
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hδ : 0 < δ := one_div_pos.mpr hNpos
  have hδinv : δ⁻¹ = (N : ℝ) := by simp [δ]
  have hB1 : 0 ≤ wfDiffSeminorm K N 1 f := wfDiffSeminorm_nonneg K N 1 f
  have hu' := mem_closedSimplex_iff.mp (mem_wfSimplexGrid_iff.mp hu).1
  have hy' := mem_closedSimplex_iff.mp (mem_wfSimplexGrid_iff.mp hy).1
  have hcoord (r : Fin (K - 1)) : |y r - u r| ≤ 1 := by
    have hu1 : u r ≤ 1 := (Finset.single_le_sum (fun m _ ↦ hu'.1 m) (Finset.mem_univ r)).trans hu'.2
    have hy1 : y r ≤ 1 := (Finset.single_le_sum (fun m _ ↦ hy'.1 m) (Finset.mem_univ r)).trans hy'.2
    rw [abs_le]; constructor <;> linarith [hu'.1 r, hy'.1 r]
  have hKsub : ((K - 1 : ℕ) : ℝ) ≤ (K : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith
  have hL1 : vecL1Norm (y - u) ≤ (K : ℝ) := by
    rw [vecL1Norm_def]
    calc ∑ r : Fin (K - 1), |y r - u r| ≤ ∑ _r : Fin (K - 1), (1 : ℝ) :=
          Finset.sum_le_sum fun r _ ↦ hcoord r
      _ = ((K - 1 : ℕ) : ℝ) := by simp
      _ ≤ (K : ℝ) := hKsub
  obtain ⟨θ, hθ, hrem⟩ := exists_taylor3Rem_eq_segment (contDiff_three_interpOp hδ f) u y
  let M : ℝ := 16 * C4 * (K : ℝ) * (N : ℝ) ^ 5 * wfDiffSeminorm K N 1 f
  have hM : 0 ≤ M := by positivity
  have hdiff_le (i j k : Fin (K - 1)) :
      |partDeriv i (partDeriv j (partDeriv k (interpOp δ f))) (u + θ • (y - u)) -
        partDeriv i (partDeriv j (partDeriv k (interpOp δ f))) u| ≤ M * (K : ℝ) := by
    let a : Fin (K - 1) → ℕ := Pi.single k 1 + Pi.single j 1 + Pi.single i 1
    have ha : multiIdxOrder a = 3 := by simp [a, multiIdxOrder_add, multiIdxOrder_single]
    simp_rw [multiPartDeriv_three_eq hδ f i j k]
    refine (abs_multiPartDeriv_interpOp_segment_sub_le hδ f ha u y hθ hM fun t _ l ↦ ?_).trans
      (mul_le_mul_of_nonneg_left hL1 hM)
    have h4 := hlocal4 hδ f ha l (u + t • (y - u))
      (M := 2 ^ 4 * ((K : ℝ) * (N : ℝ) * wfDiffSeminorm K N 1 f)) (by positivity) fun idx' _ ↦ by
      have ha4 : multiIdxOrder (a + Pi.single l 1) = 4 := by
        simp [multiIdxOrder_add, ha, multiIdxOrder_single]
      rw [← ha4]
      exact abs_multiFwdDiff_le_two_pow_mul fun _ _ ↦
        abs_steinSol_le_mul_wfDiffSeminorm (by omega) hN hp_pos hp_sum h _
    rw [hδinv] at h4; exact h4.trans_eq (by dsimp [M]; ring)
  rw [hrem, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6)]
  have hsum : |∑ i, ∑ j, ∑ k, (y i - u i) * (y j - u j) * (y k - u k) *
        (partDeriv i (partDeriv j (partDeriv k (interpOp δ f))) (u + θ • (y - u)) -
          partDeriv i (partDeriv j (partDeriv k (interpOp δ f))) u)| ≤
      (K : ℝ) ^ 3 * (M * (K : ℝ)) := by
    have h1 : |∑ i, ∑ j, ∑ k, (y i - u i) * (y j - u j) * (y k - u k) *
          (partDeriv i (partDeriv j (partDeriv k (interpOp δ f))) (u + θ • (y - u)) -
            partDeriv i (partDeriv j (partDeriv k (interpOp δ f))) u)| ≤
        ∑ _i : Fin (K - 1), ∑ _j : Fin (K - 1), ∑ _k : Fin (K - 1), (M * (K : ℝ)) :=
      ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun _ _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _))).trans
        (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ by
          rw [abs_mul]
          have hijk : |(y i - u i) * (y j - u j) * (y k - u k)| ≤ 1 := by
            rw [abs_mul, abs_mul]
            exact (mul_le_mul (mul_le_mul (hcoord i) (hcoord j) (abs_nonneg _) zero_le_one)
              (hcoord k) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
          exact (mul_le_mul hijk (hdiff_le i j k) (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have hcube : ((K - 1 : ℕ) : ℝ) * ((K - 1 : ℕ) : ℝ) * ((K - 1 : ℕ) : ℝ) ≤ (K : ℝ) ^ 3 := by
      have hpow : ((K - 1 : ℕ) : ℝ) ^ 3 ≤ (K : ℝ) ^ 3 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hKsub 3
      linarith [show ((K - 1 : ℕ) : ℝ) ^ 3 =
        ((K - 1 : ℕ) : ℝ) * ((K - 1 : ℕ) : ℝ) * ((K - 1 : ℕ) : ℝ) by ring]
    exact h1.trans (by
      rw [← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hcube (by positivity))
  have h16 : (1 / 6 : ℝ) * ((K : ℝ) ^ 3 * (M * (K : ℝ))) ≤ (K : ℝ) ^ 3 * (M * (K : ℝ)) := by
    have : 0 ≤ (K : ℝ) ^ 3 * (M * (K : ℝ)) := by positivity
    linarith
  exact (mul_le_mul_of_nonneg_left hsum (by norm_num)).trans (h16.trans_eq (by dsimp [M]; ring))

/-- Fourth-order Taylor remainder bound (`\label{eq:v4}`): for $K \ge 2$ and
$\bm{x} \in \bar{\nabla}^K_N$, the spline-interpolated third-order Taylor remainder of
$A f_h$ splits into the interior fourth-moment term proportional to
$(2\sqrt{\delta} + \Sigma)^4 \delta^{-4} B_4(f_h)$ and the boundary lower-tail term proportional
to $B_1(f_h)$. -/
theorem exists_abs_interpOp_wfTaylorRem_le {K : ℕ} (hK : 2 ≤ K) :
    ∃ C > 0, ∀ {N : ℕ} (hN : 0 < N) {p : Fin K → ℝ} (hp_pos : ∀ m, 0 < p m)
      (hp_sum : mutTotal p ≤ 1) (h : (Fin (K - 1) → ℝ) → ℝ) {x : Fin (K - 1) → ℝ},
      x ∈ closedTrimmedSimplex K N →
      let δ : ℝ := 1 / (N : ℝ)
      let f := steinSol (by omega) hN hp_pos hp_sum h
      |interpOp δ (wfTaylorRem (by omega) N (fun m ↦ (hp_pos m).le) hp_sum (interpOp δ f)) x| ≤
        C * (2 * Real.sqrt δ + mutTotal p) ^ 4 * δ⁻¹ ^ 4 * wfDiffSeminorm K N 4 f +
        C * wfDiffSeminorm K N 1 f *
          ((N : ℝ) ^ (4 * K + 1) / (mutTotal p - p ⟨K - 1, by omega⟩) ^ (4 * K)) *
          (1 - 10 * (K : ℝ) * (Real.sqrt (N : ℝ) - 1) / (N : ℝ) * (1 - mutTotal p)) ^ N := by
  obtain ⟨Cw, hCw, hweight⟩ := abs_interpWeight_le
  obtain ⟨C4, hC4, hlocal4⟩ := exists_bound_partDeriv_multiPartDeriv_three_local (K - 1)
  obtain ⟨Ctail, hCtail, htail⟩ := exists_pow_five_mul_wfStepLaw_last_tail_le hK
  let Wf : ℝ := 5 ^ (K - 1) * Cw ^ (K - 1)
  let C_A : ℝ := Wf * ((1 / 6 : ℝ) * C4 * (K : ℝ) ^ 4)
  let C_B : ℝ := Wf * (16 * C4 * (K : ℝ) ^ 5 * Ctail)
  let C : ℝ := max C_A C_B
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hC_pos : 0 < C := lt_of_lt_of_le (by dsimp [C_A, Wf]; positivity) (le_max_left _ _)
  refine ⟨C, hC_pos, fun {N} hN {p} hp_pos hp_sum h {x} hx ↦ ?_⟩
  intro δ f
  have hK1 : 1 ≤ K := by omega
  have hp_nonneg : ∀ m, 0 ≤ p m := fun m ↦ (hp_pos m).le
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hδ : 0 < δ := one_div_pos.mpr hNpos
  have hsqrt_δ : 2 * Real.sqrt δ = 2 / Real.sqrt (N : ℝ) := by
    dsimp [δ]; rw [Real.sqrt_div zero_le_one, Real.sqrt_one]; ring
  let Sbad : Set (Fin (K - 1) → ℝ) := {y | 1 - ∑ j, y j ≤ 4 * (K : ℝ) / (N : ℝ)}
  have hSbad_meas : MeasurableSet Sbad :=
    isClosed_Iic.measurableSet.preimage
      (by fun_prop : Continuous fun y : Fin (K - 1) → ℝ ↦ 1 - ∑ j : Fin (K - 1), y j).measurable
  let T1 : ℝ := (1 / 6 : ℝ) * C4 * (K : ℝ) ^ 4 * (2 * Real.sqrt δ + mutTotal p) ^ 4 *
    δ⁻¹ ^ 4 * wfDiffSeminorm K N 4 f
  let T2 : ℝ := 16 * C4 * (K : ℝ) ^ 5 * Ctail * wfDiffSeminorm K N 1 f *
    ((N : ℝ) ^ (4 * K + 1) / (mutTotal p - p ⟨K - 1, by omega⟩) ^ (4 * K)) *
    (1 - 10 * (K : ℝ) * (Real.sqrt (N : ℝ) - 1) / (N : ℝ) * (1 - mutTotal p)) ^ N
  have hrem_u (idx : Fin (K - 1) → Fin 5) :
      |wfTaylorRem hK1 N hp_nonneg hp_sum (interpOp δ f)
        (gridPoint δ (gridFloor δ x + fun r ↦ (idx r : ℤ)))| ≤ T1 + T2 := by
    let u := gridPoint δ (gridFloor δ x + fun r ↦ (idx r : ℤ))
    let μ := wfStepLaw hK1 N hp_nonneg hp_sum u
    have hu : u ∈ wfSimplexGrid K N :=
      gridPoint_add_mem_wfSimplexGrid_of_mem_closedTrimmedSimplex hK1 hN hx
        (idx := fun r ↦ (idx r : ℕ)) fun r ↦ by have := (idx r).2; omega
    have hu_ge : 10 * (K : ℝ) * (Real.sqrt (N : ℝ) - 1) / (N : ℝ) ≤ 1 - ∑ r, u r :=
      one_sub_sum_gridPoint_ge_of_mem_closedTrimmedSimplex hK1 hN hx
        (idx := fun r ↦ (idx r : ℕ)) fun r ↦ by have := (idx r).2; omega
    have hint := fun g : (Fin (K - 1) → ℝ) → ℝ ↦ integrable_wfStepLaw hK1 N hp_nonneg hp_sum u g
    let gA : (Fin (K - 1) → ℝ) → ℝ := fun y ↦
      (1 / 6 : ℝ) * C4 * δ⁻¹ ^ 4 * wfDiffSeminorm K N 4 f *
        ∑ i, ∑ j, ∑ k, ∑ l, |(y i - u i) * (y j - u j) * (y k - u k) * (y l - u l)|
    let gB : (Fin (K - 1) → ℝ) → ℝ :=
      Sbad.indicator fun _ ↦ 16 * C4 * (K : ℝ) ^ 5 * (N : ℝ) ^ 5 * wfDiffSeminorm K N 1 f
    have hpw : ∀ᵐ y ∂μ, |taylor3Rem (interpOp δ f) u y| ≤ gA y + gB y := by
      have hae : ∀ᵐ y ∂μ, y ∈ wfSimplexGrid K N :=
        ae_iff.mpr (wfStepLaw_compl_wfSimplexGrid hK1 hN hp_nonneg hp_sum u)
      filter_upwards [hae] with y hy
      have hgA_nn : 0 ≤ gA y := by
        have := wfDiffSeminorm_nonneg K N 4 f
        exact mul_nonneg (by positivity)
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      by_cases hy_bad : y ∈ Sbad
      · have hB := abs_taylor3Rem_global_le hK hN hp_pos hp_sum h hC4 hlocal4 hu hy
        dsimp only [gB]
        rw [Set.indicator_of_mem hy_bad]
        exact le_add_of_nonneg_of_le hgA_nn hB
      · have hy_gt : 4 * (K : ℝ) / (N : ℝ) < 1 - ∑ j, y j := not_le.mp hy_bad
        have hA := abs_taylor3Rem_interior_le hK hN hC4 hlocal4 f hu hy hu_ge hy_gt
        have hgB_nn : 0 ≤ gB y := by simp [gB, Set.indicator_of_notMem hy_bad]
        exact le_add_of_le_of_nonneg hA hgB_nn
    have hint_le : |wfTaylorRem hK1 N hp_nonneg hp_sum (interpOp δ f) u| ≤
        (∫ y, gA y ∂μ) + (∫ y, gB y ∂μ) := by
      rw [wfTaylorRem_def]
      exact (abs_integral_le_integral_abs).trans
        ((integral_mono_ae (hint _) (hint _) hpw).trans_eq (integral_add (hint _) (hint _)))
    have hIA : ∫ y, gA y ∂μ ≤ T1 := by
      dsimp only [gA, μ]
      rw [integral_const_mul]
      simp_rw [integral_finsetSum _ fun _ _ ↦ hint _, ← wfStepFourthAbs_def]
      have hsum4 : ∑ i : Fin (K - 1), ∑ j : Fin (K - 1), ∑ k : Fin (K - 1), ∑ l : Fin (K - 1),
            wfStepFourthAbs hK1 N hp_nonneg hp_sum i j k l u ≤
          (K : ℝ) ^ 4 * (2 * Real.sqrt δ + mutTotal p) ^ 4 := by
        have h1 := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
          Finset.sum_le_sum (s := Finset.univ) fun j _ ↦
          Finset.sum_le_sum (s := Finset.univ) fun k _ ↦
          Finset.sum_le_sum (s := Finset.univ) fun l _ ↦
            (wfStepFourthAbs_le hK1 hN hp_nonneg hp_sum i j k l (mem_wfSimplexGrid_iff.mp hu).1)
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← hsqrt_δ] at h1
        have hKsub : ((K - 1 : ℕ) : ℝ) ≤ (K : ℝ) := by
          rw [Nat.cast_sub hK1, Nat.cast_one]; linarith
        have hpow : ((K - 1 : ℕ) : ℝ) * ((K - 1 : ℕ) : ℝ) *
            ((K - 1 : ℕ) : ℝ) * ((K - 1 : ℕ) : ℝ) ≤ (K : ℝ) ^ 4 := by
          have : ((K - 1 : ℕ) : ℝ) ^ 4 ≤ (K : ℝ) ^ 4 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hKsub 4
          linarith [show ((K - 1 : ℕ) : ℝ) ^ 4 = ((K - 1 : ℕ) : ℝ) * ((K - 1 : ℕ) : ℝ) *
            ((K - 1 : ℕ) : ℝ) * ((K - 1 : ℕ) : ℝ) by ring]
        exact h1.trans (by
          rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right hpow (by positivity))
      have hB4 : 0 ≤ wfDiffSeminorm K N 4 f := wfDiffSeminorm_nonneg K N 4 f
      exact (mul_le_mul_of_nonneg_left hsum4 (by positivity)).trans_eq (by dsimp [T1]; ring)
    have hIB : ∫ y, gB y ∂μ ≤ T2 := by
      dsimp only [gB]
      rw [integral_indicator hSbad_meas, setIntegral_const, smul_eq_mul, measureReal_def]
      have hB1 : 0 ≤ wfDiffSeminorm K N 1 f := wfDiffSeminorm_nonneg K N 1 f
      have htl := htail hN hp_pos hp_sum hu hu_ge
      calc (μ Sbad).toReal * (16 * C4 * (K : ℝ) ^ 5 * (N : ℝ) ^ 5 * wfDiffSeminorm K N 1 f)
          = 16 * C4 * (K : ℝ) ^ 5 * wfDiffSeminorm K N 1 f *
              ((N : ℝ) ^ 5 * (μ Sbad).toReal) := by ring
        _ ≤ 16 * C4 * (K : ℝ) ^ 5 * wfDiffSeminorm K N 1 f *
              (Ctail * ((N : ℝ) ^ (4 * K + 1) / (mutTotal p - p ⟨K - 1, by omega⟩) ^ (4 * K)) *
                (1 - 10 * (K : ℝ) * (Real.sqrt (N : ℝ) - 1) / (N : ℝ) * (1 - mutTotal p)) ^ N) :=
            mul_le_mul_of_nonneg_left htl (by positivity)
        _ = T2 := by dsimp [T2]; ring
    exact hint_le.trans (add_le_add hIA hIB)
  rw [interpOp_def]
  have hsum : |∑ idx : Fin (K - 1) → Fin 5,
        (∏ r : Fin (K - 1), interpWeight δ (gridFloor δ x r) (idx r) (x r)) *
          wfTaylorRem hK1 N hp_nonneg hp_sum (interpOp δ f)
            (gridPoint δ (gridFloor δ x + fun r ↦ (idx r : ℤ)))| ≤
      Wf * (T1 + T2) := by
    have h1 : |∑ idx : Fin (K - 1) → Fin 5,
          (∏ r : Fin (K - 1), interpWeight δ (gridFloor δ x r) (idx r) (x r)) *
            wfTaylorRem hK1 N hp_nonneg hp_sum (interpOp δ f)
              (gridPoint δ (gridFloor δ x + fun r ↦ (idx r : ℤ)))| ≤
        ∑ _idx : Fin (K - 1) → Fin 5, (Cw ^ (K - 1) * (T1 + T2)) :=
      (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun idx _ ↦ by
        rw [abs_mul, Finset.abs_prod]
        have hw : ∏ r : Fin (K - 1), |interpWeight δ (gridFloor δ x r) (idx r) (x r)| ≤
            Cw ^ (K - 1) :=
          (Finset.prod_le_prod₀ (g := fun _ ↦ Cw) (fun _ _ ↦ abs_nonneg _) fun r _ ↦ by
            rw [gridFloor_apply]; exact hweight hδ (x r) (idx r)).trans_eq (by simp)
        exact mul_le_mul hw (hrem_u idx) (abs_nonneg _) (by positivity)
    exact h1.trans_eq (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
        Finset.prod_const, nsmul_eq_mul, Wf, Nat.cast_pow, Nat.cast_ofNat]; ring)
  have hT1_le : Wf * T1 ≤
      C * (2 * Real.sqrt δ + mutTotal p) ^ 4 * δ⁻¹ ^ 4 * wfDiffSeminorm K N 4 f := by
    have hB4 : 0 ≤ wfDiffSeminorm K N 4 f := wfDiffSeminorm_nonneg K N 4 f
    have hmp : 0 ≤ mutTotal p := mutTotal_nonneg hp_nonneg
    calc Wf * T1
        = C_A * ((2 * Real.sqrt δ + mutTotal p) ^ 4 * δ⁻¹ ^ 4 * wfDiffSeminorm K N 4 f) := by
          dsimp [C_A, T1]; ring
      _ ≤ C * ((2 * Real.sqrt δ + mutTotal p) ^ 4 * δ⁻¹ ^ 4 * wfDiffSeminorm K N 4 f) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ = _ := by ring
  have hT2_le : Wf * T2 ≤ C * wfDiffSeminorm K N 1 f *
      ((N : ℝ) ^ (4 * K + 1) / (mutTotal p - p ⟨K - 1, by omega⟩) ^ (4 * K)) *
      (1 - 10 * (K : ℝ) * (Real.sqrt (N : ℝ) - 1) / (N : ℝ) * (1 - mutTotal p)) ^ N := by
    have hB1 : 0 ≤ wfDiffSeminorm K N 1 f := wfDiffSeminorm_nonneg K N 1 f
    have hdp : 0 < mutTotal p - p ⟨K - 1, by omega⟩ := mutTotal_sub_pos hK hp_pos ⟨K - 1, by omega⟩
    have hbase : 0 ≤ 1 - 10 * (K : ℝ) * (Real.sqrt (N : ℝ) - 1) / (N : ℝ) * (1 - mutTotal p) := by
      have hx_sum := (sum_le_of_mem_closedTrimmedSimplex hx).2
      have hx0 : 0 ≤ ∑ j, x j :=
        Finset.sum_nonneg fun j _ ↦ (sum_le_of_mem_closedTrimmedSimplex hx).1 j
      have h10 : 10 * (K : ℝ) / Real.sqrt (N : ℝ) ≤ 1 := by linarith
      have hle1 : 10 * (K : ℝ) * (Real.sqrt (N : ℝ) - 1) / (N : ℝ) ≤ 1 := by
        have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
        have h1 : 10 * (K : ℝ) * (Real.sqrt (N : ℝ) - 1) ≤ 10 * (K : ℝ) * Real.sqrt (N : ℝ) := by
          nlinarith
        have h2 : 10 * (K : ℝ) * Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
          have := (div_le_one hsqrt_pos).mp h10
          nlinarith [Real.mul_self_sqrt hNpos.le]
        exact (div_le_one hNpos).mpr (h1.trans h2)
      have h1m : 0 ≤ 1 - mutTotal p := sub_nonneg.mpr hp_sum
      have h1m1 : 1 - mutTotal p ≤ 1 := by linarith [mutTotal_nonneg hp_nonneg]
      have hnn : 0 ≤ 10 * (K : ℝ) * (Real.sqrt (N : ℝ) - 1) / (N : ℝ) := by
        have : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hN)
        exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr this)) hNpos.le
      nlinarith
    calc Wf * T2 = C_B * (wfDiffSeminorm K N 1 f *
          ((N : ℝ) ^ (4 * K + 1) / (mutTotal p - p ⟨K - 1, by omega⟩) ^ (4 * K)) *
          (1 - 10 * (K : ℝ) * (Real.sqrt (N : ℝ) - 1) / (N : ℝ) * (1 - mutTotal p)) ^ N) := by
          dsimp [C_B, T2]; ring
      _ ≤ C * (wfDiffSeminorm K N 1 f *
          ((N : ℝ) ^ (4 * K + 1) / (mutTotal p - p ⟨K - 1, by omega⟩) ^ (4 * K)) *
          (1 - 10 * (K : ℝ) * (Real.sqrt (N : ℝ) - 1) / (N : ℝ) * (1 - mutTotal p)) ^ N) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ = _ := by ring
  linarith

/-! ### Exponential decay bound for the boundary tail term -/

/-- Exponential decay of the boundary tail factor in `\label{eq:v4}` under Dirichlet mutation
scaling: for $N > 100 K^2$, the tail factor decays faster than $N^{-5}$. -/
theorem exists_tail_term_le_inv_pow_five {K : ℕ} (hK : 2 ≤ K) {β : Fin K → ℝ}
    (hβ : ∀ m, 0 < β m) :
    ∃ C > 0, ∀ {N : ℕ}, 100 * K ^ 2 < N → mutTotal (dirichletMutProb β N) ≤ 1 →
      ((N : ℝ) ^ (4 * K + 1) /
          (mutTotal (dirichletMutProb β N) - dirichletMutProb β N ⟨K - 1, by omega⟩) ^ (4 * K)) *
        (1 - 10 * (K : ℝ) * (Real.sqrt (N : ℝ) - 1) / (N : ℝ) *
          (1 - mutTotal (dirichletMutProb β N))) ^ N ≤
        C * (1 / (N : ℝ)) ^ 5 := by
  let s : ℝ := ∑ m : Fin K, β m
  let lastIdx : Fin K := ⟨K - 1, by omega⟩
  let d : ℝ := s - β lastIdx
  have hd_pos : 0 < d := by simpa [d, s, mutTotal_def] using mutTotal_sub_pos hK hβ lastIdx
  let N₀ : ℕ := max (100 * K ^ 2) (Nat.ceil s + 1)
  have hN₀_pos : (0 : ℝ) < N₀ := Nat.cast_pos.mpr (by
    have : 0 < 100 * K ^ 2 := by positivity
    exact lt_of_lt_of_le this (le_max_left _ _))
  let M : ℕ := 16 * K + 12
  let C_asymp : ℝ := (2 / d) ^ (4 * K) * ((M.factorial : ℝ) / (2 : ℝ) ^ M)
  let C_fin : ℝ := (2 / d) ^ (4 * K) * (N₀ : ℝ) ^ (8 * K + 6)
  let C : ℝ := max C_asymp C_fin
  have hC_pos : 0 < C := lt_of_lt_of_le (by dsimp [C_fin]; positivity) (le_max_right _ _)
  refine ⟨C, hC_pos, fun {N} hN_gt hp_sum ↦ ?_⟩
  have h400 : 400 < N := by nlinarith
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  have hsqrt_sq : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hNpos.le
  have hsqrt_ge20 : (20 : ℝ) ≤ Real.sqrt (N : ℝ) :=
    Real.le_sqrt_of_sq_le (by
      have h400' : (400 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 400 ≤ N)
      linarith)
  have h10K_lt_sqrt : 10 * (K : ℝ) < Real.sqrt (N : ℝ) := by
    have hsq : (10 * (K : ℝ)) ^ 2 < (N : ℝ) := by
      have : (100 * K ^ 2 : ℕ) < N := hN_gt
      have hcast : ((100 * K ^ 2 : ℕ) : ℝ) < (N : ℝ) := by exact_mod_cast this
      push_cast at hcast; linarith
    have h10K_nn : 0 ≤ 10 * (K : ℝ) := by positivity
    rw [← Real.sqrt_sq h10K_nn]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  let A : ℝ := 1 - 10 * (K : ℝ) * (Real.sqrt (N : ℝ) - 1) / (N : ℝ) *
    (1 - mutTotal (dirichletMutProb β N))
  have h1m_nn : 0 ≤ 1 - mutTotal (dirichletMutProb β N) := sub_nonneg.mpr hp_sum
  have h1m_le1 : 1 - mutTotal (dirichletMutProb β N) ≤ 1 := by
    have : 0 ≤ mutTotal (dirichletMutProb β N) := mutTotal_nonneg fun m ↦ by
      rw [dirichletMutProb_apply]; exact div_nonneg (hβ m).le (by positivity)
    linarith
  have hfrac_nn : 0 ≤ 10 * (K : ℝ) * (Real.sqrt (N : ℝ) - 1) / (N : ℝ) :=
    div_nonneg (mul_nonneg (by positivity) (by linarith)) hNpos.le
  have hfrac_lt1 : 10 * (K : ℝ) * (Real.sqrt (N : ℝ) - 1) / (N : ℝ) < 1 := by
    rw [div_lt_one hNpos]; nlinarith [Real.mul_self_sqrt hNpos.le]
  have hA_pos : 0 < A := by dsimp [A]; nlinarith
  have hA_le1 : A ≤ 1 := by dsimp [A]; nlinarith
  have hdiff_eq : mutTotal (dirichletMutProb β N) - dirichletMutProb β N lastIdx =
      d / (2 * (N : ℝ)) := by
    rw [mutTotal_dirichletMutProb, dirichletMutProb_apply, ← sub_div]
  have hpref : (N : ℝ) ^ (4 * K + 1) / (d / (2 * (N : ℝ))) ^ (4 * K) =
      (2 / d) ^ (4 * K) * (N : ℝ) ^ (8 * K + 1) := by
    rw [div_pow, div_div_eq_mul_div, mul_pow]
    have h1 : (N : ℝ) ^ (4 * K + 1) * (N : ℝ) ^ (4 * K) = (N : ℝ) ^ (8 * K + 1) := by
      rw [← pow_add]; congr 1; omega
    calc (N : ℝ) ^ (4 * K + 1) * ((2 : ℝ) ^ (4 * K) * (N : ℝ) ^ (4 * K)) / d ^ (4 * K)
        = (2 : ℝ) ^ (4 * K) / d ^ (4 * K) * ((N : ℝ) ^ (4 * K + 1) * (N : ℝ) ^ (4 * K)) := by ring
      _ = (2 / d) ^ (4 * K) * (N : ℝ) ^ (8 * K + 1) := by rw [div_pow, h1]
  rw [hdiff_eq, hpref]
  have hgoal : (2 / d) ^ (4 * K) * (N : ℝ) ^ (8 * K + 6) * A ^ N ≤ C := by
    by_cases hN_le : N ≤ N₀
    · have hAN : A ^ N ≤ 1 := pow_le_one₀ hA_pos.le hA_le1
      have hNpow : (N : ℝ) ^ (8 * K + 6) ≤ (N₀ : ℝ) ^ (8 * K + 6) :=
        pow_le_pow_left₀ hNpos.le (by exact_mod_cast hN_le) _
      calc (2 / d) ^ (4 * K) * (N : ℝ) ^ (8 * K + 6) * A ^ N
          ≤ (2 / d) ^ (4 * K) * (N₀ : ℝ) ^ (8 * K + 6) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hNpow (by positivity)) hAN
              (pow_nonneg hA_pos.le N) (by positivity)
        _ = C_fin := mul_one _
        _ ≤ C := le_max_right _ _
    · have hN_gt_N₀ : N₀ < N := Nat.lt_of_not_ge hN_le
      have hs_lt_N : s < (N : ℝ) := by
        have h1 : Nat.ceil s + 1 ≤ N₀ := le_max_right _ _
        have h2 : (Nat.ceil s : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : Nat.ceil s < N)
        exact (Nat.le_ceil s).trans_lt h2
      have h1m_ge : (1 / 2 : ℝ) ≤ 1 - mutTotal (dirichletMutProb β N) := by
        rw [mutTotal_dirichletMutProb]
        have : s / (2 * (N : ℝ)) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith
      have hK_ge2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      have hsqrt_sub : Real.sqrt (N : ℝ) / 2 ≤ Real.sqrt (N : ℝ) - 1 := by linarith
      have hA_le : A ≤ 1 - 2 / Real.sqrt (N : ℝ) := by
        have h1 : 10 * (K : ℝ) * (Real.sqrt (N : ℝ) - 1) ≥ 10 * 2 * (Real.sqrt (N : ℝ) / 2) := by
          nlinarith
        have h2 : 10 * (K : ℝ) * (Real.sqrt (N : ℝ) - 1) / (N : ℝ) *
            (1 - mutTotal (dirichletMutProb β N)) ≥
            (10 * Real.sqrt (N : ℝ) / (N : ℝ)) * (1 / 2) := by
          have hdiv : 10 * Real.sqrt (N : ℝ) / (N : ℝ) ≤
              10 * (K : ℝ) * (Real.sqrt (N : ℝ) - 1) / (N : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) hNpos.le
          exact mul_le_mul hdiv h1m_ge (by norm_num) hfrac_nn
        have h3 : (10 * Real.sqrt (N : ℝ) / (N : ℝ)) * (1 / 2) = 5 / Real.sqrt (N : ℝ) := by
          field_simp [hNpos.ne', hsqrt_pos.ne']; nlinarith [hsqrt_sq]
        have h4 : 2 / Real.sqrt (N : ℝ) ≤ 5 / Real.sqrt (N : ℝ) :=
          div_le_div_of_nonneg_right (by norm_num) hsqrt_pos.le
        dsimp [A]; linarith
      let y : ℝ := 2 * Real.sqrt (N : ℝ)
      have hy_pos : 0 < y := by positivity
      have hAN_exp : A ^ N ≤ Real.exp (-y) := by
        have h1 : A ≤ Real.exp (-(2 / Real.sqrt (N : ℝ))) :=
          hA_le.trans (by linarith [Real.add_one_le_exp (-(2 / Real.sqrt (N : ℝ)))])
        refine (pow_le_pow_left₀ hA_pos.le h1 N).trans_eq ?_
        rw [← Real.exp_nat_mul]; congr 1
        dsimp [y]; field_simp [hsqrt_pos.ne']; nlinarith [hsqrt_sq]
      have hy_exp : y ^ M * Real.exp (-y) ≤ (M.factorial : ℝ) :=
        (mul_le_mul_of_nonneg_right ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos M))).mp
          (Real.pow_div_factorial_le_exp y hy_pos.le M)) (Real.exp_pos _).le).trans_eq (by
          rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul])
      have hyM_eq : y ^ M = (2 : ℝ) ^ M * (N : ℝ) ^ (8 * K + 6) := by
        have hM2 : M = 2 * (8 * K + 6) := by dsimp [M]; omega
        rw [hM2, pow_mul, pow_mul]
        have hy2 : y ^ 2 = (2 : ℝ) ^ 2 * (N : ℝ) := by dsimp [y]; rw [mul_pow, hsqrt_sq]
        rw [hy2, mul_pow]
      have hN_exp : (N : ℝ) ^ (8 * K + 6) * A ^ N ≤ (M.factorial : ℝ) / (2 : ℝ) ^ M := by
        calc (N : ℝ) ^ (8 * K + 6) * A ^ N
            ≤ (N : ℝ) ^ (8 * K + 6) * Real.exp (-y) :=
              mul_le_mul_of_nonneg_left hAN_exp (by positivity)
          _ = y ^ M * Real.exp (-y) / (2 : ℝ) ^ M := by
              rw [hyM_eq, mul_assoc, mul_div_cancel_left₀ _ (by positivity)]
          _ ≤ (M.factorial : ℝ) / (2 : ℝ) ^ M :=
              div_le_div_of_nonneg_right hy_exp (by positivity)
      calc (2 / d) ^ (4 * K) * (N : ℝ) ^ (8 * K + 6) * A ^ N
          = (2 / d) ^ (4 * K) * ((N : ℝ) ^ (8 * K + 6) * A ^ N) := by ring
        _ ≤ C_asymp := mul_le_mul_of_nonneg_left hN_exp (by positivity)
        _ ≤ C := le_max_left _ _
  have hN5_pos : (0 : ℝ) < (N : ℝ) ^ 5 := pow_pos hNpos 5
  calc (2 / d) ^ (4 * K) * (N : ℝ) ^ (8 * K + 1) * A ^ N
      = ((2 / d) ^ (4 * K) * (N : ℝ) ^ (8 * K + 6) * A ^ N) * (1 / (N : ℝ)) ^ 5 := by
        rw [one_div, inv_pow, ← div_eq_mul_inv, eq_div_iff hN5_pos.ne']
        have : (N : ℝ) ^ (8 * K + 1) * (N : ℝ) ^ 5 = (N : ℝ) ^ (8 * K + 6) := by
          rw [← pow_add]
        linear_combination (2 / d) ^ (4 * K) * A ^ N * this
    _ ≤ C * (1 / (N : ℝ)) ^ 5 := mul_le_mul_of_nonneg_right hgoal (by positivity)

/-! ### Drift–diffusion mismatch bound (`\label{eq:egstep}`) -/

/-- Drift–diffusion mismatch bound (`\label{eq:egstep}`): under Dirichlet mutation scaling
$p_m = \beta_m / (2 N)$, the first-order drift terms of the discrete Wright–Fisher generator and
$\delta\,\mathcal{G}_{\bm{Z}}$ cancel identically, and the second-order diffusion discrepancy on
$\bar{\nabla}^K_N$ is bounded by $C(\bm{\beta}, K)\, B_2(f)$. -/
theorem exists_abs_drift_diff_sub_dirichletGenerator_le {K : ℕ} (hK : 1 ≤ K) {β : Fin K → ℝ}
    (hβ : ∀ m, 0 < β m) :
    ∃ C > 0, ∀ {N : ℕ}, 0 < N → mutTotal (dirichletMutProb β N) ≤ 1 →
      ∀ (f : (Fin (K - 1) → ℝ) → ℝ) {x : Fin (K - 1) → ℝ},
        x ∈ closedTrimmedSimplex K N →
        let δ : ℝ := 1 / (N : ℝ)
        let p := dirichletMutProb β N
        |(∑ i : Fin (K - 1), wfDriftPoly p i x * partDeriv i (interpOp δ f) x) +
          (1 / 2 : ℝ) * (∑ i : Fin (K - 1), ∑ j : Fin (K - 1),
            wfDiffPoly N p i j x * partDeriv i (partDeriv j (interpOp δ f)) x) -
          δ * dirichletGenerator β (interpOp δ f) x| ≤
          C * wfDiffSeminorm K N 2 f := by
  let s : ℝ := ∑ m : Fin K, β m
  have hs_pos : 0 < s := Finset.sum_pos (fun m _ ↦ hβ m) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨Cd, hCd, hderiv⟩ := exists_bound_multiPartDeriv_interpOp (K - 1)
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  let C : ℝ := (1 / 2 : ℝ) * (K : ℝ) ^ 2 * (s ^ 2 / 4 + s) * Cd
  refine ⟨C, by positivity, fun {N} hN _hp_sum f {x} hx ↦ ?_⟩
  intro δ p
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hδ : 0 < δ := one_div_pos.mpr hNpos
  have hδ_le1 : δ ≤ 1 := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    exact (div_le_one hNpos).mpr this
  have hx_simp : x ∈ closedSimplex (K - 1) := closedTrimmedSimplex_subset_closedSimplex K N hx
  have hx' := mem_closedSimplex_iff.mp hx_simp
  have hx_le1 (i : Fin (K - 1)) : x i ≤ 1 :=
    (Finset.single_le_sum (fun r _ ↦ hx'.1 r) (Finset.mem_univ i)).trans hx'.2
  have hp_nonneg : ∀ m, 0 ≤ p m := fun m ↦ by
    dsimp [p]; rw [dirichletMutProb_apply]; exact div_nonneg (hβ m).le (by positivity)
  have hmut : mutTotal p = s * δ / 2 := by
    dsimp [p, δ, s]; rw [mutTotal_dirichletMutProb]; ring
  have hdrift_eq (i : Fin (K - 1)) :
      wfDriftPoly p i x = δ * ((1 / 2 : ℝ) * (β ⟨i.1, by omega⟩ - s * x i)) := by
    rw [wfDriftPoly_apply, wfBarCoord_apply, hmut]
    dsimp [p, δ]; rw [dirichletMutProb_apply]; ring
  have hcancel :
      (∑ i : Fin (K - 1), wfDriftPoly p i x * partDeriv i (interpOp δ f) x) +
        (1 / 2 : ℝ) * (∑ i : Fin (K - 1), ∑ j : Fin (K - 1),
          wfDiffPoly N p i j x * partDeriv i (partDeriv j (interpOp δ f)) x) -
        δ * dirichletGenerator β (interpOp δ f) x =
      (1 / 2 : ℝ) * ∑ i : Fin (K - 1), ∑ j : Fin (K - 1),
        (wfDiffPoly N p i j x - δ * (x i * ((if i = j then (1 : ℝ) else 0) - x j))) *
          partDeriv i (partDeriv j (interpOp δ f)) x := by
    rw [dirichletGenerator_def]
    have h1 : ∑ i : Fin (K - 1), wfDriftPoly p i x * partDeriv i (interpOp δ f) x =
        δ * ((1 / 2 : ℝ) * ∑ i : Fin (K - 1),
          (β ⟨i.1, by omega⟩ - s * x i) * partDeriv i (interpOp δ f) x) := by
      simp_rw [hdrift_eq, mul_assoc, ← Finset.mul_sum]
    rw [h1, mul_add, mul_add]
    have h2 : δ * ((1 / 2 : ℝ) * ∑ i : Fin (K - 1), ∑ j : Fin (K - 1),
          x i * ((if i = j then (1 : ℝ) else 0) - x j) *
            partDeriv i (partDeriv j (interpOp δ f)) x) =
        (1 / 2 : ℝ) * ∑ i : Fin (K - 1), ∑ j : Fin (K - 1),
          δ * (x i * ((if i = j then (1 : ℝ) else 0) - x j)) *
            partDeriv i (partDeriv j (interpOp δ f)) x := by
      rw [mul_left_comm]; congr 1
      simp_rw [Finset.mul_sum, mul_assoc]
    rw [h2]
    have hsub : (1 / 2 : ℝ) * ∑ i : Fin (K - 1), ∑ j : Fin (K - 1),
          wfDiffPoly N p i j x * partDeriv i (partDeriv j (interpOp δ f)) x -
        (1 / 2 : ℝ) * ∑ i : Fin (K - 1), ∑ j : Fin (K - 1),
          δ * (x i * ((if i = j then (1 : ℝ) else 0) - x j)) *
            partDeriv i (partDeriv j (interpOp δ f)) x =
        (1 / 2 : ℝ) * ∑ i : Fin (K - 1), ∑ j : Fin (K - 1),
          (wfDiffPoly N p i j x - δ * (x i * ((if i = j then (1 : ℝ) else 0) - x j))) *
            partDeriv i (partDeriv j (interpOp δ f)) x := by
      rw [← mul_sub]; congr 1
      simp_rw [← Finset.sum_sub_distrib, ← sub_mul]
    dsimp only [s]; linarith
  have hcoef (i j : Fin (K - 1)) :
      |wfDiffPoly N p i j x - δ * (x i * ((if i = j then (1 : ℝ) else 0) - x j))| ≤
        (s ^ 2 / 4 + s) * δ ^ 2 := by
    let bi := wfBarCoord p x i
    let bj := wfBarCoord p x j
    let dij : ℝ := if i = j then 1 else 0
    have hbi : |bi| ≤ s * δ / 2 := hmut ▸ abs_wfBarCoord_le hp_nonneg hx_simp i
    have hbj : |bj| ≤ s * δ / 2 := hmut ▸ abs_wfBarCoord_le hp_nonneg hx_simp j
    have hdij : |dij - x j| ≤ 1 := by
      dsimp [dij]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith [hx'.1 j, hx_le1 j]
    have hrew : wfDiffPoly N p i j x - δ * (x i * (dij - x j)) =
        (1 - δ) * (bi * bj) + δ * (x i * bj) - δ * (bi * (dij - x j)) := by
      rw [wfDiffPoly_apply]; dsimp [bi, bj, dij, δ]; ring
    rw [hrew]
    have h1 : |(1 - δ) * (bi * bj)| ≤ (s ^ 2 / 4) * δ ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hδ_le1), abs_mul]
      have hprod : |bi| * |bj| ≤ (s * δ / 2) * (s * δ / 2) :=
        mul_le_mul hbi hbj (abs_nonneg _) (by positivity)
      exact (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (by linarith)).trans (hprod.trans_eq (by ring))
    have h2 : |δ * (x i * bj)| ≤ (s / 2) * δ ^ 2 := by
      rw [abs_mul, abs_of_pos hδ, abs_mul, abs_of_nonneg (hx'.1 i)]
      have : x i * |bj| ≤ 1 * (s * δ / 2) :=
        mul_le_mul (hx_le1 i) hbj (abs_nonneg _) zero_le_one
      exact (mul_le_mul_of_nonneg_left this hδ.le).trans_eq (by ring)
    have h3 : |δ * (bi * (dij - x j))| ≤ (s / 2) * δ ^ 2 := by
      rw [abs_mul, abs_of_pos hδ, abs_mul]
      have : |bi| * |dij - x j| ≤ (s * δ / 2) * 1 :=
        mul_le_mul hbi hdij (abs_nonneg _) (by positivity)
      exact (mul_le_mul_of_nonneg_left this hδ.le).trans_eq (by ring)
    have htri : |((1 - δ) * (bi * bj) + δ * (x i * bj)) - δ * (bi * (dij - x j))| ≤
        |(1 - δ) * (bi * bj)| + |δ * (x i * bj)| + |δ * (bi * (dij - x j))| :=
      (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    linarith
  have hpd2 (i j : Fin (K - 1)) :
      |partDeriv i (partDeriv j (interpOp δ f)) x| ≤ Cd * δ⁻¹ ^ 2 * wfDiffSeminorm K N 2 f := by
    let a : Fin (K - 1) → ℕ := Pi.single j 1 + Pi.single i 1
    have ha_ord : multiIdxOrder a = 2 := by simp [a, multiIdxOrder_add, multiIdxOrder_single]
    have heq : partDeriv i (partDeriv j (interpOp δ f)) x =
        multiPartDeriv a (interpOp δ f) x := by
      have hj : partDeriv j (interpOp δ f) = multiPartDeriv (Pi.single j 1) (interpOp δ f) :=
        funext fun w ↦ by rw [multiPartDeriv_single, Function.iterate_one]
      rw [hj, partDeriv_multiPartDeriv_of_contDiff
        ((contDiff_three_interpOp hδ f).of_le (by rw [multiIdxOrder_single]; norm_num))]
    rw [heq]
    have hbound := hderiv hδ f a (by omega) x (wfDiffSeminorm_nonneg K N 2 f) fun idx hidx ↦ by
      have hpt1 := gridPoint_add_mem_wfSimplexGrid_of_mem_closedTrimmedSimplex hK hN hx
        (idx := idx) fun r ↦ by have := hidx r; omega
      have hpt2 : gridPoint δ (gridFloor δ x + fun r ↦ (idx r : ℤ)) +
          (fun r ↦ (1 / (N : ℝ)) * (a r : ℝ)) ∈ wfSimplexGrid K N := by
        have hadd : gridPoint δ (gridFloor δ x + fun r ↦ (idx r : ℤ)) +
            (fun r ↦ (1 / (N : ℝ)) * (a r : ℝ)) =
            gridPoint δ (gridFloor δ x + fun r ↦ ((idx r + a r : ℕ) : ℤ)) := by
          ext r; simp [gridPoint_apply, δ]; ring
        rw [hadd]
        exact gridPoint_add_mem_wfSimplexGrid_of_mem_closedTrimmedSimplex hK hN hx
          (idx := fun r ↦ idx r + a r) fun r ↦ by have := hidx r; omega
      exact abs_multiFwdDiff_le_wfDiffSeminorm hN ha_ord hpt1 hpt2
    rwa [ha_ord] at hbound
  rw [hcancel, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hB2 : 0 ≤ wfDiffSeminorm K N 2 f := wfDiffSeminorm_nonneg K N 2 f
  have hsum : |∑ i : Fin (K - 1), ∑ j : Fin (K - 1),
        (wfDiffPoly N p i j x - δ * (x i * ((if i = j then (1 : ℝ) else 0) - x j))) *
          partDeriv i (partDeriv j (interpOp δ f)) x| ≤
      (K : ℝ) ^ 2 * ((s ^ 2 / 4 + s) * Cd * wfDiffSeminorm K N 2 f) := by
    have h1 : |∑ i : Fin (K - 1), ∑ j : Fin (K - 1),
          (wfDiffPoly N p i j x - δ * (x i * ((if i = j then (1 : ℝ) else 0) - x j))) *
            partDeriv i (partDeriv j (interpOp δ f)) x| ≤
        ∑ _i : Fin (K - 1), ∑ _j : Fin (K - 1),
          ((s ^ 2 / 4 + s) * Cd * wfDiffSeminorm K N 2 f) :=
      ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)).trans
        (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]
          refine (mul_le_mul (hcoef i j) (hpd2 i j) (abs_nonneg _) (by positivity)).trans_eq ?_
          have hδcancel : δ ^ 2 * δ⁻¹ ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hδ.ne', one_pow]
          linear_combination ((s ^ 2 / 4 + s) * Cd * wfDiffSeminorm K N 2 f) * hδcancel)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have hKsub : ((K - 1 : ℕ) : ℝ) ≤ (K : ℝ) := by rw [Nat.cast_sub hK, Nat.cast_one]; linarith
    have hsq : ((K - 1 : ℕ) : ℝ) * ((K - 1 : ℕ) : ℝ) ≤ (K : ℝ) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (K - 1)]
    exact h1.trans (by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hsq (by positivity))
  exact (mul_le_mul_of_nonneg_left hsum (by norm_num)).trans_eq (by dsimp [C]; ring)

end Papers.arxiv_2312_10831
