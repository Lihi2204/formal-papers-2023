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

public import Papers.arxiv_2312_10831.InterpolatorStencil

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Box-Lipschitz Regularity, Product Rule, and One-Dimensional Taylor Remainder

Formalization of the box-Lipschitz regularity of third partial derivatives
(`\label{lem:lipschitz}`), discrete product rule (`\label{lem:productrule}`), and one-dimensional
absolutely continuous fundamental theorem of calculus and Taylor remainder bounds on the
box-Lipschitz class $\mathcal{D}^d$ for the degree-7 Hermite spline interpolator
(`arXiv:2312.10831v1`, `Prelimit_WF.tex`), proved entirely under
standard Lean axioms.

## Main declarations

- **Box-Lipschitz regularity of $D^{\bm{a}} Af$ (`\label{lem:lipschitz}`)**:
  `piecewise_abs_sub_le_of_deriv_le`, `multiPartDeriv_interpOp_mem_boxLipschitzClass`.
- **Discrete product rule for $A(fg)$ (`\label{lem:productrule}`)**:
  `exists_interpOp_mul_error_bound`, `exists_interpOp_mul_error_sSup`,
  `exists_interpOp_mul_decomp`.
- **One-dimensional `boxLipschitzClass` FTC and Taylor remainder**:
  `abs_update_sub_le_of_mem_boxLipschitzClass`, `abs_taylor_sub_le_of_boxLipschitzClass`.

## Source correspondence

- `Prelimit_WF.tex` (`arXiv:2312.10831v1`): Appendix A
  (`\label{lem:lipschitz}`, `\label{lem:productrule}`).
-/

public section

noncomputable section

open MeasureTheory Set

namespace Papers.arxiv_2312_10831

/-! ### Piecewise 1D MVT and box-Lipschitz regularity of `D^a (A f)` -/

/-- One-dimensional piecewise mean-value inequality: if `φ : ℝ → ℝ` is continuous on `[u, v]` and
differentiable with `|deriv φ t| ≤ M` on every open grid cell `(δ k, δ (k + 1))` intersecting
`(u, v)`, then `|φ v - φ u| ≤ M * |v - u|`. -/
theorem piecewise_abs_sub_le_of_deriv_le {δ : ℝ} (hδ : 0 < δ) {φ : ℝ → ℝ} {u v M : ℝ}
    (hcont : ContinuousOn φ (Set.uIcc u v))
    (hderiv : ∀ (k : ℤ) (t : ℝ), t ∈ Set.uIoo u v →
      δ * (k : ℝ) < t → t < δ * ((k : ℝ) + 1) →
      DifferentiableAt ℝ φ t ∧ |deriv φ t| ≤ M) :
    |φ v - φ u| ≤ M * |v - u| := by
  have hfl_le : ∀ r : ℝ, δ * (⌊r / δ⌋ : ℝ) ≤ r := fun r ↦ by
    rw [mul_comm, ← le_div_iff₀ hδ]; exact Int.floor_le _
  have hfl_lt : ∀ r : ℝ, r < δ * ((⌊r / δ⌋ : ℝ) + 1) := fun r ↦ by
    rw [mul_comm, ← div_lt_iff₀ hδ]; exact Int.lt_floor_add_one _
  have hcell : ∀ a b : ℝ, a < b → Set.Icc a b ⊆ Set.uIcc u v →
      (∃ k : ℤ, δ * (k : ℝ) ≤ a ∧ b ≤ δ * ((k : ℝ) + 1)) →
      |φ b - φ a| ≤ M * (b - a) := fun a b hab hsub ⟨k, hak, hbk⟩ ↦ by
    have hsub_oo : Set.Ioo a b ⊆ Set.uIoo u v := fun t ht ↦
      ⟨lt_of_le_of_lt (hsub (Set.left_mem_Icc.mpr hab.le)).1 ht.1,
       lt_of_lt_of_le ht.2 (hsub (Set.right_mem_Icc.mpr hab.le)).2⟩
    have hdiff : DifferentiableOn ℝ φ (Set.Ioo a b) := fun t ht ↦
      (hderiv k t (hsub_oo ht) (lt_of_le_of_lt hak ht.1)
        (lt_of_lt_of_le ht.2 hbk)).1.differentiableWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope φ hab (hcont.mono hsub) hdiff
    have hbd := (hderiv k c (hsub_oo hc) (lt_of_le_of_lt hak hc.1) (lt_of_lt_of_le hc.2 hbk)).2
    have hba : 0 < b - a := sub_pos.mpr hab
    rw [show φ b - φ a = deriv φ c * (b - a) by rw [hslope, div_mul_cancel₀ _ hba.ne'],
      abs_mul, abs_of_pos hba]
    exact mul_le_mul_of_nonneg_right hbd hba.le
  have hstep : ∀ n : ℕ, ∀ a b : ℝ, a ≤ b → Set.Icc a b ⊆ Set.uIcc u v →
      (⌊b / δ⌋ - ⌊a / δ⌋ ≤ (n : ℤ)) → |φ b - φ a| ≤ M * (b - a) := fun n ↦ by
    induction n with
    | zero =>
      intro a b hab hsub hn
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp
      · have hfl_eq : ⌊b / δ⌋ = ⌊a / δ⌋ := by
          have := Int.floor_mono (div_le_div_of_nonneg_right hab hδ.le); omega
        exact hcell a b hlt hsub ⟨⌊a / δ⌋, hfl_le a, (hfl_eq ▸ hfl_lt b).le⟩
    | succ n ih =>
      intro a b hab hsub hn
      by_cases hle : ⌊b / δ⌋ - ⌊a / δ⌋ ≤ (n : ℤ)
      · exact ih a b hab hsub hle
      · let c : ℝ := δ * ((⌊a / δ⌋ : ℝ) + 1)
        have hca : a < c := hfl_lt a
        have hcb : c ≤ b := by
          have h1 : (⌊a / δ⌋ : ℝ) + 1 ≤ (⌊b / δ⌋ : ℝ) := by
            exact_mod_cast (by omega : ⌊a / δ⌋ + 1 ≤ ⌊b / δ⌋)
          exact (mul_le_mul_of_nonneg_left h1 hδ.le).trans (hfl_le b)
        have hfl_c : ⌊c / δ⌋ = ⌊a / δ⌋ + 1 := by
          dsimp only [c]; rw [mul_div_cancel_left₀ _ hδ.ne']
          exact_mod_cast Int.floor_intCast (⌊a / δ⌋ + 1)
        have h_left := hcell a c hca ((Set.Icc_subset_Icc_right hcb).trans hsub)
          ⟨⌊a / δ⌋, hfl_le a, le_rfl⟩
        have h_right := ih c b hcb ((Set.Icc_subset_Icc_left hca.le).trans hsub) (by omega)
        linarith [abs_sub_le (φ b) (φ c) (φ a)]
  have hord : ∀ a b : ℝ, a ≤ b → Set.Icc a b ⊆ Set.uIcc u v → |φ b - φ a| ≤ M * (b - a) :=
    fun a b hab hsub ↦ by
      have := Int.floor_mono (div_le_div_of_nonneg_right hab hδ.le)
      exact hstep (⌊b / δ⌋ - ⌊a / δ⌋).toNat a b hab hsub (by omega)
  rcases le_total u v with huv | hvu
  · rw [abs_of_nonneg (sub_nonneg.mpr huv)]
    exact hord u v huv (by rw [Set.uIcc_of_le huv])
  · rw [abs_sub_comm (φ v) (φ u), abs_sub_comm v u, abs_of_nonneg (sub_nonneg.mpr hvu)]
    exact hord v u hvu (by rw [Set.uIcc_of_ge hvu])

private lemma floor_div_eq_of_mem_Ioo {δ : ℝ} (hδ : 0 < δ) {k : ℤ} {x : ℝ}
    (hx1 : δ * (k : ℝ) < x) (hx2 : x < δ * ((k : ℝ) + 1)) : ⌊x / δ⌋ = k :=
  Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hδ).mpr (by linarith), (div_lt_iff₀ hδ).mpr (by linarith)⟩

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

private lemma partDeriv_multiPartDeriv_interpOp_bddAbove {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (f : (Fin d → ℝ) → ℝ) {a : Fin d → ℕ} (ha : multiIdxOrder a = 3) (x y : Fin d → ℝ) :
    BddAbove ({0} ∪ {|partDeriv i (multiPartDeriv a (interpOp δ f)) z| |
      (i : Fin d) (z : Fin d → ℝ) (_ : x ⊓ y ≤ z ∧ z ≤ x ⊔ y)}) := by
  classical
  let lo : Fin d → ℤ := fun j ↦ gridFloor δ (x ⊓ y) j
  let hi : Fin d → ℤ := fun j ↦ gridFloor δ (x ⊔ y) j
  have hK_fin : (Set.pi Set.univ fun j ↦ Set.Icc (lo j) (hi j)).Finite :=
    Set.Finite.pi fun j ↦ Set.finite_Icc (lo j) (hi j)
  let vals : Finset (Fin d × (Fin d → ℤ) × (Fin d → Fin 5)) :=
    Finset.univ ×ˢ (hK_fin.toFinset ×ˢ Finset.univ)
  let M : ℝ := 1 + ∑ p ∈ vals,
    |multiFwdDiff δ (Pi.single p.1 1) (multiFwdDiff δ a f)
      (gridPoint δ (p.2.1 + fun j ↦ (p.2.2 j : ℤ)))|
  have hM_nonneg : 0 ≤ M := by positivity
  obtain ⟨C, _, hC_bd⟩ := exists_bound_multiPartDeriv_interpOp d
  obtain ⟨C₁, _, hC₁_bd⟩ := exists_bound_deriv_interp1D
  obtain ⟨Cw0, _, hCw0_bd⟩ := abs_interpWeight_le
  let Cw : ℝ := max Cw0 1
  have hCw_ge : 1 ≤ Cw := le_max_right _ _
  let Ctot : ℝ := max C (C₁ * (5 * Cw) ^ d)
  have hM_ge : ∀ (i : Fin d) (z : Fin d → ℝ), x ⊓ y ≤ z → z ≤ x ⊔ y →
      |partDeriv i (multiPartDeriv a (interpOp δ f)) z| ≤ Ctot * δ⁻¹ ^ 4 * M := by
    intro i z hzx hzy
    let a1 : Fin d → ℕ := a + Pi.single i 1
    have hk_mem : gridFloor δ z ∈ hK_fin.toFinset := by
      rw [Set.Finite.mem_toFinset]; intro j _; simp only [lo, hi, gridFloor_apply]
      exact ⟨Int.floor_mono (div_le_div_of_nonneg_right (hzx j) hδ.le),
        Int.floor_mono (div_le_div_of_nonneg_right (hzy j) hδ.le)⟩
    have ha_le : ∀ l, a l ≤ 3 := fun l ↦ (apply_le_multiIdxOrder a l).trans_eq ha
    have hidx_bound : ∀ idx : Fin d → ℕ, (∀ j, idx j + a1 j ≤ 4) →
        |multiFwdDiff δ a1 f (gridPoint δ (gridFloor δ z + fun j ↦ (idx j : ℤ)))| ≤ M := by
      intro idx hidx
      let idx5 : Fin d → Fin 5 := fun j ↦ ⟨idx j, by have := hidx j; omega⟩
      have hmem : (i, gridFloor δ z, idx5) ∈ vals :=
        Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_product.mpr ⟨hk_mem, Finset.mem_univ _⟩⟩
      have hterm := Finset.single_le_sum (f := fun p : Fin d × (Fin d → ℤ) × (Fin d → Fin 5) ↦
        |multiFwdDiff δ (Pi.single p.1 1) (multiFwdDiff δ a f)
          (gridPoint δ (p.2.1 + fun j ↦ (p.2.2 j : ℤ)))|) (fun _ _ ↦ abs_nonneg _) hmem
      change |multiFwdDiff δ (a + Pi.single i 1) f _| ≤ M
      rw [add_comm a (Pi.single i 1), multiFwdDiff_add]; dsimp only [M, idx5] at hterm ⊢; linarith
    have ha1_ord : multiIdxOrder a1 = 4 := by
      change multiIdxOrder (a + Pi.single i 1) = 4
      rw [multiIdxOrder_add, ha, multiIdxOrder_single]
    by_cases hai : a i ≤ 2
    · have h_eq : partDeriv i (multiPartDeriv a (interpOp δ f)) z =
          multiPartDeriv a1 (interpOp δ f) z := by
        rw [partDeriv_multiPartDeriv_interpOp_of_le_two hδ f ha_le hai z,
          multiPartDeriv_interpOp_eq_sum_of_le_three hδ f fun l ↦ by
            by_cases hli : l = i
            · subst hli; simp only [a1, Pi.add_apply, Pi.single_eq_same]; omega
            · simp only [a1, Pi.add_apply, Pi.single_eq_of_ne hli, add_zero]; exact ha_le l]
      rw [h_eq]
      have hbd := hC_bd hδ f a1 (by omega) z hM_nonneg hidx_bound
      rw [ha1_ord] at hbd
      exact hbd.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hM_nonneg)
    · have hai3 : a i = 3 := by have := ha_le i; omega
      have ha_single : a = Pi.single i 3 := eq_single_three_of_apply_eq_three ha hai3
      have ha1_eq : a1 = Pi.single i 4 := by
        ext l; by_cases hli : l = i <;> simp [a1, ha_single, hli]
      let base : ({l : Fin d // l ≠ i} → Fin 5) → Fin d → ℝ := fun idx' ↦
        gridPoint δ fun l ↦ gridFloor δ z l + if h : l = i then 0 else (idx' ⟨l, h⟩ : ℤ)
      let W : ({l : Fin d // l ≠ i} → Fin 5) → ℝ := fun idx' ↦
        ∏ l : {l : Fin d // l ≠ i}, interpWeight δ (gridFloor δ z l.1) (idx' l) (z l.1)
      let g : ℝ → ℝ := fun u ↦
        ∑ idx' : {l : Fin d // l ≠ i} → Fin 5, W idx' * f (Function.update (base idx') i u)
      have hpart_eq : partDeriv i (multiPartDeriv a (interpOp δ f)) z =
          (deriv^[4] (interp1D δ g)) (z i) :=
        partDeriv_multiPartDeriv_interpOp_of_eq_three hδ f ha hai3 z
      rw [hpart_eq]
      have hg_bd : ∀ j : ℕ, j + 4 ≤ 4 →
          |(fun h s ↦ h (s + δ) - h s)^[4] g (δ * ((⌊z i / δ⌋ + (j : ℤ)) : ℝ))| ≤
            (5 * Cw) ^ d * M := fun j hj ↦ by
        rw [iterate_fwdDiff1D_sum_update]
        have hcard_le : Fintype.card {l : Fin d // l ≠ i} ≤ d := by simp
        have hterm_bd : ∀ idx' : {l : Fin d // l ≠ i} → Fin 5,
            |W idx' * (stepFwdDiff δ i)^[4] f
                (Function.update (base idx') i (δ * ((⌊z i / δ⌋ + (j : ℤ)) : ℝ)))| ≤
              Cw ^ Fintype.card {l : Fin d // l ≠ i} * M := fun idx' ↦ by
          rw [abs_mul, Finset.abs_prod]
          have hprod : ∏ l : {l : Fin d // l ≠ i},
              |interpWeight δ (gridFloor δ z l.1) (idx' l) (z l.1)| ≤
              Cw ^ Fintype.card {l : Fin d // l ≠ i} :=
            (Finset.prod_le_prod₀ (g := fun _ ↦ Cw) (fun _ _ ↦ abs_nonneg _) fun l _ ↦
              (gridFloor_apply δ z l.1 ▸ hCw0_bd hδ (z l.1) (idx' l)).trans
                (le_max_left _ _)).trans_eq (by simp)
          let idx : Fin d → ℕ := fun l ↦ if h : l = i then j else (idx' ⟨l, h⟩).1
          have hpt : Function.update (base idx') i (δ * ((⌊z i / δ⌋ + (j : ℤ)) : ℝ)) =
              gridPoint δ (gridFloor δ z + fun l ↦ (idx l : ℤ)) := by
            ext l
            by_cases hli : l = i <;> simp [hli, base, idx, gridPoint_apply, gridFloor_apply]
          have hdiff_le : |(stepFwdDiff δ i)^[4] f
              (Function.update (base idx') i (δ * ((⌊z i / δ⌋ + (j : ℤ)) : ℝ)))| ≤ M := by
            rw [hpt, ← multiFwdDiff_single, ← ha1_eq]
            exact hidx_bound idx fun l ↦ by
              by_cases hli : l = i
              · subst hli; simp [idx, ha1_eq]; omega
              · simp [idx, hli, ha1_eq, Nat.le_of_lt_succ (idx' ⟨l, hli⟩).2]
          exact mul_le_mul hprod hdiff_le (abs_nonneg _) (by positivity)
        calc |∑ idx' : {l : Fin d // l ≠ i} → Fin 5, _|
            ≤ ∑ idx' : {l : Fin d // l ≠ i} → Fin 5, |_| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _idx' : {l : Fin d // l ≠ i} → Fin 5,
                (Cw ^ Fintype.card {l : Fin d // l ≠ i} * M) :=
              Finset.sum_le_sum fun idx' _ ↦ hterm_bd idx'
          _ = (5 * Cw) ^ Fintype.card {l : Fin d // l ≠ i} * M := by
              simp [Finset.sum_const, Fintype.card_fin, mul_pow, mul_assoc]
          _ ≤ (5 * Cw) ^ d * M :=
              mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) hcard_le) hM_nonneg
      have h1d := hC₁_bd hδ g le_rfl (z i) (by positivity) hg_bd
      calc |(deriv^[4] (interp1D δ g)) (z i)|
          ≤ (C₁ * (5 * Cw) ^ d) * δ⁻¹ ^ 4 * M := by linarith
        _ ≤ Ctot * δ⁻¹ ^ 4 * M :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hM_nonneg
  refine ⟨max 0 (Ctot * δ⁻¹ ^ 4 * M), ?_⟩
  rintro r (rfl | ⟨i, z, ⟨hzx, hzy⟩, rfl⟩)
  · exact le_max_left _ _
  · exact (hM_ge i z hzx hzy).trans (le_max_right _ _)

/-- **Lemma~\ref{lem:lipschitz}**: For every $f : \mathbb{R}^d \to \mathbb{R}$, $\delta > 0$, and
multi-index $\bm{a}$ with $|\bm{a}|_1 = 3$, the third partial derivative $D^{\bm{a}} Af$ belongs
to the box-Lipschitz class $\mathcal{D}^d$. -/
theorem multiPartDeriv_interpOp_mem_boxLipschitzClass {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (f : (Fin d → ℝ) → ℝ) {a : Fin d → ℕ} (ha : multiIdxOrder a = 3) :
    multiPartDeriv a (interpOp δ f) ∈ boxLipschitzClass d := by
  rw [mem_boxLipschitzClass_iff]
  have hbdd := partDeriv_multiPartDeriv_interpOp_bddAbove hδ f ha
  refine ⟨hbdd, fun x y ↦ ?_⟩
  let F : (Fin d → ℝ) → ℝ := multiPartDeriv a (interpOp δ f)
  let M : ℝ := sSup ({0} ∪ {|partDeriv i F z| |
    (i : Fin d) (z : Fin d → ℝ) (_ : x ⊓ y ≤ z ∧ z ≤ x ⊔ y)})
  have ha_le : ∀ l, a l ≤ 3 := fun l ↦ (apply_le_multiIdxOrder a l).trans_eq ha
  have hF_cont : Continuous F :=
    (contDiff_multiPartDeriv_of_le (m := 0) (by rw [ha]; norm_num)
      (contDiff_three_interpOp hδ f)).continuous
  let hybrid : ℕ → Fin d → ℝ := fun k l ↦ if l.1 < k then x l else y l
  have h0 : hybrid 0 = y := by ext l; simp [hybrid]
  have hd : hybrid d = x := by ext l; simp [hybrid]
  have htel := abs_hybrid_telescope F hybrid (fun j ↦ M * |x j - y j|) fun m hm ↦ by
    let j : Fin d := ⟨m, hm⟩
    let w : Fin d → ℝ := hybrid m
    have hhyb_succ : hybrid (m + 1) = Function.update w j (x j) := by
      ext l; by_cases hlj : l = j
      · subst hlj; simp [hybrid, w, j]
      · have hl_ne : l.1 ≠ m := fun h' ↦ hlj (Fin.ext h')
        simp only [hybrid, w, Function.update_of_ne hlj]
        split_ifs <;> first | rfl | omega
    have hhyb_cur : hybrid m = Function.update w j (y j) := by
      ext l; by_cases hlj : l = j <;> simp [hybrid, w, j, hlj]
    rw [hhyb_succ, hhyb_cur]
    let φ : ℝ → ℝ := fun t ↦ F (Function.update w j t)
    have hupd_cont : Continuous (fun t : ℝ ↦ Function.update w j t) :=
      continuous_pi fun l ↦ by
        classical
        by_cases hlj : l = j
        · subst hlj; simp only [Function.update_self]; fun_prop
        · simp only [Function.update_of_ne hlj]; fun_prop
    refine piecewise_abs_sub_le_of_deriv_le hδ (hF_cont.comp hupd_cont).continuousOn
      fun k t ht hkt1 hkt2 ↦ ?_
    let g : ℝ → ℝ := fun u ↦
      ∑ idx' : {l : Fin d // l ≠ j} → Fin 5,
        (∏ l : {l : Fin d // l ≠ j},
          (deriv^[a l.1] (interpWeight δ (gridFloor δ w l.1) (idx' l))) (w l.1)) *
        f (Function.update
            (gridPoint δ fun l ↦ gridFloor δ w l +
              if h : l = j then 0 else (idx' ⟨l, h⟩ : ℤ)) j u)
    have hφ_eq : φ = deriv^[a j] (interp1D δ g) :=
      funext fun s ↦ multiPartDeriv_interpOp_update_eq_deriv_interp1D hδ f ha_le j w s
    have hEvφ : φ =ᶠ[nhds t] deriv^[a j] (cellPoly1D δ g k) :=
      Filter.eventually_of_mem (Ioo_mem_nhds hkt1 hkt2) fun s hs ↦ by
        have hEvs : interp1D δ g =ᶠ[nhds s] cellPoly1D δ g k :=
          Filter.eventually_of_mem (Ioo_mem_nhds hs.1 hs.2) fun r hr ↦ by
            rw [interp1D_def, floor_div_eq_of_mem_Ioo hδ hr.1 hr.2, cellPoly1D_def]
        rw [hφ_eq, ← iteratedDeriv_eq_iterate, ← iteratedDeriv_eq_iterate]
        exact hEvs.iteratedDeriv_eq (a j)
    have hcell_diff : DifferentiableAt ℝ (deriv^[a j] (cellPoly1D δ g k)) t := by
      rw [← iteratedDeriv_eq_iterate]
      exact (contDiff_cellPoly1D δ g k (a j + 1)).differentiable_iteratedDeriv (a j)
        (by exact_mod_cast Nat.lt_succ_self (a j)) t
    have hderiv_eq : deriv φ t = partDeriv j F (Function.update w j t) := by
      rw [partDeriv_def, Function.update_self]; congr 2; ext s; rw [Function.update_idem]
    have ht_cc : t ∈ Set.uIcc (y j) (x j) := Set.Ioo_subset_Icc_self ht
    have hbox : x ⊓ y ≤ Function.update w j t ∧ Function.update w j t ≤ x ⊔ y :=
      ⟨fun l ↦ by
        by_cases hlj : l = j
        · subst hlj; rw [Function.update_self, Pi.inf_apply]
          exact ht_cc.1.trans_eq' (min_comm _ _)
        · rw [Function.update_of_ne hlj, Pi.inf_apply]; dsimp [w, hybrid]; split_ifs <;> simp,
       fun l ↦ by
        by_cases hlj : l = j
        · subst hlj; rw [Function.update_self, Pi.sup_apply]
          exact ht_cc.2.trans_eq (max_comm _ _)
        · rw [Function.update_of_ne hlj, Pi.sup_apply]; dsimp [w, hybrid]; split_ifs <;> simp⟩
    exact ⟨hcell_diff.congr_of_eventuallyEq hEvφ,
      hderiv_eq ▸ le_csSup (hbdd x y) (Or.inr ⟨j, _, hbox, rfl⟩)⟩
  rw [hd, h0] at htel
  exact htel.trans_eq (by rw [← Finset.mul_sum, vecL1Norm_def, mul_comm]; rfl)

/-! ### Discrete product rule for `A (f * g)` (`\label{lem:productrule}`) -/

private lemma interpOp_mul_sub_eq {d : ℕ} (δ : ℝ) (f g : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    interpOp δ (fun u ↦ f u * g u) x - interpOp δ f x * interpOp δ g x =
      ∑ idx : Fin d → Fin 5,
        (∏ j : Fin d, interpWeight δ (gridFloor δ x j) (idx j) (x j)) *
          (f (gridPoint δ (gridFloor δ x + fun j ↦ (idx j : ℤ))) - interpOp δ f x) *
          (g (gridPoint δ (gridFloor δ x + fun j ↦ (idx j : ℤ))) -
            g (gridPoint δ (gridFloor δ x))) := by
  let k := gridFloor δ x
  let w : (Fin d → Fin 5) → ℝ := fun idx ↦ ∏ j : Fin d, interpWeight δ (k j) (idx j) (x j)
  let pt : (Fin d → Fin 5) → Fin d → ℝ := fun idx ↦ gridPoint δ (k + fun j ↦ (idx j : ℤ))
  have hsum_w : ∑ idx : Fin d → Fin 5, w idx = 1 := by
    simpa [w, k, interpOp_def] using interpOp_const (d := d) δ 1 x
  have hAf : ∑ idx : Fin d → Fin 5, w idx * f (pt idx) = interpOp δ f x :=
    (interpOp_def δ f x).symm
  have hAg : ∑ idx : Fin d → Fin 5, w idx * g (pt idx) = interpOp δ g x :=
    (interpOp_def δ g x).symm
  have hAfg : ∑ idx : Fin d → Fin 5, w idx * (f (pt idx) * g (pt idx)) =
      interpOp δ (fun u ↦ f u * g u) x := (interpOp_def δ (fun u ↦ f u * g u) x).symm
  have hrew : (∑ idx : Fin d → Fin 5, w idx * (f (pt idx) - interpOp δ f x) *
        (g (pt idx) - g (gridPoint δ k))) =
      ∑ idx : Fin d → Fin 5,
        (w idx * (f (pt idx) * g (pt idx)) - interpOp δ f x * (w idx * g (pt idx)) -
          g (gridPoint δ k) * (w idx * f (pt idx)) +
          interpOp δ f x * g (gridPoint δ k) * w idx) :=
    Finset.sum_congr rfl fun idx _ ↦ by ring
  change interpOp δ (fun u ↦ f u * g u) x - interpOp δ f x * interpOp δ g x =
    ∑ idx : Fin d → Fin 5,
      w idx * (f (pt idx) - interpOp δ f x) * (g (pt idx) - g (gridPoint δ k))
  rw [hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hAfg, hAg, hAf, hsum_w]; ring

private lemma abs_sub_gridPoint_single_le {d : ℕ} (δ : ℝ) (h : (Fin d → ℝ) → ℝ)
    (b : Fin d → ℤ) (j : Fin d) (n : ℕ) {M : ℝ}
    (hstep : ∀ m < n, |stepFwdDiff δ j h (gridPoint δ (b + Pi.single j (m : ℤ)))| ≤ M) :
    |h (gridPoint δ (b + Pi.single j (n : ℤ))) - h (gridPoint δ b)| ≤ (n : ℝ) * M := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    have hpt : gridPoint δ (b + Pi.single j ((n + 1 : ℕ) : ℤ)) =
        gridPoint δ (b + Pi.single j (n : ℤ)) + δ • Pi.single j 1 := by
      ext l; by_cases hlj : l = j
      · subst hlj; simp [gridPoint_apply]; ring
      · simp [hlj, gridPoint_apply]
    have hdiff : h (gridPoint δ (b + Pi.single j ((n + 1 : ℕ) : ℤ))) -
        h (gridPoint δ (b + Pi.single j (n : ℤ))) =
        stepFwdDiff δ j h (gridPoint δ (b + Pi.single j (n : ℤ))) := by rw [hpt, stepFwdDiff_def]
    have h1 := hdiff ▸ hstep n (Nat.lt_succ_self n)
    have h2 := ih fun m hm ↦ hstep m (Nat.lt_succ_of_lt hm)
    have h3 : |h (gridPoint δ (b + Pi.single j ((n + 1 : ℕ) : ℤ))) - h (gridPoint δ b)| ≤
        M + (n : ℝ) * M := by
      linarith [abs_sub_le (h (gridPoint δ (b + Pi.single j ((n + 1 : ℕ) : ℤ))))
        (h (gridPoint δ (b + Pi.single j (n : ℤ)))) (h (gridPoint δ b))]
    exact h3.trans_eq (by push_cast; ring)

private lemma abs_sub_gridPoint_le_of_firstOrder {d : ℕ} (δ : ℝ) (h : (Fin d → ℝ) → ℝ)
    (k : Fin d → ℤ) (idx : Fin d → Fin 5) {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ (a : Fin d → ℕ) (idx' : Fin d → ℕ), multiIdxOrder a = 1 →
      (∀ j, idx' j + a j ≤ 4) →
      |multiFwdDiff δ a h (gridPoint δ (k + fun j ↦ (idx' j : ℤ)))| ≤ M) :
    |h (gridPoint δ (k + fun j ↦ (idx j : ℤ))) - h (gridPoint δ k)| ≤ 4 * (d : ℝ) * M := by
  classical
  let hybrid : ℕ → Fin d → ℝ := fun m ↦
    gridPoint δ (k + fun l ↦ if l.1 < m then (idx l : ℤ) else 0)
  have h0 : hybrid 0 = gridPoint δ k := congrArg (gridPoint δ) (by ext l; simp)
  have hd : hybrid d = gridPoint δ (k + fun l ↦ (idx l : ℤ)) :=
    congrArg (gridPoint δ) (by ext l; simp)
  have htel := abs_hybrid_telescope h hybrid (fun _ ↦ 4 * M) fun m hm ↦ by
    let j : Fin d := ⟨m, hm⟩
    let b : Fin d → ℤ := k + fun l ↦ if l.1 < m then (idx l : ℤ) else 0
    have hsucc : hybrid (m + 1) = gridPoint δ (b + Pi.single j ((idx j).1 : ℤ)) :=
      congrArg (gridPoint δ) (by
        ext l; by_cases hlj : l = j
        · subst hlj; simp [b, j]
        · have hl_ne : l.1 ≠ m := fun h' ↦ hlj (Fin.ext h')
          simp only [b, Pi.add_apply, Pi.single_eq_of_ne hlj, add_zero]
          congr 1; split_ifs <;> omega)
    rw [hsucc]
    have h1 := abs_sub_gridPoint_single_le δ h b j (idx j).1 (M := M) fun r hr ↦ by
      let idx' : Fin d → ℕ := fun l ↦ if l = j then r else if l.1 < m then (idx l).1 else 0
      have hvec : b + Pi.single j (r : ℤ) = k + fun l ↦ (idx' l : ℤ) := by
        ext l; by_cases hlj : l = j
        · subst hlj; simp [b, idx', j]
        · simp only [b, idx', Pi.add_apply, Pi.single_eq_of_ne hlj, add_zero,
            ite_eq_right_iff.mpr fun h' ↦ absurd h' hlj]
          split_ifs <;> simp
      rw [hvec, ← Function.iterate_one (stepFwdDiff δ j), ← multiFwdDiff_single]
      exact hbd (Pi.single j 1) idx' (multiIdxOrder_single j 1) fun l ↦ by
        by_cases hlj : l = j
        · subst hlj; simp only [idx', ↓reduceIte, Pi.single_eq_same]
          have := (idx j).2; omega
        · simp only [idx', ite_eq_right_iff.mpr fun h' ↦ absurd h' hlj,
            Pi.single_eq_of_ne hlj, add_zero]
          split_ifs
          · exact Nat.le_of_lt_succ (idx l).2
          · omega
    exact h1.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.le_of_lt_succ (idx j).2) hM)
  rw [hd, h0] at htel
  exact htel.trans_eq (by simp [Finset.sum_const, Fintype.card_fin]; ring)

/-- **Lemma~\ref{lem:productrule}** (uniform bound form): there exists a dimension-dependent
constant $C(d) > 0$ such that $|A(fg)(\bm{x}) - Af(\bm{x}) Ag(\bm{x})| \le C(d) M_f M_g$ whenever
all local first-order forward differences of $f$ and $g$ on the stencil of $\bm{x}$ are bounded
by $M_f$ and $M_g$. -/
theorem exists_interpOp_mul_error_bound (d : ℕ) :
    ∃ C > 0, ∀ {δ : ℝ}, 0 < δ → ∀ (f g : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) {Mf Mg : ℝ},
      0 ≤ Mf → 0 ≤ Mg →
      (∀ (a : Fin d → ℕ) (idx : Fin d → ℕ), multiIdxOrder a = 1 → (∀ j, idx j + a j ≤ 4) →
        |multiFwdDiff δ a f (gridPoint δ (gridFloor δ x + fun j ↦ (idx j : ℤ)))| ≤ Mf) →
      (∀ (a : Fin d → ℕ) (idx : Fin d → ℕ), multiIdxOrder a = 1 → (∀ j, idx j + a j ≤ 4) →
        |multiFwdDiff δ a g (gridPoint δ (gridFloor δ x + fun j ↦ (idx j : ℤ)))| ≤ Mg) →
      |interpOp δ (fun u ↦ f u * g u) x - interpOp δ f x * interpOp δ g x| ≤ C * Mf * Mg := by
  classical
  obtain ⟨C₁, hC₁_pos, hC₁_bd⟩ := exists_bound_multiPartDeriv_interpOp d
  obtain ⟨Cw, hCw_pos, hCw_bd⟩ := abs_interpWeight_le
  refine ⟨(5 * Cw) ^ d * (4 + C₁) * (4 * (d : ℝ) ^ 2 + 1), by positivity,
    fun {δ} hδ f g x {Mf Mg} hMf hMg hf_bd hg_bd ↦ ?_⟩
  let k := gridFloor δ x
  have hAf_diff : |interpOp δ f x - f (gridPoint δ k)| ≤ C₁ * (d : ℝ) * Mf := by
    rw [← interpOp_gridPoint hδ f k]
    have hpd : ∀ (i : Fin d) (z : Fin d → ℝ),
        x ⊓ gridPoint δ k ≤ z → z ≤ x ⊔ gridPoint δ k →
        |partDeriv i (interpOp δ f) z| ≤ C₁ * δ⁻¹ * Mf := fun i z hlo hhi ↦ by
      have hk_eq : gridFloor δ z = k := by
        ext j
        have hlo_j : δ * (k j : ℝ) ≤ z j := by
          have := hlo j
          rwa [Pi.inf_apply, gridPoint_apply, min_eq_right (mul_gridFloor_le hδ x j)] at this
        have hhi_j : z j < δ * ((k j : ℝ) + 1) := by
          have := hhi j
          rw [Pi.sup_apply, gridPoint_apply, max_eq_left (mul_gridFloor_le hδ x j)] at this
          exact this.trans_lt (lt_mul_gridFloor_add_one hδ x j)
        rw [gridFloor_apply]
        exact Int.floor_eq_iff.mpr
          ⟨(le_div_iff₀ hδ).mpr (by linarith), (div_lt_iff₀ hδ).mpr (by linarith)⟩
      rw [show partDeriv i (interpOp δ f) z = multiPartDeriv (Pi.single i 1) (interpOp δ f) z by
        rw [multiPartDeriv_single, Function.iterate_one]]
      simpa [multiIdxOrder_single] using
        hC₁_bd hδ f (Pi.single i 1) (by rw [multiIdxOrder_single]; norm_num) z hMf
          fun idx hidx ↦ hk_eq ▸ hf_bd (Pi.single i 1) idx (multiIdxOrder_single i 1) hidx
    have hmv := abs_sub_le_of_partDeriv_le
      ((contDiff_three_interpOp hδ f).differentiable (by norm_num)) x (gridPoint δ k) hpd
    have hnorm : vecL1Norm (x - gridPoint δ k) ≤ (d : ℝ) * δ := by
      rw [vecL1Norm_def]
      calc ∑ j : Fin d, |(x - gridPoint δ k) j|
          = ∑ j : Fin d, (x j - δ * (k j : ℝ)) := Finset.sum_congr rfl fun j _ ↦ by
              rw [Pi.sub_apply, gridPoint_apply, abs_of_nonneg (sub_mul_gridFloor_nonneg hδ x j)]
        _ ≤ ∑ _j : Fin d, δ := Finset.sum_le_sum fun j _ ↦ (sub_mul_gridFloor_lt hδ x j).le
        _ = (d : ℝ) * δ := by simp [Finset.sum_const, Fintype.card_fin]
    calc |interpOp δ f x - interpOp δ f (gridPoint δ k)|
        ≤ C₁ * δ⁻¹ * Mf * ((d : ℝ) * δ) :=
          hmv.trans (mul_le_mul_of_nonneg_left hnorm (by positivity))
      _ = C₁ * (d : ℝ) * Mf := by field_simp [hδ.ne']
  rw [interpOp_mul_sub_eq]
  have hterm : ∀ idx : Fin d → Fin 5,
      |(∏ j : Fin d, interpWeight δ (k j) (idx j) (x j)) *
        (f (gridPoint δ (k + fun j ↦ (idx j : ℤ))) - interpOp δ f x) *
        (g (gridPoint δ (k + fun j ↦ (idx j : ℤ))) - g (gridPoint δ k))| ≤
        Cw ^ d * ((4 + C₁) * (d : ℝ) * Mf) * (4 * (d : ℝ) * Mg) := fun idx ↦ by
    rw [abs_mul, abs_mul, Finset.abs_prod]
    have hprod : ∏ j : Fin d, |interpWeight δ (k j) (idx j) (x j)| ≤ Cw ^ d :=
      (Finset.prod_le_prod₀ (g := fun _ ↦ Cw) (fun _ _ ↦ abs_nonneg _) fun j _ ↦ by
        dsimp only [k]; rw [gridFloor_apply]; exact hCw_bd hδ (x j) (idx j)).trans_eq (by simp)
    have hf_step : |f (gridPoint δ (k + fun j ↦ (idx j : ℤ))) - interpOp δ f x| ≤
        (4 + C₁) * (d : ℝ) * Mf := by
      have h1 := abs_sub_gridPoint_le_of_firstOrder δ f k idx hMf hf_bd
      have htri := abs_sub_le (f (gridPoint δ (k + fun j ↦ (idx j : ℤ))))
        (f (gridPoint δ k)) (interpOp δ f x)
      rw [abs_sub_comm (f (gridPoint δ k))] at htri; linarith
    exact mul_le_mul (mul_le_mul hprod hf_step (abs_nonneg _) (by positivity))
      (abs_sub_gridPoint_le_of_firstOrder δ g k idx hMg hg_bd) (abs_nonneg _) (by positivity)
  calc |∑ idx : Fin d → Fin 5, _|
      ≤ ∑ idx : Fin d → Fin 5, |_| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _idx : Fin d → Fin 5, (Cw ^ d * ((4 + C₁) * (d : ℝ) * Mf) * (4 * (d : ℝ) * Mg)) :=
        Finset.sum_le_sum fun idx _ ↦ hterm idx
    _ = (5 * Cw) ^ d * (4 + C₁) * (4 * (d : ℝ) ^ 2) * Mf * Mg := by
        simp [Finset.sum_const, Fintype.card_fin, mul_pow]; ring
    _ ≤ (5 * Cw) ^ d * (4 + C₁) * (4 * (d : ℝ) ^ 2 + 1) * Mf * Mg := by
        have hdiff : 0 ≤ (5 * Cw) ^ d * (4 + C₁) * Mf * Mg := by positivity
        linarith

private lemma finite_firstOrder_fwdDiff_set {d : ℕ} (δ : ℝ) (f : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) :
    {|multiFwdDiff δ a f (gridPoint δ (gridFloor δ x + fun j ↦ (idx j : ℤ)))| |
      (a : Fin d → ℕ) (idx : Fin d → ℕ) (_ : multiIdxOrder a = 1)
      (_ : ∀ j, idx j + a j ≤ 4)}.Finite := by
  have hB : ((Set.pi Set.univ fun _ : Fin d ↦ Set.Iic (1 : ℕ)) ×ˢ
      (Set.pi Set.univ fun _ : Fin d ↦ Set.Iic (4 : ℕ))).Finite :=
    (Set.Finite.pi fun _ : Fin d ↦ Set.finite_Iic 1).prod
      (Set.Finite.pi fun _ : Fin d ↦ Set.finite_Iic 4)
  refine (hB.image fun p : (Fin d → ℕ) × (Fin d → ℕ) ↦
    |multiFwdDiff δ p.1 f (gridPoint δ (gridFloor δ x + fun j ↦ (p.2 j : ℤ)))|).subset ?_
  rintro r ⟨a, idx, ha, hidx, rfl⟩
  exact ⟨(a, idx), ⟨fun j _ ↦ Set.mem_Iic.mpr ((apply_le_multiIdxOrder a j).trans_eq ha),
    fun j _ ↦ Set.mem_Iic.mpr (Nat.le_of_add_right_le (hidx j))⟩, rfl⟩

/-- **Lemma~\ref{lem:productrule}** (supremum form): the interpolation product error
$|A(fg)(\bm{x}) - Af(\bm{x}) Ag(\bm{x})|$ is bounded by $C(d)$ times the product of the local
suprema of first-order forward differences of $f$ and $g$. -/
theorem exists_interpOp_mul_error_sSup (d : ℕ) :
    ∃ C > 0, ∀ {δ : ℝ}, 0 < δ → ∀ (f g : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ),
      |interpOp δ (fun u ↦ f u * g u) x - interpOp δ f x * interpOp δ g x| ≤
        C *
          sSup {|multiFwdDiff δ a f (gridPoint δ (gridFloor δ x + fun j ↦ (idx j : ℤ)))| |
            (a : Fin d → ℕ) (idx : Fin d → ℕ) (_ : multiIdxOrder a = 1)
            (_ : ∀ j, idx j + a j ≤ 4)} *
          sSup {|multiFwdDiff δ a g (gridPoint δ (gridFloor δ x + fun j ↦ (idx j : ℤ)))| |
            (a : Fin d → ℕ) (idx : Fin d → ℕ) (_ : multiIdxOrder a = 1)
            (_ : ∀ j, idx j + a j ≤ 4)} := by
  obtain ⟨C, hC, hbound⟩ := exists_interpOp_mul_error_bound d
  exact ⟨C, hC, fun {δ} hδ f g x ↦ hbound hδ f g x
    (Real.sSup_nonneg fun _ ⟨_, _, _, _, h⟩ ↦ h ▸ abs_nonneg _)
    (Real.sSup_nonneg fun _ ⟨_, _, _, _, h⟩ ↦ h ▸ abs_nonneg _)
    (fun a idx ha hidx ↦ le_csSup (finite_firstOrder_fwdDiff_set δ f x).bddAbove
      ⟨a, idx, ha, hidx, rfl⟩)
    (fun a idx ha hidx ↦ le_csSup (finite_firstOrder_fwdDiff_set δ g x).bddAbove
      ⟨a, idx, ha, hidx, rfl⟩)⟩

/-- **Lemma~\ref{lem:productrule}** (existential decomposition form): for every dimension $d$,
there exists $C(d) > 0$ such that for all $\delta > 0$ and $f, g : \mathbb{R}^d \to \mathbb{R}$,
there exists $\varepsilon_p : \mathbb{R}^d \to \mathbb{R}$ with
$A(fg)(\bm{x}) = Af(\bm{x}) Ag(\bm{x}) + \varepsilon_p(\bm{x})$ and $|\varepsilon_p(\bm{x})|$
bounded by $C(d)$ times the product of the local first-order difference suprema. -/
theorem exists_interpOp_mul_decomp (d : ℕ) :
    ∃ C > 0, ∀ {δ : ℝ}, 0 < δ → ∀ (f g : (Fin d → ℝ) → ℝ),
      ∃ εp : (Fin d → ℝ) → ℝ,
        (∀ x : Fin d → ℝ,
          interpOp δ (fun u ↦ f u * g u) x = interpOp δ f x * interpOp δ g x + εp x) ∧
        ∀ x : Fin d → ℝ,
          |εp x| ≤ C *
            sSup {|multiFwdDiff δ a f (gridPoint δ (gridFloor δ x + fun j ↦ (idx j : ℤ)))| |
              (a : Fin d → ℕ) (idx : Fin d → ℕ) (_ : multiIdxOrder a = 1)
              (_ : ∀ j, idx j + a j ≤ 4)} *
            sSup {|multiFwdDiff δ a g (gridPoint δ (gridFloor δ x + fun j ↦ (idx j : ℤ)))| |
              (a : Fin d → ℕ) (idx : Fin d → ℕ) (_ : multiIdxOrder a = 1)
              (_ : ∀ j, idx j + a j ≤ 4)} := by
  obtain ⟨C, hC, hbound⟩ := exists_interpOp_mul_error_sSup d
  exact ⟨C, hC, fun {δ} hδ f g ↦
    ⟨fun x ↦ interpOp δ (fun u ↦ f u * g u) x - interpOp δ f x * interpOp δ g x,
      fun _ ↦ by ring, fun x ↦ hbound hδ f g x⟩⟩

/-! ### One-dimensional `boxLipschitzClass` FTC and Taylor remainder -/

/-- One-dimensional fundamental theorem of calculus bound for functions in `boxLipschitzClass d`:
along coordinate $j$, if $|\partial_j g(\mathrm{update}\;\bm{z}\;j\;t)| \le M$ for all
$t \in \mathrm{uIcc}\;a\;b$, then
$|g(\mathrm{update}\;\bm{z}\;j\;b) - g(\mathrm{update}\;\bm{z}\;j\;a)| \le M |b - a|$. -/
theorem abs_update_sub_le_of_mem_boxLipschitzClass {d : ℕ} {g : (Fin d → ℝ) → ℝ}
    (hg : g ∈ boxLipschitzClass d) (j : Fin d) (z : Fin d → ℝ) {a b M : ℝ}
    (hbound : ∀ t ∈ Set.uIcc a b, |partDeriv j g (Function.update z j t)| ≤ M) :
    |g (Function.update z j b) - g (Function.update z j a)| ≤ M * |b - a| := by
  classical
  obtain ⟨hbdd, hlip⟩ := mem_boxLipschitzClass_iff.mp hg
  let φ : ℝ → ℝ := fun t ↦ g (Function.update z j t)
  let x₀ : Fin d → ℝ := Function.update z j (min a b)
  let y₀ : Fin d → ℝ := Function.update z j (max a b)
  let L : ℝ := sSup ({0} ∪ {|partDeriv i g w| |
    (i : Fin d) (w : Fin d → ℝ) (_ : x₀ ⊓ y₀ ≤ w ∧ w ≤ x₀ ⊔ y₀)})
  have hL : 0 ≤ L := le_csSup (hbdd x₀ y₀) (Or.inl rfl)
  have hLip : LipschitzOnWith (Real.toNNReal L) φ (Set.uIcc a b) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro s hs t ht
    let u : Fin d → ℝ := Function.update z j s
    let v : Fin d → ℝ := Function.update z j t
    have hsub : ({0} ∪ {|partDeriv i g w| |
        (i : Fin d) (w : Fin d → ℝ) (_ : u ⊓ v ≤ w ∧ w ≤ u ⊔ v)}) ⊆
        ({0} ∪ {|partDeriv i g w| |
        (i : Fin d) (w : Fin d → ℝ) (_ : x₀ ⊓ y₀ ≤ w ∧ w ≤ x₀ ⊔ y₀)}) := by
      rintro r (rfl | ⟨i, w, ⟨hw1, hw2⟩, rfl⟩)
      · exact Or.inl rfl
      · refine Or.inr ⟨i, w, ⟨fun l ↦ ?_, fun l ↦ ?_⟩, rfl⟩
        · by_cases hlj : l = j
          · subst hlj
            have h1 := hw1 l
            simp only [x₀, y₀, u, v, Pi.inf_apply, Function.update_self,
              min_eq_left (min_le_max (a := a) (b := b))] at h1 ⊢
            exact (le_min hs.1 ht.1).trans h1
          · simpa [x₀, y₀, u, v, hlj] using hw1 l
        · by_cases hlj : l = j
          · subst hlj
            have h2 := hw2 l
            simp only [x₀, y₀, u, v, Pi.sup_apply, Function.update_self,
              max_eq_right (min_le_max (a := a) (b := b))] at h2 ⊢
            exact h2.trans (max_le hs.2 ht.2)
          · simpa [x₀, y₀, u, v, hlj] using hw2 l
    have hSuv_le := csSup_le_csSup (hbdd x₀ y₀) ⟨0, Or.inl rfl⟩ hsub
    have hnorm : vecL1Norm (u - v) = |s - t| := by
      rw [vecL1Norm_def, Finset.sum_eq_single j]
      · simp [u, v]
      · intro l _ hlj; simp [u, v, hlj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal L hL]
    calc |φ s - φ t| ≤ |s - t| * _ := hnorm ▸ hlip u v
      _ ≤ |s - t| * L := mul_le_mul_of_nonneg_left hSuv_le (abs_nonneg _)
      _ = L * |s - t| := mul_comm _ _
  have hftc : ∫ t in a..b, deriv φ t = φ b - φ a :=
    hLip.absolutelyContinuousOnInterval.integral_deriv_eq_sub
  have hderiv : ∀ t : ℝ, deriv φ t = partDeriv j g (Function.update z j t) := fun t ↦ by
    rw [partDeriv_def, Function.update_self]; congr 2; ext s'; rw [Function.update_idem]
  simpa [φ, hftc, Real.norm_eq_abs] using
    intervalIntegral.norm_integral_le_of_norm_le_const (f := deriv φ) (a := a) (b := b) (C := M)
      fun t ht ↦ by rw [Real.norm_eq_abs, hderiv t]; exact hbound t (Set.Ioc_subset_Icc_self ht)

/-- One-dimensional Taylor remainder bound with top-order `boxLipschitzClass` regularity:
if $f \in C^{s-1}(\mathbb{R}^d)$ for $s \ge 1$, $\partial_j^{s-1} f \in \mathcal{D}^d$, and
$|\partial_j^s f(\mathrm{update}\;\bm{z}\;j\;t)| \le M$ on $\mathrm{uIcc}(z_j, z_j + h)$, then
the $(s-1)$-th Taylor expansion of $f$ along coordinate $j$ has remainder at most
$\frac{|h|^s}{(s-1)!} M$. -/
theorem abs_taylor_sub_le_of_boxLipschitzClass {d s : ℕ} (hs : 1 ≤ s)
    {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ (s - 1 : ℕ) f) (j : Fin d)
    (hbl : (partDeriv j)^[s - 1] f ∈ boxLipschitzClass d) (z : Fin d → ℝ) {h M : ℝ}
    (hM : 0 ≤ M)
    (hbound : ∀ t ∈ Set.uIcc (z j) (z j + h),
      |(partDeriv j)^[s] f (Function.update z j t)| ≤ M) :
    |f (Function.update z j (z j + h)) -
        ∑ m ∈ Finset.range s, (h ^ m / (m.factorial : ℝ)) * (partDeriv j)^[m] f z| ≤
      |h| ^ s / ((s - 1).factorial : ℝ) * M := by
  classical
  rcases eq_or_ne h 0 with rfl | hh
  · have hsum : ∑ m ∈ Finset.range s, ((0 : ℝ) ^ m / (m.factorial : ℝ)) * (partDeriv j)^[m] f z =
        f z := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro m _ hm0; simp [zero_pow hm0]
      · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0
    rw [add_zero, Function.update_eq_self, hsum, sub_self, abs_zero]; positivity
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hs
    cases n with
    | zero =>
      simp only [Nat.reduceAdd, Finset.range_one, Finset.sum_singleton, pow_zero,
        Nat.factorial_zero, Nat.cast_one, div_one, one_mul, Function.iterate_zero, id_eq,
        Nat.sub_self, pow_one]
      have h1 := abs_update_sub_le_of_mem_boxLipschitzClass (by simpa using hbl) j z
        (by simpa [Function.iterate_one] using hbound)
      rw [Function.update_eq_self, add_sub_cancel_left] at h1; linarith
    | succ k =>
      let φ : ℝ → ℝ := fun t ↦ f (Function.update z j t)
      let a : ℝ := z j
      let b : ℝ := z j + h
      have hab : a ≠ b := fun h' ↦ hh (by linarith)
      have hba : b - a = h := by ring
      have hupd_smooth : ContDiff ℝ (k + 1 : ℕ) (fun t : ℝ ↦ Function.update z j t) :=
        contDiff_pi.mpr fun l ↦ by
          by_cases hlj : l = j
          · subst hlj; simp only [Function.update_self]; fun_prop
          · simp only [Function.update_of_ne hlj]; fun_prop
      have hφ : ContDiff ℝ (k + 1 : ℕ) φ :=
        (by simpa using hf : ContDiff ℝ (k + 1 : ℕ) f).comp hupd_smooth
      have hiter : ∀ (m : ℕ) (t : ℝ),
          iteratedDeriv m φ t = (partDeriv j)^[m] f (Function.update z j t) := fun m t ↦ by
        rw [iterate_partDeriv_eq_iteratedDeriv, Function.update_self]
        congr 2; ext s'; rw [Function.update_idem]
      obtain ⟨ξ, hξ, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hab
        (by simpa [Nat.cast_add, Nat.cast_one] using hφ.contDiffOn :
          ContDiffOn ℝ (k + 1) φ (Set.uIcc a b))
      have htaylor : taylorWithinEval φ k (Set.uIcc a b) a b =
          ∑ m ∈ Finset.range (k + 1), (h ^ m / (m.factorial : ℝ)) * (partDeriv j)^[m] f z := by
        rw [taylor_within_apply]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hwithin : iteratedDerivWithin m φ (Set.uIcc a b) a = iteratedDeriv m φ a :=
          iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hab)
            (hφ.of_le (by exact_mod_cast Nat.le_of_lt (Finset.mem_range.mp hm))).contDiffAt
            Set.left_mem_uIcc
        rw [hwithin, hiter m a, Function.update_eq_self, hba, smul_eq_mul, div_eq_inv_mul,
          mul_comm ((m.factorial : ℝ)⁻¹)]
      have hdiff_eq : φ b - ∑ m ∈ Finset.range (k + 1 + 1),
            (h ^ m / (m.factorial : ℝ)) * (partDeriv j)^[m] f z =
          ((partDeriv j)^[k + 1] f (Function.update z j ξ) -
            (partDeriv j)^[k + 1] f (Function.update z j a)) *
            (h ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
        rw [Finset.sum_range_succ, ← sub_sub, ← htaylor, hrem, hba, hiter (k + 1) ξ,
          show (partDeriv j)^[k + 1] f z = (partDeriv j)^[k + 1] f (Function.update z j a) by
            rw [Function.update_eq_self]]
        ring
      have hsub : Set.uIcc a ξ ⊆ Set.uIcc a b :=
        Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.Ioo_subset_Icc_self hξ)
      have htop : |(partDeriv j)^[k + 1] f (Function.update z j ξ) -
          (partDeriv j)^[k + 1] f (Function.update z j a)| ≤ M * |ξ - a| :=
        abs_update_sub_le_of_mem_boxLipschitzClass (by simpa using hbl) j z fun t ht ↦ by
          rw [← Function.iterate_succ_apply' (partDeriv j) (k + 1)]
          exact hbound t (hsub ht)
      have hξ_dist : |ξ - a| ≤ |h| := by
        rw [← hba]
        rcases le_total a b with hle | hle
        · rw [Set.uIoo_of_le hle] at hξ
          rw [abs_of_nonneg (sub_nonneg.mpr hξ.1.le), abs_of_nonneg (sub_nonneg.mpr hle)]
          exact sub_le_sub_right hξ.2.le a
        · rw [Set.uIoo_of_ge hle] at hξ
          rw [abs_of_nonpos (sub_nonpos.mpr hξ.2.le), abs_of_nonpos (sub_nonpos.mpr hle)]
          linarith [hξ.1]
      change |φ b - ∑ m ∈ Finset.range (k + 1 + 1),
          (h ^ m / (m.factorial : ℝ)) * (partDeriv j)^[m] f z| ≤
        |h| ^ (k + 1 + 1) / (((k + 1 + 1) - 1).factorial : ℝ) * M
      have hfac_nonneg : (0 : ℝ) ≤ ((k + 1).factorial : ℝ) := Nat.cast_nonneg _
      rw [hdiff_eq, abs_mul, abs_div, abs_pow, abs_of_nonneg hfac_nonneg, Nat.add_sub_cancel]
      calc |(partDeriv j)^[k + 1] f (Function.update z j ξ) -
              (partDeriv j)^[k + 1] f (Function.update z j a)| *
            (|h| ^ (k + 1) / ((k + 1).factorial : ℝ))
          ≤ (M * |h|) * (|h| ^ (k + 1) / ((k + 1).factorial : ℝ)) :=
            mul_le_mul_of_nonneg_right (htop.trans (mul_le_mul_of_nonneg_left hξ_dist hM))
              (by positivity)
        _ = |h| ^ (k + 1 + 1) / ((k + 1).factorial : ℝ) * M := by rw [pow_succ]; ring

end Papers.arxiv_2312_10831
