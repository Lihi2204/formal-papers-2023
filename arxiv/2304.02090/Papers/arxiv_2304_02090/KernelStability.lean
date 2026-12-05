module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Kuznetsova, "Uniform stability of
   recovering the Sturm-Liouville operators with frozen argument", arXiv:2304.02090,
   https://arxiv.org/abs/2304.02090v1, DOI: https://doi.org/10.1007/s00025-023-01945-z. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02090.Defs
public import Papers.arxiv_2304_02090.CharFunDefs
public import Papers.arxiv_2304_02090.FourierParseval
public import Papers.arxiv_2304_02090.CharacteristicRep
public import Papers.arxiv_2304_02090.CanonicalProduct
public import Papers.arxiv_2304_02090.HadamardFactorization

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FinCases

/-!
# Uniform Stability of Characteristic-Function Kernels (Lemma 1 and Eigenvalue Analogue)

Infinite-product telescoping and Parseval stability estimates for the kernel $W \in L_2(0, \pi;
\mathbb{C})$ in `\eqref{Delta}` with respect to both eigenvalue perturbations $\{\Lambda_n -
\tilde\Lambda_n\}$ and spectral-root perturbations $\{n(\rho_n - \tilde\rho_n)\}$ in Lean with
standard Lean axioms for Maria Kuznetsova, *Uniform stability of recovering the Sturm-Liouville
operators with frozen argument* (`arXiv:2304.02090v1`, `main.tex`).

## Main declarations

* **Eigenvalue-perturbation kernel stability (`[B1]` analogue for all $\alpha, \beta$)**:
  `Papers.arxiv_2304_02090.exists_charFunFromW_stability_lambda`,
  `Papers.arxiv_2304_02090.exists_kernelW_stability_lambda`.
* **Lemma 1 (`\eqref{W}`, `main.tex:157–166`)**:
  `Papers.arxiv_2304_02090.lemma1_charFunFromW_stability`,
  `Papers.arxiv_2304_02090.lemma1_kernelW_stability`.

## Source correspondence

* `main.tex` (`arXiv:2304.02090v1`):
  - Section 2, **Lemma 1** / `\eqref{l2 bounded}`–`\eqref{W}` (`lines 157–168`):
    `lemma1_charFunFromW_stability`, `lemma1_kernelW_stability`.
  - Section 3, eigenvalue-perturbation analogue of Lemma 1 used in **Theorem 2**
    (`lines 280–284`): `exists_charFunFromW_stability_lambda`,
    `exists_kernelW_stability_lambda`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_02090

open Filter MeasureTheory Metric Set
open scoped ENNReal Interval Topology lp

/-! ### 1. Node separation and punctured canonical-product evaluation at $z_n^2$ -/

private lemma norm_asympNode_sq_sub_ge (α β : Fin 2) {k n : ℕ+} (hkn : k ≠ n) :
    (|(((k : ℕ) : ℤ) - ((n : ℕ) : ℤ) : ℝ)| * ((n : ℕ) : ℝ)) / 3 ≤
      ‖((asympNode α β k : ℝ) : ℂ) ^ 2 - ((asympNode α β n : ℝ) : ℂ) ^ 2‖ ∧
    1 ≤ |(((k : ℕ) : ℤ) - ((n : ℕ) : ℤ) : ℝ)| := by
  have hk1 : 1 ≤ (k : ℕ) := k.pos
  have hn1 : 1 ≤ (n : ℕ) := n.pos
  have hne_nat : (k : ℕ) ≠ (n : ℕ) := fun h ↦ hkn (PNat.eq h)
  have hsum3 : 3 ≤ (k : ℕ) + (n : ℕ) := by omega
  have hsum_r : (3 : ℝ) ≤ ((k : ℕ) : ℝ) + ((n : ℕ) : ℝ) := by exact_mod_cast hsum3
  have hα : ((α : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp α.isLt
  have hβ : ((β : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp β.isLt
  have hadd_lb : ((n : ℕ) : ℝ) / 3 ≤ asympNode α β k + asympNode α β n := by
    rw [asympNode_def, asympNode_def]; linarith
  have hsub_eq : asympNode α β k - asympNode α β n =
      ((((k : ℕ) : ℤ) - ((n : ℕ) : ℤ) : ℤ) : ℝ) := by
    rw [asympNode_def, asympNode_def]; push_cast; ring
  have hint_ge1 : (1 : ℝ) ≤ |(((k : ℕ) : ℤ) - ((n : ℕ) : ℤ) : ℝ)| := by
    have hne_int : ((k : ℕ) : ℤ) - ((n : ℕ) : ℤ) ≠ 0 := by omega
    have habs_int : (1 : ℤ) ≤ |((k : ℕ) : ℤ) - ((n : ℕ) : ℤ)| := Int.one_le_abs hne_int
    have hcast : (|((k : ℕ) : ℤ) - ((n : ℕ) : ℤ)| : ℝ) =
        |(((k : ℕ) : ℤ) - ((n : ℕ) : ℤ) : ℝ)| := by push_cast; rfl
    linarith [show (1 : ℝ) ≤ (|((k : ℕ) : ℤ) - ((n : ℕ) : ℤ)| : ℝ) by exact_mod_cast habs_int]
  refine ⟨?_, hint_ge1⟩
  have hcast_norm : ‖((asympNode α β k : ℝ) : ℂ) ^ 2 - ((asympNode α β n : ℝ) : ℂ) ^ 2‖ =
      |asympNode α β k - asympNode α β n| * (asympNode α β k + asympNode α β n) := by
    have hc : ((asympNode α β k : ℝ) : ℂ) ^ 2 - ((asympNode α β n : ℝ) : ℂ) ^ 2 =
        ((asympNode α β k ^ 2 - asympNode α β n ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hc, Complex.norm_real, Real.norm_eq_abs,
      show asympNode α β k ^ 2 - asympNode α β n ^ 2 =
        (asympNode α β k - asympNode α β n) * (asympNode α β k + asympNode α β n) by ring,
      abs_mul, abs_of_nonneg (add_nonneg (asympNode_nonneg α β k) (asympNode_nonneg α β n))]
  rw [hcast_norm, hsub_eq]
  have hcast2 : |((((k : ℕ) : ℤ) - ((n : ℕ) : ℤ) : ℤ) : ℝ)| =
      |(((k : ℕ) : ℤ) - ((n : ℕ) : ℤ) : ℝ)| := by push_cast; rfl
  rw [hcast2]
  calc (|(((k : ℕ) : ℤ) - ((n : ℕ) : ℤ) : ℝ)| * ((n : ℕ) : ℝ)) / 3
      = |(((k : ℕ) : ℤ) - ((n : ℕ) : ℤ) : ℝ)| * (((n : ℕ) : ℝ) / 3) := by ring
    _ ≤ |(((k : ℕ) : ℤ) - ((n : ℕ) : ℤ) : ℝ)| * (asympNode α β k + asympNode α β n) :=
        mul_le_mul_of_nonneg_left hadd_lb (abs_nonneg _)

private noncomputable def puncturedUnperturbed (α β : Fin 2) (n : ℕ+) (μ : ℂ) : ℂ :=
  canonicalSpecConst α β *
    ∏' k : ℕ+, (if k = n then 1
      else canonicalSpecFactor α β (fun m ↦ ((asympNode α β m : ℝ) : ℂ) ^ 2) k μ)

private lemma multipliable_puncturedFactor (α β : Fin 2) (n : ℕ+) (μ : ℂ) :
    Multipliable (fun k : ℕ+ ↦ if k = n then 1
      else canonicalSpecFactor α β (fun m ↦ ((asympNode α β m : ℝ) : ℂ) ^ 2) k μ) := by
  let f : ℕ+ → ℂ := fun k ↦
    canonicalSpecFactor α β (fun m ↦ ((asympNode α β m : ℝ) : ℂ) ^ 2) k μ
  let g₂ : ℕ+ → ℂ := fun k ↦ if k = n then 1 else f k
  have hsum : Summable (fun k : ℕ+ ↦ ‖if k = 1 ∨ k = n then (0 : ℂ) else f k - 1‖) := by
    let R : ℝ := ‖μ‖
    have h1 : Summable (fun k : ℕ+ ↦ 4 * R * (((k : ℕ) : ℝ) ^ 2)⁻¹) := by
      have hs : Summable (fun k : ℕ ↦ ((k : ℝ) ^ 2)⁻¹) := by
        simp only [← one_div]; exact Real.summable_one_div_nat_pow.mpr (by norm_num)
      exact (hs.comp_injective PNat.coe_injective).mul_left (4 * R)
    refine h1.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    by_cases hk : k = 1 ∨ k = n
    · simp only [hk, ↓reduceIte, norm_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg μ)) (by positivity)
    · simp only [hk, ↓reduceIte]
      have hk1 : k ≠ 1 := fun h ↦ hk (Or.inl h)
      have hne1 : ¬ (α = 1 ∧ β = 1 ∧ k = 1) := fun h ↦ hk1 h.2.2
      have hzk_pos : 0 < asympNode α β k := asympNode_pos_iff.mpr hne1
      have hzk_ne : ((asympNode α β k : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hzk_pos.ne'
      have hsub : f k - 1 = -μ / ((asympNode α β k : ℝ) : ℂ) ^ 2 := by
        dsimp [f]; rw [canonicalSpecFactor_of_ne _ hne1]; field_simp [hzk_ne]; ring
      have hhalf : ((k : ℕ) : ℝ) / 2 ≤ asympNode α β k := by
        have hk_nat : 1 ≠ (k : ℕ) := fun h ↦ hk1 (PNat.eq h.symm)
        have hk2 : (2 : ℝ) ≤ ((k : ℕ) : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt (lt_of_le_of_ne k.pos hk_nat)
        rw [asympNode_def]
        have hα : ((α : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp α.isLt
        have hβ : ((β : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp β.isLt
        linarith
      have hsq : ((k : ℕ) : ℝ) ^ 2 / 4 ≤ asympNode α β k ^ 2 := by
        nlinarith [show (0 : ℝ) ≤ ((k : ℕ) : ℝ) / 2 by positivity]
      have hden_norm : ‖((asympNode α β k : ℝ) : ℂ) ^ 2‖ = asympNode α β k ^ 2 := by
        rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hzk_pos.le]
      rw [hsub, norm_div, norm_neg, hden_norm]
      calc ‖μ‖ / asympNode α β k ^ 2 ≤ R / (((k : ℕ) : ℝ) ^ 2 / 4) :=
            div_le_div₀ (norm_nonneg μ) le_rfl (by positivity) hsq
        _ = 4 * R * (((k : ℕ) : ℝ) ^ 2)⁻¹ := by ring
  let head : ℕ+ → ℂ := fun k ↦ if k = 1 then g₂ 1 else 1
  let rest : ℕ+ → ℂ := fun k ↦ 1 + if k = 1 ∨ k = n then (0 : ℂ) else f k - 1
  have hhead : Multipliable head := ⟨g₂ 1, hasProd_ite_eq 1 (g₂ 1)⟩
  have hrest : Multipliable rest := multipliable_one_add_of_summable hsum
  have heq : (fun k : ℕ+ ↦ head k * rest k) = g₂ := funext fun k ↦ by
    by_cases hk1 : k = 1
    · subst hk1; simp [head, rest]
    · by_cases hkn : k = n
      · subst hkn; simp [head, rest, g₂, hk1]
      · simp [head, rest, g₂, hk1, hkn]
  change Multipliable g₂
  rw [← heq]; exact hhead.mul hrest

private lemma unperturbedCharFun_eq_mul_punctured (α β : Fin 2) (n : ℕ+) (μ : ℂ) :
    unperturbedCharFun α β μ =
      canonicalSpecFactor α β (fun m ↦ ((asympNode α β m : ℝ) : ℂ) ^ 2) n μ *
        puncturedUnperturbed α β n μ := by
  let f : ℕ+ → ℂ := fun k ↦
    canonicalSpecFactor α β (fun m ↦ ((asympNode α β m : ℝ) : ℂ) ^ 2) k μ
  let g₁ : ℕ+ → ℂ := fun k ↦ if k = n then f n else 1
  let g₂ : ℕ+ → ℂ := fun k ↦ if k = n then 1 else f k
  have hg₁ : HasProd g₁ (f n) := hasProd_ite_eq n (f n)
  have hg₂ : Multipliable g₂ := multipliable_puncturedFactor α β n μ
  have hprod : (∏' k : ℕ+, f k) = f n * ∏' k : ℕ+, g₂ k := by
    have hp := hg₁.mul hg₂.hasProd
    have hfn : (fun k : ℕ+ ↦ g₁ k * g₂ k) = f := funext fun k ↦ by
      by_cases hkn : k = n <;> simp [g₁, g₂, hkn]
    rw [hfn] at hp; exact hp.tprod_eq
  rw [← canonicalSpecProd_asympNodes α β μ, canonicalSpecProd_apply]
  dsimp [puncturedUnperturbed, f, g₂] at hprod ⊢
  rw [hprod]; ring

private lemma continuous_puncturedUnperturbed (α β : Fin 2) (n : ℕ+) :
    Continuous (puncturedUnperturbed α β n) := by
  let g : ℕ+ → ℂ → ℂ := fun k μ ↦
    if k = n then 1
    else canonicalSpecFactor α β (fun m ↦ ((asympNode α β m : ℝ) : ℂ) ^ 2) k μ
  have hg_cts : ∀ k : ℕ+, Continuous (g k) := fun k ↦ by
    by_cases hkn : k = n
    · simp only [g, hkn, ↓reduceIte]; exact continuous_const
    · have heq : g k = canonicalSpecFactor α β (fun m ↦ ((asympNode α β m : ℝ) : ℂ) ^ 2) k :=
        funext fun μ ↦ ite_eq_right hkn
      rw [heq]
      by_cases hn1 : α = 1 ∧ β = 1 ∧ k = 1
      · rcases hn1 with ⟨rfl, rfl, rfl⟩
        rw [funext (canonicalSpecFactor_one_one_one _)]; exact continuous_const.sub continuous_id
      · rw [funext (canonicalSpecFactor_of_ne _ hn1)]
        exact (continuous_const.sub continuous_id).div_const _
  have hloc : HasProdLocallyUniformly g (fun μ ↦ ∏' k : ℕ+, g k μ) := by
    refine (MultipliableLocallyUniformly.hasProdLocallyUniformly ⟨fun μ ↦ ∏' k : ℕ+, g k μ,
      hasProdLocallyUniformly_of_forall_compact fun K hK ↦ ?_⟩)
    have hexR : ∃ R : ℝ, 0 ≤ R ∧ ∀ μ ∈ K, ‖μ‖ ≤ R := by
      rcases K.eq_empty_or_nonempty with rfl | hne
      · exact ⟨0, le_rfl, fun _ h ↦ h.elim⟩
      · obtain ⟨μ_max, _, hmax⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
        exact ⟨‖μ_max‖, norm_nonneg _, fun μ hμ ↦ hmax hμ⟩
    obtain ⟨R, hR0, hmax⟩ := hexR
    let u : ℕ+ → ℝ := fun k ↦ 4 * R * (((k : ℕ) : ℝ) ^ 2)⁻¹
    have hu : Summable u := by
      have hs : Summable (fun k : ℕ ↦ ((k : ℝ) ^ 2)⁻¹) := by
        simp only [← one_div]; exact Real.summable_one_div_nat_pow.mpr (by norm_num)
      exact (hs.comp_injective PNat.coe_injective).mul_left (4 * R)
    have hcof : ∀ᶠ k : ℕ+ in cofinite, ∀ μ ∈ K, ‖g k μ - 1‖ ≤ u k := by
      refine Filter.eventually_cofinite.mpr
        (((Set.finite_singleton (1 : ℕ+)).union (Set.finite_singleton n)).subset fun k hk ↦ ?_)
      by_contra hnot
      simp only [Set.mem_union, Set.mem_singleton_iff, not_or] at hnot
      apply hk; intro μ hμ
      have hne1 : ¬ (α = 1 ∧ β = 1 ∧ k = 1) := fun h ↦ hnot.1 h.2.2
      have hzk_pos : 0 < asympNode α β k := asympNode_pos_iff.mpr hne1
      have hzk_ne : ((asympNode α β k : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hzk_pos.ne'
      have hgk : g k μ - 1 = -μ / ((asympNode α β k : ℝ) : ℂ) ^ 2 := by
        simp only [g, hnot.2, ↓reduceIte, canonicalSpecFactor_of_ne _ hne1]
        field_simp [hzk_ne]; ring
      have hhalf : ((k : ℕ) : ℝ) / 2 ≤ asympNode α β k := by
        have hk_nat : 1 ≠ (k : ℕ) := fun h ↦ hnot.1 (PNat.eq h.symm)
        have hk2 : (2 : ℝ) ≤ ((k : ℕ) : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt (lt_of_le_of_ne k.pos hk_nat)
        rw [asympNode_def]
        have hα : ((α : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp α.isLt
        have hβ : ((β : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp β.isLt
        linarith
      have hsq : ((k : ℕ) : ℝ) ^ 2 / 4 ≤ asympNode α β k ^ 2 := by
        nlinarith [show (0 : ℝ) ≤ ((k : ℕ) : ℝ) / 2 by positivity]
      have hden_norm : ‖((asympNode α β k : ℝ) : ℂ) ^ 2‖ = asympNode α β k ^ 2 := by
        rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hzk_pos.le]
      rw [hgk, norm_div, norm_neg, hden_norm]
      calc ‖μ‖ / asympNode α β k ^ 2 ≤ R / (((k : ℕ) : ℝ) ^ 2 / 4) :=
            div_le_div₀ hR0 (hmax μ hμ) (by positivity) hsq
        _ = u k := by dsimp [u]; ring
    have h1 := Summable.hasProdUniformlyOn_one_add hK hu hcof fun k ↦
      ((hg_cts k).sub continuous_const).continuousOn
    rw [hasProdUniformlyOn_iff_tendstoUniformlyOn]
    exact (h1.tendstoUniformlyOn.congr_right fun μ _ ↦ by simp_rw [add_sub_cancel]).congr
      (Eventually.of_forall fun s μ _ ↦ by simp_rw [add_sub_cancel])
  have hcts_prod : Continuous (fun μ ↦ ∏' k : ℕ+, g k μ) :=
    hloc.continuous (Eventually.of_forall fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simp [continuous_const]
      | @insert a s ha ih =>
        have heq : (fun μ ↦ ∏ i ∈ insert a s, g i μ) = fun μ ↦ g a μ * ∏ i ∈ s, g i μ :=
          funext fun _ ↦ Finset.prod_insert ha
        rw [heq]; exact (hg_cts a).mul ih).frequently
  exact continuous_const.mul hcts_prod

private lemma norm_trigMode_modeDiff_asympNode_add_le (α β : Fin 2) (n : ℕ+) {t : ℝ}
    (ht : 0 ≤ t) :
    ‖trigMode (modeDiff α β) ((Real.pi : ℂ) * ((asympNode α β n + t : ℝ) : ℂ))‖ ≤
      Real.pi * t := by
  have hcast : (Real.pi : ℂ) * ((asympNode α β n + t : ℝ) : ℂ) =
      ((Real.pi * asympNode α β n + Real.pi * t : ℝ) : ℂ) := by push_cast; ring
  have hsin_le : |Real.sin (Real.pi * t)| ≤ Real.pi * t :=
    (Real.abs_sin_le_abs (x := Real.pi * t)).trans_eq
      (abs_of_nonneg (mul_nonneg Real.pi_pos.le ht))
  rw [hcast]
  rcases Fin.exists_fin_two.mp ⟨α, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨β, rfl⟩ with rfl | rfl
  · rw [modeDiff_zero_zero, trigMode_zero, ← Complex.ofReal_sin, Complex.norm_real,
      Real.norm_eq_abs, asympNode_zero_zero,
      show Real.pi * ((n : ℕ) : ℝ) + Real.pi * t = Real.pi * t + (n : ℕ) * Real.pi by ring,
      Real.sin_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact hsin_le
  · rw [modeDiff_zero_one, trigMode_one, ← Complex.ofReal_cos, Complex.norm_real,
      Real.norm_eq_abs, asympNode_zero_one,
      show Real.pi * (((n : ℕ) : ℝ) - 1 / 2) + Real.pi * t =
        (Real.pi * t - Real.pi / 2) + (n : ℕ) * Real.pi by ring,
      Real.cos_add_nat_mul_pi,
      show Real.cos (Real.pi * t - Real.pi / 2) = Real.sin (Real.pi * t) by
        rw [sub_eq_add_neg, Real.cos_add, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two,
          Real.sin_pi_div_two]; ring,
      abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact hsin_le
  · rw [modeDiff_one_zero, trigMode_one, ← Complex.ofReal_cos, Complex.norm_real,
      Real.norm_eq_abs, asympNode_one_zero,
      show Real.pi * (((n : ℕ) : ℝ) - 1 / 2) + Real.pi * t =
        (Real.pi * t - Real.pi / 2) + (n : ℕ) * Real.pi by ring,
      Real.cos_add_nat_mul_pi,
      show Real.cos (Real.pi * t - Real.pi / 2) = Real.sin (Real.pi * t) by
        rw [sub_eq_add_neg, Real.cos_add, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two,
          Real.sin_pi_div_two]; ring,
      abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact hsin_le
  · let m : ℕ := (n : ℕ) - 1
    have hnm : ((n : ℕ) : ℝ) - 1 = (m : ℝ) := by
      have hk : (n : ℕ) = m + 1 := (Nat.sub_add_cancel n.pos).symm
      rw [hk]; push_cast; ring
    rw [modeDiff_one_one, trigMode_zero, ← Complex.ofReal_sin, Complex.norm_real,
      Real.norm_eq_abs, asympNode_one_one, hnm,
      show Real.pi * (m : ℝ) + Real.pi * t = Real.pi * t + m * Real.pi by ring,
      Real.sin_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact hsin_le

private noncomputable def unpScaleFactor (α β : Fin 2) (n : ℕ+) : ℂ :=
  ((asympNode α β n : ℝ) : ℂ) ^ (2 - (α : ℕ) - (β : ℕ)) *
    (if α = 1 ∧ β = 1 ∧ n = 1 then (1 : ℂ) else (((asympNode α β n : ℝ) : ℂ) ^ 2)⁻¹) *
    puncturedUnperturbed α β n (((asympNode α β n : ℝ) : ℂ) ^ 2)

private lemma norm_unpScaleFactor_le_pi (α β : Fin 2) (n : ℕ+) :
    ‖unpScaleFactor α β n‖ ≤ Real.pi := by
  let tseq : ℕ → ℝ := fun m ↦ (((m + 1 : ℕ) : ℝ))⁻¹
  have ht_tend : Tendsto tseq atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  let μseq : ℕ → ℂ := fun m ↦ ((asympNode α β n + tseq m : ℝ) : ℂ) ^ 2
  have hμ_tend : Tendsto μseq atTop (𝓝 (((asympNode α β n : ℝ) : ℂ) ^ 2)) := by
    have hadd : Tendsto (fun m : ℕ ↦ asympNode α β n + tseq m) atTop
        (𝓝 (asympNode α β n)) := by
      simpa using (tendsto_const_nhds (x := asympNode α β n)).add ht_tend
    have h1 : Tendsto (fun m : ℕ ↦ ((asympNode α β n + tseq m : ℝ) : ℂ)) atTop
        (𝓝 ((asympNode α β n : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.continuousAt.tendsto).comp hadd
    exact (continuous_pow 2).continuousAt.tendsto.comp h1
  let c : ℝ := asympNode α β n ^ (2 - (α : ℕ) - (β : ℕ)) *
    if α = 1 ∧ β = 1 ∧ n = 1 then 1 else (asympNode α β n ^ 2)⁻¹
  have hc_nn : 0 ≤ c := by
    dsimp [c]
    exact mul_nonneg (pow_nonneg (asympNode_nonneg α β n) _) (by split_ifs <;> positivity)
  have hnorm_eq : ‖unpScaleFactor α β n‖ =
      c * ‖puncturedUnperturbed α β n (((asympNode α β n : ℝ) : ℂ) ^ 2)‖ := by
    dsimp [unpScaleFactor, c]
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (asympNode_nonneg α β n)]
    congr 1; congr 1
    split_ifs
    · simp
    · rw [norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg (asympNode_nonneg α β n)]
  rw [hnorm_eq]
  have hlhs_tend : Tendsto (fun m : ℕ ↦ c * ‖puncturedUnperturbed α β n (μseq m)‖) atTop
      (𝓝 (c * ‖puncturedUnperturbed α β n (((asympNode α β n : ℝ) : ℂ) ^ 2)‖)) :=
    (((continuous_puncturedUnperturbed α β n).norm.continuousAt.tendsto).comp hμ_tend).const_mul c
  refine le_of_tendsto' hlhs_tend fun m ↦ ?_
  let t : ℝ := tseq m
  have ht_pos : 0 < t := by dsimp [t, tseq]; positivity
  let z : ℝ := asympNode α β n
  have hz_nn : 0 ≤ z := asympNode_nonneg α β n
  let ρ : ℝ := z + t
  have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith
  have hρ_ne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ_pos.ne'
  have hid := congrArg norm (unperturbedCharFun_eq_mul_punctured α β n ((ρ : ℂ) ^ 2))
  rw [norm_mul] at hid
  have hunp_le : ‖unperturbedCharFun α β ((ρ : ℂ) ^ 2)‖ ≤
      Real.pi * t * ρ ^ (((α : ℕ) : ℤ) + ((β : ℕ) : ℤ) - 1) := by
    rw [unperturbedCharFun_sq_of_ne_zero α β hρ_ne, norm_div, norm_mul, norm_pow, norm_neg,
      norm_one, one_pow, one_mul, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
    have htrig := norm_trigMode_modeDiff_asympNode_add_le α β n ht_pos.le
    calc ‖trigMode (modeDiff α β) ((Real.pi : ℂ) * (ρ : ℂ))‖ /
            ρ ^ ((1 : ℤ) - ((α : ℕ) : ℤ) - ((β : ℕ) : ℤ))
        ≤ (Real.pi * t) / ρ ^ ((1 : ℤ) - ((α : ℕ) : ℤ) - ((β : ℕ) : ℤ)) :=
          div_le_div_of_nonneg_right htrig (zpow_nonneg hρ_pos.le _)
      _ = Real.pi * t * ρ ^ (((α : ℕ) : ℤ) + ((β : ℕ) : ℤ) - 1) := by
          rw [div_eq_mul_inv, ← zpow_neg]
          congr 2; ring
  have hfac_norm : ‖canonicalSpecFactor α β (fun k ↦ ((asympNode α β k : ℝ) : ℂ) ^ 2) n
      ((ρ : ℂ) ^ 2)‖ =
      (if α = 1 ∧ β = 1 ∧ n = 1 then 1 else (z ^ 2)⁻¹) * (t * (2 * z + t)) := by
    have hdiff : ‖((z : ℂ) ^ 2 - (ρ : ℂ) ^ 2)‖ = t * (2 * z + t) := by
      have hc : (z : ℂ) ^ 2 - (ρ : ℂ) ^ 2 = ((-(t * (2 * z + t)) : ℝ) : ℂ) := by
        dsimp [ρ]; push_cast; ring
      rw [hc, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
    by_cases hn1 : α = 1 ∧ β = 1 ∧ n = 1
    · rcases hn1 with ⟨rfl, rfl, rfl⟩
      simp only [and_self, ↓reduceIte, one_mul, canonicalSpecFactor_one_one_one]
      exact hdiff
    · simp only [hn1, ↓reduceIte, canonicalSpecFactor_of_ne _ hn1]
      rw [norm_div, hdiff, norm_pow, Complex.norm_real, Real.norm_of_nonneg hz_nn,
        div_eq_inv_mul]
  change c * ‖puncturedUnperturbed α β n ((ρ : ℂ) ^ 2)‖ ≤ Real.pi
  have hmul_le : z ^ (2 - (α : ℕ) - (β : ℕ)) *
      (‖canonicalSpecFactor α β (fun k ↦ ((asympNode α β k : ℝ) : ℂ) ^ 2) n ((ρ : ℂ) ^ 2)‖ *
        ‖puncturedUnperturbed α β n ((ρ : ℂ) ^ 2)‖) ≤
      z ^ (2 - (α : ℕ) - (β : ℕ)) *
        (Real.pi * t * ρ ^ (((α : ℕ) : ℤ) + ((β : ℕ) : ℤ) - 1)) :=
    mul_le_mul_of_nonneg_left (hid.symm.trans_le hunp_le) (pow_nonneg hz_nn _)
  rw [hfac_norm] at hmul_le
  have hlhs_rw : z ^ (2 - (α : ℕ) - (β : ℕ)) *
      (((if α = 1 ∧ β = 1 ∧ n = 1 then 1 else (z ^ 2)⁻¹) * (t * (2 * z + t))) *
        ‖puncturedUnperturbed α β n ((ρ : ℂ) ^ 2)‖) =
      (t * (2 * z + t)) * (c * ‖puncturedUnperturbed α β n ((ρ : ℂ) ^ 2)‖) := by
    dsimp [c, z]; ring
  rw [hlhs_rw] at hmul_le
  have hpos_den : 0 < t * (2 * z + t) := by positivity
  refine (le_of_mul_le_mul_left (hmul_le.trans ?_) hpos_den)
  have hπt : 0 ≤ Real.pi * t := mul_nonneg Real.pi_pos.le ht_pos.le
  rcases Fin.exists_fin_two.mp ⟨α, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨β, rfl⟩ with rfl | rfl
  · simp only [Fin.val_zero, Nat.sub_zero, Nat.cast_zero, zero_add, zero_sub, zpow_neg_one]
    rw [show Real.pi * t * ρ⁻¹ = (Real.pi * t) / ρ from rfl, ← mul_div_assoc, div_le_iff₀ hρ_pos]
    have hle : z ^ 2 * (Real.pi * t) ≤ ((2 * z + t) * ρ) * (Real.pi * t) :=
      mul_le_mul_of_nonneg_right (by dsimp [ρ]; nlinarith) hπt
    linarith
  · simp only [Fin.val_zero, Fin.val_one, Nat.sub_zero, show 2 - 1 = 1 by decide, pow_one,
      Nat.cast_zero, Nat.cast_one, zero_add, sub_self, zpow_zero, mul_one]
    have hle : z * (Real.pi * t) ≤ (2 * z + t) * (Real.pi * t) :=
      mul_le_mul_of_nonneg_right (by linarith) hπt
    linarith
  · simp only [Fin.val_one, Fin.val_zero, show 2 - 1 = 1 by decide, pow_one,
      Nat.cast_one, Nat.cast_zero, add_zero, sub_self, zpow_zero, mul_one]
    have hle : z * (Real.pi * t) ≤ (2 * z + t) * (Real.pi * t) :=
      mul_le_mul_of_nonneg_right (by linarith) hπt
    linarith
  · simp only [Fin.val_one, Nat.sub_self, pow_zero, one_mul, Nat.cast_one,
      show (1 : ℤ) + 1 - 1 = 1 by decide, zpow_one]
    have hle : (Real.pi * t) * ρ ≤ (Real.pi * t) * (2 * z + t) :=
      mul_le_mul_of_nonneg_left (by dsimp [ρ]; linarith) hπt
    linarith

/-- Public verification check that `‖unpScaleFactor α β n‖` is bounded by `π`. -/
theorem exists_unpScaleFactor_bound (α β : Fin 2) (n : ℕ+) :
    ∃ κ : ℂ, ‖κ‖ ≤ Real.pi ∧
      ∀ {Λ : ℕ+ → ℂ}, Memℓp (fun k : ℕ+ ↦ Λ k - ((asympNode α β k : ℝ) : ℂ) ^ 2) 2 →
        ((asympNode α β n : ℝ) : ℂ) ^ (2 - (α : ℕ) - (β : ℕ)) *
            canonicalSpecProd α β Λ (((asympNode α β n : ℝ) : ℂ) ^ 2) =
          κ * (Λ n - ((asympNode α β n : ℝ) : ℂ) ^ 2) *
            ∏' k : ℕ+, (1 + if k = n then (0 : ℂ)
              else (Λ k - ((asympNode α β k : ℝ) : ℂ) ^ 2) /
                (((asympNode α β k : ℝ) : ℂ) ^ 2 - ((asympNode α β n : ℝ) : ℂ) ^ 2)) := by
  refine ⟨unpScaleFactor α β n, norm_unpScaleFactor_le_pi α β n, fun {Λ} hΛ ↦ ?_⟩
  let μ₀ : ℂ := ((asympNode α β n : ℝ) : ℂ) ^ 2
  let f : ℕ+ → ℂ := fun k ↦ canonicalSpecFactor α β Λ k μ₀
  let f₀ : ℕ+ → ℂ := fun k ↦
    canonicalSpecFactor α β (fun m ↦ ((asympNode α β m : ℝ) : ℂ) ^ 2) k μ₀
  let r : ℕ+ → ℂ := fun k ↦ 1 + if k = n then (0 : ℂ)
    else (Λ k - ((asympNode α β k : ℝ) : ℂ) ^ 2) /
      (((asympNode α β k : ℝ) : ℂ) ^ 2 - μ₀)
  have hr_sum : Summable (fun k : ℕ+ ↦ ‖if k = n then (0 : ℂ)
      else (Λ k - ((asympNode α β k : ℝ) : ℂ) ^ 2) /
        (((asympNode α β k : ℝ) : ℂ) ^ 2 - μ₀)‖) := by
    have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    have hδ2 : Summable (fun k : ℕ+ ↦ ‖Λ k - ((asympNode α β k : ℝ) : ℂ) ^ 2‖ ^ 2) := by
      simpa using hΛ.summable hp
    have hinv2 : Summable (fun k : ℕ+ ↦ if k = n then (0 : ℝ)
        else (|(((k : ℕ) : ℤ) - ((n : ℕ) : ℤ) : ℝ)| ^ 2)⁻¹) := by
      let sh : ℕ+ → ℤ := fun k ↦ ((k : ℕ) : ℤ) - ((n : ℕ) : ℤ)
      have hsh_inj : Function.Injective sh := fun a b h ↦ PNat.eq (by dsimp [sh] at h; omega)
      have hz_sum : Summable (fun j : ℤ ↦ if j = 0 then (0 : ℝ) else ((j : ℝ) ^ 2)⁻¹) := by
        refine Summable.of_nat_of_neg ?_ ?_
        · have h1 := Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
          refine h1.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) fun m ↦ ?_
          by_cases hm0 : m = 0 <;> simp [hm0]
        · have h1 := Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
          refine h1.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) fun m ↦ ?_
          by_cases hm0 : m = 0 <;> simp [hm0]
      refine (hz_sum.comp_injective hsh_inj).congr fun k ↦ ?_
      dsimp [Function.comp_def, sh]
      by_cases hkn : k = n
      · subst hkn; simp
      · have hne : ((k : ℕ) : ℤ) - ((n : ℕ) : ℤ) ≠ 0 := fun h ↦ hkn (PNat.eq (by omega))
        simp only [hne, hkn, ↓reduceIte, sq_abs]; push_cast; rfl
    refine ((hδ2.add hinv2).mul_left (3 / 2 : ℝ)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    by_cases hkn : k = n
    · simp only [hkn, ↓reduceIte, norm_zero]; positivity
    · simp only [hkn, ↓reduceIte, norm_div]
      obtain ⟨hden, hd1⟩ := norm_asympNode_sq_sub_ge α β hkn
      let d : ℝ := |(((k : ℕ) : ℤ) - ((n : ℕ) : ℤ) : ℝ)|
      have hd_pos : 0 < d := lt_of_lt_of_le zero_lt_one hd1
      have hn1 : (1 : ℝ) ≤ ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
      have hden' : d / 3 ≤ ‖((asympNode α β k : ℝ) : ℂ) ^ 2 - μ₀‖ :=
        (div_le_div_of_nonneg_right (by nlinarith) (by norm_num)).trans hden
      have ham : ‖Λ k - ((asympNode α β k : ℝ) : ℂ) ^ 2‖ / d ≤
          (‖Λ k - ((asympNode α β k : ℝ) : ℂ) ^ 2‖ ^ 2 + (d ^ 2)⁻¹) / 2 := by
        have hsq := sq_nonneg (‖Λ k - ((asympNode α β k : ℝ) : ℂ) ^ 2‖ - d⁻¹)
        have hinv2' : (d⁻¹) ^ 2 = (d ^ 2)⁻¹ := inv_pow d 2
        rw [div_eq_mul_inv]; nlinarith
      calc ‖Λ k - ((asympNode α β k : ℝ) : ℂ) ^ 2‖ /
              ‖((asympNode α β k : ℝ) : ℂ) ^ 2 - μ₀‖
          ≤ ‖Λ k - ((asympNode α β k : ℝ) : ℂ) ^ 2‖ / (d / 3) :=
            div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hden'
        _ = 3 * (‖Λ k - ((asympNode α β k : ℝ) : ℂ) ^ 2‖ / d) := by ring
        _ ≤ (3 / 2) * (‖Λ k - ((asympNode α β k : ℝ) : ℂ) ^ 2‖ ^ 2 + (d ^ 2)⁻¹) := by
            linarith
  have hg₁ : HasProd (fun k : ℕ+ ↦ if k = n then f n else 1) (f n) := hasProd_ite_eq n (f n)
  let g₀ : ℕ+ → ℂ := fun k ↦ if k = n then 1 else f₀ k
  have hg₀ : Multipliable g₀ := multipliable_puncturedFactor α β n μ₀
  have hr_mult : Multipliable r := multipliable_one_add_of_summable hr_sum
  have hfn_eq : (fun k : ℕ+ ↦ (if k = n then f n else 1) * (g₀ k * r k)) = f :=
    funext fun k ↦ by
      by_cases hkn : k = n
      · subst hkn; simp [g₀, r]
      · simp only [hkn, ↓reduceIte, one_mul, g₀, r, f, f₀]
        obtain ⟨hden, hd1⟩ := norm_asympNode_sq_sub_ge α β hkn
        have hd_pos : 0 < (|(((k : ℕ) : ℤ) - ((n : ℕ) : ℤ) : ℝ)| * ((n : ℕ) : ℝ)) / 3 :=
          div_pos (mul_pos (lt_of_lt_of_le zero_lt_one hd1) (Nat.cast_pos.mpr n.pos))
            (by norm_num)
        have hden_ne : ((asympNode α β k : ℝ) : ℂ) ^ 2 - μ₀ ≠ 0 :=
          norm_ne_zero_iff.mp (lt_of_lt_of_le hd_pos hden).ne'
        by_cases hk1 : α = 1 ∧ β = 1 ∧ k = 1
        · rcases hk1 with ⟨rfl, rfl, rfl⟩
          rw [canonicalSpecFactor_one_one_one, canonicalSpecFactor_one_one_one]
          have hz1 : asympNode 1 1 1 = 0 := by simp
          rw [hz1, Complex.ofReal_zero] at hden_ne ⊢
          field_simp [hden_ne]; ring
        · rw [canonicalSpecFactor_of_ne _ hk1, canonicalSpecFactor_of_ne _ hk1]
          have hzk_ne : ((asympNode α β k : ℝ) : ℂ) ^ 2 ≠ 0 :=
            pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (asympNode_pos_iff.mpr hk1).ne')
          field_simp [hzk_ne, hden_ne]; ring
  have hprod_all := (hg₁.mul (hg₀.hasProd.mul hr_mult.hasProd)).tprod_eq
  rw [hfn_eq] at hprod_all
  change (∏' k : ℕ+, f k) = f n * ((∏' k : ℕ+, g₀ k) * ∏' k : ℕ+, r k) at hprod_all
  have hfn_val : f n = (if α = 1 ∧ β = 1 ∧ n = 1 then (1 : ℂ)
      else (((asympNode α β n : ℝ) : ℂ) ^ 2)⁻¹) *
      (Λ n - ((asympNode α β n : ℝ) : ℂ) ^ 2) := by
    dsimp [f, μ₀]
    by_cases hn1 : α = 1 ∧ β = 1 ∧ n = 1
    · rcases hn1 with ⟨rfl, rfl, rfl⟩
      simp
    · simp only [hn1, ↓reduceIte, canonicalSpecFactor_of_ne _ hn1, div_eq_inv_mul]
  rw [canonicalSpecProd_apply]
  change ((asympNode α β n : ℝ) : ℂ) ^ (2 - (α : ℕ) - (β : ℕ)) *
      (canonicalSpecConst α β * ∏' k : ℕ+, f k) =
    unpScaleFactor α β n * (Λ n - ((asympNode α β n : ℝ) : ℂ) ^ 2) * ∏' k : ℕ+, r k
  rw [hprod_all, hfn_val]
  dsimp [unpScaleFactor, puncturedUnperturbed, g₀, f₀, μ₀]
  ring

/-! ### 2. Infinite-product telescoping and Lemma 1 kernel stability bounds -/

private lemma norm_finset_prod_one_add_le (s : Finset ℕ+) (u : ℕ+ → ℂ) :
    ‖∏ k ∈ s, (1 + u k)‖ ≤ Real.exp (∑ k ∈ s, ‖u k‖) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, norm_mul, Real.exp_add]
    have h1 : ‖1 + u a‖ ≤ Real.exp ‖u a‖ :=
      (norm_add_le 1 (u a)).trans (by rw [norm_one]; linarith [Real.add_one_le_exp ‖u a‖])
    exact mul_le_mul h1 ih (norm_nonneg _) (Real.exp_pos _).le

private lemma norm_finset_prod_one_add_sub_le (s : Finset ℕ+) (u v : ℕ+ → ℂ) :
    ‖(∏ k ∈ s, (1 + u k)) - (∏ k ∈ s, (1 + v k))‖ ≤
      (∑ k ∈ s, ‖u k - v k‖) * Real.exp (∑ k ∈ s, (‖u k‖ + ‖v k‖)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    set P : ℂ := ∏ k ∈ s, (1 + u k)
    set Q : ℂ := ∏ k ∈ s, (1 + v k)
    have hid : (1 + u a) * P - (1 + v a) * Q = (u a - v a) * P + (1 + v a) * (P - Q) := by ring
    have hP_le : ‖P‖ ≤ Real.exp ((‖u a‖ + ‖v a‖) + ∑ k ∈ s, (‖u k‖ + ‖v k‖)) :=
      (norm_finset_prod_one_add_le s u).trans <| Real.exp_le_exp.mpr <|
        (Finset.sum_le_sum fun k _ ↦ le_add_of_nonneg_right (norm_nonneg _)).trans
          (le_add_of_nonneg_left (by positivity))
    have h1v_le : ‖1 + v a‖ * Real.exp (∑ k ∈ s, (‖u k‖ + ‖v k‖)) ≤
        Real.exp ((‖u a‖ + ‖v a‖) + ∑ k ∈ s, (‖u k‖ + ‖v k‖)) := by
      have hva : ‖1 + v a‖ ≤ Real.exp (‖u a‖ + ‖v a‖) :=
        ((norm_add_le 1 (v a)).trans (by rw [norm_one]; linarith [Real.add_one_le_exp ‖v a‖])
          ).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_left (norm_nonneg _)))
      rw [Real.exp_add]
      exact mul_le_mul_of_nonneg_right hva (Real.exp_pos _).le
    calc ‖(1 + u a) * P - (1 + v a) * Q‖
        ≤ ‖(u a - v a) * P‖ + ‖(1 + v a) * (P - Q)‖ := hid ▸ norm_add_le _ _
      _ = ‖u a - v a‖ * ‖P‖ + ‖1 + v a‖ * ‖P - Q‖ := by rw [norm_mul, norm_mul]
      _ ≤ ‖u a - v a‖ * Real.exp ((‖u a‖ + ‖v a‖) + ∑ k ∈ s, (‖u k‖ + ‖v k‖)) +
          ‖1 + v a‖ * ((∑ k ∈ s, ‖u k - v k‖) * Real.exp (∑ k ∈ s, (‖u k‖ + ‖v k‖))) :=
            add_le_add (mul_le_mul_of_nonneg_left hP_le (norm_nonneg _))
              (mul_le_mul_of_nonneg_left ih (norm_nonneg _))
      _ = ‖u a - v a‖ * Real.exp ((‖u a‖ + ‖v a‖) + ∑ k ∈ s, (‖u k‖ + ‖v k‖)) +
          (∑ k ∈ s, ‖u k - v k‖) * (‖1 + v a‖ * Real.exp (∑ k ∈ s, (‖u k‖ + ‖v k‖))) := by ring
      _ ≤ ‖u a - v a‖ * Real.exp ((‖u a‖ + ‖v a‖) + ∑ k ∈ s, (‖u k‖ + ‖v k‖)) +
          (∑ k ∈ s, ‖u k - v k‖) * Real.exp ((‖u a‖ + ‖v a‖) + ∑ k ∈ s, (‖u k‖ + ‖v k‖)) := by
            gcongr
      _ = (‖u a - v a‖ + ∑ k ∈ s, ‖u k - v k‖) *
            Real.exp ((‖u a‖ + ‖v a‖) + ∑ k ∈ s, (‖u k‖ + ‖v k‖)) := by ring

private lemma norm_tprod_one_add_bounds {u v : ℕ+ → ℂ}
    (hu : Summable (fun k ↦ ‖u k‖)) (hv : Summable (fun k ↦ ‖v k‖)) :
    ‖∏' k : ℕ+, (1 + u k)‖ ≤ Real.exp (∑' k : ℕ+, ‖u k‖) ∧
    ‖(∏' k : ℕ+, (1 + u k)) - (∏' k : ℕ+, (1 + v k))‖ ≤
      (∑' k : ℕ+, ‖u k - v k‖) * Real.exp (∑' k : ℕ+, (‖u k‖ + ‖v k‖)) := by
  have hmu := multipliable_one_add_of_summable hu
  have hmv := multipliable_one_add_of_summable hv
  have huv_diff : Summable (fun k ↦ ‖u k - v k‖) :=
    (hu.add hv).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ norm_sub_le _ _
  refine ⟨le_of_tendsto_of_tendsto
    (continuous_norm.continuousAt.tendsto.comp hmu.hasProd)
    (Real.continuous_exp.continuousAt.tendsto.comp hu.hasSum)
    (Eventually.of_forall fun s ↦ norm_finset_prod_one_add_le s u),
    le_of_tendsto_of_tendsto
      (continuous_norm.continuousAt.tendsto.comp (hmu.hasProd.sub hmv.hasProd))
      (Filter.Tendsto.mul huv_diff.hasSum
        (Real.continuous_exp.continuousAt.tendsto.comp (hu.add hv).hasSum))
      (Eventually.of_forall fun s ↦ norm_finset_prod_one_add_sub_le s u v)⟩

private lemma exists_punctured_sum_bound :
    ∃ K₀ > (0 : ℝ), ∀ (α β : Fin 2) (n : ℕ+) {η : ℕ+ → ℂ}, Memℓp η 2 →
      Summable (fun k : ℕ+ ↦ ‖if k = n then (0 : ℂ)
        else η k / (((asympNode α β k : ℝ) : ℂ) ^ 2 - ((asympNode α β n : ℝ) : ℂ) ^ 2)‖) ∧
      (∑' k : ℕ+, ‖if k = n then (0 : ℂ)
        else η k / (((asympNode α β k : ℝ) : ℂ) ^ 2 - ((asympNode α β n : ℝ) : ℂ) ^ 2)‖) ≤
        (K₀ / ((n : ℕ) : ℝ)) * ell2SeqNorm η := by
  let gz : ℤ → ℝ := fun j ↦ if j = 0 then 0 else ((j : ℝ) ^ 2)⁻¹
  have hgz_sum : Summable gz := by
    refine Summable.of_nat_of_neg ?_ ?_
    · refine (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).of_nonneg_of_le
        (fun _ ↦ by dsimp [gz]; split_ifs <;> positivity) fun m ↦ ?_
      by_cases hm0 : m = 0 <;> simp [gz, hm0]
    · refine (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).of_nonneg_of_le
        (fun _ ↦ by dsimp [gz]; split_ifs <;> positivity) fun m ↦ ?_
      by_cases hm0 : m = 0 <;> simp [gz, hm0]
  let Sz : ℝ := ∑' j : ℤ, gz j
  have hSz_nn : 0 ≤ Sz := tsum_nonneg fun _ ↦ by dsimp [gz]; split_ifs <;> positivity
  let K₀ : ℝ := (3 / 2) * (1 + Sz) + 1
  refine ⟨K₀, by positivity, fun α β n {η} hη ↦ ?_⟩
  let sh : ℕ+ → ℤ := fun k ↦ ((k : ℕ) : ℤ) - ((n : ℕ) : ℤ)
  have hsh_inj : Function.Injective sh := fun a b h ↦ PNat.eq (by dsimp [sh] at h; omega)
  have hinv_sum : Summable (fun k ↦ gz (sh k)) := hgz_sum.comp_injective hsh_inj
  have hinv_tsum : (∑' k : ℕ+, gz (sh k)) ≤ Sz :=
    hinv_sum.tsum_le_tsum_of_inj sh hsh_inj
      (fun _ _ ↦ by dsimp [gz]; split_ifs <;> positivity) (fun _ ↦ le_rfl) hgz_sum
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hη2 : Summable (fun k : ℕ+ ↦ ‖η k‖ ^ 2) := by simpa using hη.summable hp
  set term : ℕ+ → ℝ := fun k ↦ ‖if k = n then (0 : ℂ)
    else η k / (((asympNode α β k : ℝ) : ℂ) ^ 2 - ((asympNode α β n : ℝ) : ℂ) ^ 2)‖
  by_cases hs0 : ell2SeqNorm η = 0
  · have hterm0 : term = 0 := funext fun k ↦ by
      have hk0 : ‖η k‖ = 0 :=
        le_antisymm ((norm_apply_le_ell2SeqNorm hη k).trans_eq hs0) (norm_nonneg _)
      simp only [term, Pi.zero_apply]
      rw [norm_eq_zero.mp hk0]; split_ifs <;> simp
    rw [hterm0, hs0, mul_zero]
    exact ⟨summable_zero, le_of_eq tsum_zero⟩
  · have hs_pos : 0 < ell2SeqNorm η := lt_of_le_of_ne (ell2SeqNorm_nonneg η) (Ne.symm hs0)
    set s : ℝ := ell2SeqNorm η
    have hn_pos : (0 : ℝ) < ((n : ℕ) : ℝ) := Nat.cast_pos.mpr n.pos
    set maj : ℕ+ → ℝ := fun k ↦
      (3 / (2 * ((n : ℕ) : ℝ))) * (‖η k‖ ^ 2 / s + s * gz (sh k))
    have hmaj_sum : Summable maj :=
      ((hη2.div_const s).add (hinv_sum.mul_left s)).mul_left (3 / (2 * ((n : ℕ) : ℝ)))
    have hle_maj : ∀ k : ℕ+, term k ≤ maj k := fun k ↦ by
      by_cases hkn : k = n
      · subst hkn
        have hgz0 : gz (sh k) = 0 := by simp [sh, gz]
        simp only [term, maj, ↓reduceIte, norm_zero, hgz0]
        positivity
      · simp only [term, maj, hkn, ↓reduceIte, norm_div]
        obtain ⟨hden, hd1⟩ := norm_asympNode_sq_sub_ge α β hkn
        set d : ℝ := |(((k : ℕ) : ℤ) - ((n : ℕ) : ℤ) : ℝ)|
        have hd_pos : 0 < d := lt_of_lt_of_le zero_lt_one hd1
        have hgz_k : gz (sh k) = (d ^ 2)⁻¹ := by
          have hne : ((k : ℕ) : ℤ) - ((n : ℕ) : ℤ) ≠ 0 := fun h ↦ hkn (PNat.eq (by omega))
          dsimp [sh, gz, d]
          rw [ite_eq_right hne, sq_abs]; push_cast; rfl
        rw [hgz_k]
        have ham : ‖η k‖ / d ≤ (‖η k‖ ^ 2 / s + s * (d ^ 2)⁻¹) / 2 := by
          have hsq := sq_nonneg (‖η k‖ - s * d⁻¹)
          have hmul : 2 * s * (‖η k‖ * d⁻¹) ≤ ‖η k‖ ^ 2 + s ^ 2 * (d ^ 2)⁻¹ := by
            rw [← inv_pow]; nlinarith
          have hdiv := (le_div_iff₀' (by positivity : 0 < 2 * s)).mpr hmul
          calc ‖η k‖ / d = ‖η k‖ * d⁻¹ := div_eq_mul_inv _ _
            _ ≤ (‖η k‖ ^ 2 + s ^ 2 * (d ^ 2)⁻¹) / (2 * s) := hdiv
            _ = (‖η k‖ ^ 2 / s + s * (d ^ 2)⁻¹) / 2 := by field_simp [hs_pos.ne']
        calc ‖η k‖ / ‖((asympNode α β k : ℝ) : ℂ) ^ 2 - ((asympNode α β n : ℝ) : ℂ) ^ 2‖
            ≤ ‖η k‖ / ((d * ((n : ℕ) : ℝ)) / 3) :=
              div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hden
          _ = (3 / ((n : ℕ) : ℝ)) * (‖η k‖ / d) := by field_simp [hn_pos.ne', hd_pos.ne']
          _ ≤ (3 / ((n : ℕ) : ℝ)) * ((‖η k‖ ^ 2 / s + s * (d ^ 2)⁻¹) / 2) :=
              mul_le_mul_of_nonneg_left ham (by positivity)
          _ = (3 / (2 * ((n : ℕ) : ℝ))) * (‖η k‖ ^ 2 / s + s * (d ^ 2)⁻¹) := by ring
    have hterm_sum : Summable term := hmaj_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle_maj
    refine ⟨hterm_sum, ?_⟩
    calc (∑' k : ℕ+, term k) ≤ ∑' k : ℕ+, maj k := hterm_sum.tsum_le_tsum hle_maj hmaj_sum
      _ = (3 / (2 * ((n : ℕ) : ℝ))) *
            (((∑' k : ℕ+, ‖η k‖ ^ 2) / s) + s * ∑' k : ℕ+, gz (sh k)) := by
          simp only [maj]
          rw [tsum_mul_left, (hη2.div_const s).tsum_add (hinv_sum.mul_left s),
            tsum_div_const, tsum_mul_left]
      _ ≤ (3 / (2 * ((n : ℕ) : ℝ))) * ((s ^ 2 / s) + s * Sz) := by
          rw [← ell2SeqNorm_sq_eq_tsum hη]
          exact mul_le_mul_of_nonneg_left
            (add_le_add_right (mul_le_mul_of_nonneg_left hinv_tsum hs_pos.le) _) (by positivity)
      _ = (((3 / 2) * (1 + Sz)) / ((n : ℕ) : ℝ)) * s := by
          field_simp [hs_pos.ne', hn_pos.ne']
      _ ≤ (K₀ / ((n : ℕ) : ℝ)) * s :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (by dsimp [K₀]; linarith) hn_pos.le) hs_pos.le

/-- Eigenvalue-perturbation kernel stability (`[B1]` analogue for all boundary orders
$\alpha, \beta \in \{0, 1\}$): on balls $\|\{\Lambda_n - z_n^2\}\|_{\ell_2} \le R$, the kernel
$W \in L_2(0, \pi; \mathbb{C})$ in `\eqref{Delta}` depends Lipschitz-continuously on
$\{\Lambda_n\}$ in $\ell_2$. -/
theorem exists_charFunFromW_stability_lambda {R : ℝ} (hR : 0 < R) :
    ∃ C > (0 : ℝ), ∀ (α β : Fin 2) (W₁ W₂ : PotentialL2) (Λ₁ Λ₂ : ℕ+ → ℂ),
      (α = 0 → β = 0 → ∫ t in (0 : ℝ)..Real.pi, (W₁ : ℝ → ℂ) t = 0) →
      (α = 0 → β = 0 → ∫ t in (0 : ℝ)..Real.pi, (W₂ : ℝ → ℂ) t = 0) →
      Memℓp (fun n : ℕ+ ↦ Λ₁ n - ((asympNode α β n : ℝ) : ℂ) ^ 2) 2 →
      Memℓp (fun n : ℕ+ ↦ Λ₂ n - ((asympNode α β n : ℝ) : ℂ) ^ 2) 2 →
      ell2SeqNorm (fun n : ℕ+ ↦ Λ₁ n - ((asympNode α β n : ℝ) : ℂ) ^ 2) ≤ R →
      ell2SeqNorm (fun n : ℕ+ ↦ Λ₂ n - ((asympNode α β n : ℝ) : ℂ) ^ 2) ≤ R →
      (∀ μ : ℂ, charFunFromW α β W₁ μ = canonicalSpecProd α β Λ₁ μ) →
      (∀ μ : ℂ, charFunFromW α β W₂ μ = canonicalSpecProd α β Λ₂ μ) →
      ‖W₁‖ ≤ C ∧ ‖W₂‖ ≤ C ∧ ‖W₁ - W₂‖ ≤ C * ell2SeqNorm (fun n : ℕ+ ↦ Λ₁ n - Λ₂ n) := by
  obtain ⟨K₀, hK₀_pos, hK₀⟩ := exists_punctured_sum_bound
  have hinv_mem : Memℓp (fun n : ℕ+ ↦ (((n : ℕ) : ℂ))⁻¹) 2 := by
    have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    rw [memℓp_gen_iff hp]
    refine ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).comp_injective
      PNat.coe_injective).congr fun n ↦ ?_
    simp [one_div]
  set Sinv : ℝ := ell2SeqNorm (fun n : ℕ+ ↦ (((n : ℕ) : ℂ))⁻¹)
  have hSinv_nn : 0 ≤ Sinv := ell2SeqNorm_nonneg _
  set M : ℝ := Real.exp (2 * K₀ * R)
  have hM_pos : 0 < M := Real.exp_pos _
  set L : ℝ := Real.sqrt (2 / Real.pi) * Real.pi * M * (1 + R * K₀ * Sinv)
  have hL_pos : 0 < L := by positivity
  have hdiff_core : ∀ (α β : Fin 2) (W₁ W₂ : PotentialL2) (Λ₁ Λ₂ : ℕ+ → ℂ),
      (α = 0 → β = 0 → ∫ t in (0 : ℝ)..Real.pi, (W₁ : ℝ → ℂ) t = 0) →
      (α = 0 → β = 0 → ∫ t in (0 : ℝ)..Real.pi, (W₂ : ℝ → ℂ) t = 0) →
      Memℓp (fun n : ℕ+ ↦ Λ₁ n - ((asympNode α β n : ℝ) : ℂ) ^ 2) 2 →
      Memℓp (fun n : ℕ+ ↦ Λ₂ n - ((asympNode α β n : ℝ) : ℂ) ^ 2) 2 →
      ell2SeqNorm (fun n : ℕ+ ↦ Λ₁ n - ((asympNode α β n : ℝ) : ℂ) ^ 2) ≤ R →
      ell2SeqNorm (fun n : ℕ+ ↦ Λ₂ n - ((asympNode α β n : ℝ) : ℂ) ^ 2) ≤ R →
      (∀ μ : ℂ, charFunFromW α β W₁ μ = canonicalSpecProd α β Λ₁ μ) →
      (∀ μ : ℂ, charFunFromW α β W₂ μ = canonicalSpecProd α β Λ₂ μ) →
      ‖W₁ - W₂‖ ≤ L * ell2SeqNorm (fun n : ℕ+ ↦ Λ₁ n - Λ₂ n) := by
    intro α β W₁ W₂ Λ₁ Λ₂ hW₁0 hW₂0 hΛ₁ hΛ₂ hb₁ hb₂ hEq₁ hEq₂
    set δ₁ : ℕ+ → ℂ := fun n ↦ Λ₁ n - ((asympNode α β n : ℝ) : ℂ) ^ 2
    set δ₂ : ℕ+ → ℂ := fun n ↦ Λ₂ n - ((asympNode α β n : ℝ) : ℂ) ^ 2
    set η : ℕ+ → ℂ := fun n ↦ Λ₁ n - Λ₂ n
    have hη_eq : η = δ₁ - δ₂ := funext fun n ↦ by simp only [η, δ₁, δ₂, Pi.sub_apply]; ring
    have hη_mem : Memℓp η 2 := hη_eq ▸ hΛ₁.sub hΛ₂
    have hWdiff0 : α = 0 → β = 0 → ∫ t in (0 : ℝ)..Real.pi, ((W₁ - W₂ : PotentialL2) : ℝ → ℂ) t =
        0 := fun hα hβ ↦ by
      have h0 := left_mem_Icc.mpr Real.pi_pos.le
      have hpi := right_mem_Icc.mpr Real.pi_pos.le
      have hsub := integral_potentialL2_add_mul W₁ (-W₂) h0 hpi (g := fun _ ↦ (1 : ℂ))
        continuousOn_const
      have hneg := integral_potentialL2_neg_mul W₂ h0 hpi (fun _ ↦ (1 : ℂ))
      simp only [mul_one, ← sub_eq_add_neg] at hsub hneg
      rw [hsub, hneg, hW₁0 hα hβ, hW₂0 hα hβ, zero_add, neg_zero]
    have hparseval := norm_le_sqrt_two_div_pi_modeComplDiff_integral (W₁ - W₂) α β hWdiff0
    set seq : ℕ+ → ℂ := fun n ↦ ∫ t in (0 : ℝ)..Real.pi,
      ((W₁ - W₂ : PotentialL2) : ℝ → ℂ) t *
        trigMode (modeComplDiff α β) ((asympNode α β n * t : ℝ) : ℂ)
    set c1 : ℂ := ((Real.pi * M : ℝ) : ℂ)
    set c2 : ℂ := ((Real.pi * M * R * K₀ * ell2SeqNorm η : ℝ) : ℂ)
    set maj_seq : ℕ+ → ℂ := fun n ↦ c1 * ((‖η n‖ : ℝ) : ℂ) + c2 * (((n : ℕ) : ℂ))⁻¹
    have hη_norm_mem : Memℓp (fun n : ℕ+ ↦ ((‖η n‖ : ℝ) : ℂ)) 2 :=
      memℓp_of_forall_norm_le hη_mem fun n ↦ by simp
    have hη_norm_eq : ell2SeqNorm (fun n : ℕ+ ↦ ((‖η n‖ : ℝ) : ℂ)) = ell2SeqNorm η :=
      ell2SeqNorm_congr_norm fun n ↦ by simp
    have hm1 : Memℓp (fun n : ℕ+ ↦ c1 * ((‖η n‖ : ℝ) : ℂ)) 2 := hη_norm_mem.const_mul c1
    have hm2 : Memℓp (fun n : ℕ+ ↦ c2 * (((n : ℕ) : ℂ))⁻¹) 2 := hinv_mem.const_mul c2
    have hmaj_eq : maj_seq =
        (fun n : ℕ+ ↦ c1 * ((‖η n‖ : ℝ) : ℂ)) + (fun n : ℕ+ ↦ c2 * (((n : ℕ) : ℂ))⁻¹) := rfl
    have hmaj_mem : Memℓp maj_seq 2 := hm1.add hm2
    have hpt : ∀ n : ℕ+, ‖seq n‖ ≤ ‖maj_seq n‖ := by
      intro n
      have h0 := left_mem_Icc.mpr Real.pi_pos.le
      have hpi := right_mem_Icc.mpr Real.pi_pos.le
      have hg_cont : ContinuousOn (fun t : ℝ ↦
          trigMode (modeComplDiff α β) ((asympNode α β n * t : ℝ) : ℂ))
          (Icc (0 : ℝ) Real.pi) :=
        (by fun_prop : Continuous _).continuousOn
      have hseq_sub : seq n =
          ((asympNode α β n : ℝ) : ℂ) ^ (2 - (α : ℕ) - (β : ℕ)) *
            canonicalSpecProd α β Λ₁ (((asympNode α β n : ℝ) : ℂ) ^ 2) -
          ((asympNode α β n : ℝ) : ℂ) ^ (2 - (α : ℕ) - (β : ℕ)) *
            canonicalSpecProd α β Λ₂ (((asympNode α β n : ℝ) : ℂ) ^ 2) := by
        simp only [seq]
        rw [show W₁ - W₂ = W₁ + -W₂ from sub_eq_add_neg W₁ W₂,
          integral_potentialL2_add_mul W₁ (-W₂) h0 hpi hg_cont,
          integral_potentialL2_neg_mul W₂ h0 hpi _, ← sub_eq_add_neg,
          ← charFunFromW_asympNode_sq_mul_eq α β W₁ hW₁0 n,
          ← charFunFromW_asympNode_sq_mul_eq α β W₂ hW₂0 n, hEq₁, hEq₂]
      obtain ⟨κ, hκ_le, hκ_eq⟩ := exists_unpScaleFactor_bound α β n
      set u₁ : ℕ+ → ℂ := fun k ↦ if k = n then 0
        else δ₁ k / (((asympNode α β k : ℝ) : ℂ) ^ 2 - ((asympNode α β n : ℝ) : ℂ) ^ 2)
      set u₂ : ℕ+ → ℂ := fun k ↦ if k = n then 0
        else δ₂ k / (((asympNode α β k : ℝ) : ℂ) ^ 2 - ((asympNode α β n : ℝ) : ℂ) ^ 2)
      obtain ⟨hu₁_sum, hu₁_bd⟩ := hK₀ α β n hΛ₁
      obtain ⟨hu₂_sum, hu₂_bd⟩ := hK₀ α β n hΛ₂
      obtain ⟨_, hu_diff_bd⟩ := hK₀ α β n hη_mem
      obtain ⟨htprod_le, htprod_sub_le⟩ := norm_tprod_one_add_bounds hu₁_sum hu₂_sum
      have hn1 : (1 : ℝ) ≤ ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
      have hn_pos : (0 : ℝ) < ((n : ℕ) : ℝ) := Nat.cast_pos.mpr n.pos
      have hexp1 : Real.exp (∑' k : ℕ+, ‖u₁ k‖) ≤ M := by
        refine Real.exp_le_exp.mpr (hu₁_bd.trans ?_)
        have h1 : (K₀ / ((n : ℕ) : ℝ)) * ell2SeqNorm δ₁ ≤ K₀ * R :=
          mul_le_mul (div_le_self hK₀_pos.le hn1) hb₁ (ell2SeqNorm_nonneg _) hK₀_pos.le
        linarith [mul_pos hK₀_pos hR]
      have hexp12 : Real.exp (∑' k : ℕ+, (‖u₁ k‖ + ‖u₂ k‖)) ≤ M := by
        rw [hu₁_sum.tsum_add hu₂_sum]
        refine Real.exp_le_exp.mpr ?_
        have h1 : (K₀ / ((n : ℕ) : ℝ)) * ell2SeqNorm δ₁ ≤ K₀ * R :=
          mul_le_mul (div_le_self hK₀_pos.le hn1) hb₁ (ell2SeqNorm_nonneg _) hK₀_pos.le
        have h2 : (K₀ / ((n : ℕ) : ℝ)) * ell2SeqNorm δ₂ ≤ K₀ * R :=
          mul_le_mul (div_le_self hK₀_pos.le hn1) hb₂ (ell2SeqNorm_nonneg _) hK₀_pos.le
        linarith [hu₁_bd, hu₂_bd]
      have hudiff_eq : (fun k : ℕ+ ↦ ‖u₁ k - u₂ k‖) = fun k : ℕ+ ↦ ‖if k = n then (0 : ℂ)
          else η k / (((asympNode α β k : ℝ) : ℂ) ^ 2 - ((asympNode α β n : ℝ) : ℂ) ^ 2)‖ := by
        ext k; simp only [u₁, u₂, η, δ₁, δ₂]
        by_cases hkn : k = n
        · simp [hkn]
        · simp only [hkn, ↓reduceIte, ← sub_div]; congr 2; ring
      rw [hseq_sub, hκ_eq hΛ₁, hκ_eq hΛ₂]
      set P₁ : ℂ := ∏' k : ℕ+, (1 + u₁ k)
      set P₂ : ℂ := ∏' k : ℕ+, (1 + u₂ k)
      have hsplit : κ * δ₁ n * P₁ - κ * δ₂ n * P₂ =
          κ * (η n * P₁ + δ₂ n * (P₁ - P₂)) := by simp only [η, δ₁, δ₂]; ring
      have hδ₂_le : ‖δ₂ n‖ ≤ R := (norm_apply_le_ell2SeqNorm hΛ₂ n).trans hb₂
      have hPdiff_le : ‖P₁ - P₂‖ ≤ M * (K₀ / ((n : ℕ) : ℝ)) * ell2SeqNorm η := by
        calc ‖P₁ - P₂‖ ≤ (∑' k : ℕ+, ‖u₁ k - u₂ k‖) *
                Real.exp (∑' k : ℕ+, (‖u₁ k‖ + ‖u₂ k‖)) := htprod_sub_le
          _ ≤ ((K₀ / ((n : ℕ) : ℝ)) * ell2SeqNorm η) * M := by
              rw [hudiff_eq]
              exact mul_le_mul hu_diff_bd hexp12 (Real.exp_pos _).le
                (mul_nonneg (div_nonneg hK₀_pos.le hn_pos.le) (ell2SeqNorm_nonneg η))
          _ = M * (K₀ / ((n : ℕ) : ℝ)) * ell2SeqNorm η := by ring
      have hmaj_norm : ‖maj_seq n‖ =
          Real.pi * M * ‖η n‖ +
            (Real.pi * M * R * K₀ * ell2SeqNorm η) * (((n : ℕ) : ℝ))⁻¹ := by
        have hc : maj_seq n =
            ((Real.pi * M * ‖η n‖ +
              (Real.pi * M * R * K₀ * ell2SeqNorm η) * (((n : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) := by
          simp only [maj_seq, c1, c2]; push_cast; rfl
        have hnn : 0 ≤ Real.pi * M * ‖η n‖ +
            (Real.pi * M * R * K₀ * ell2SeqNorm η) * (((n : ℕ) : ℝ))⁻¹ :=
          add_nonneg (by positivity)
            (mul_nonneg (mul_nonneg (by positivity) (ell2SeqNorm_nonneg η)) (by positivity))
        rw [hc, Complex.norm_real, Real.norm_of_nonneg hnn]
      rw [hsplit, norm_mul, hmaj_norm]
      have hP1_le : ‖P₁‖ ≤ M := htprod_le.trans hexp1
      have hterm1 : ‖η n * P₁‖ ≤ M * ‖η n‖ := by
        rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hP1_le (norm_nonneg _)
      have hterm2 : ‖δ₂ n * (P₁ - P₂)‖ ≤
          (M * R * K₀ * ell2SeqNorm η) * (((n : ℕ) : ℝ))⁻¹ := by
        rw [norm_mul]
        calc ‖δ₂ n‖ * ‖P₁ - P₂‖
            ≤ R * (M * (K₀ / ((n : ℕ) : ℝ)) * ell2SeqNorm η) :=
              mul_le_mul hδ₂_le hPdiff_le (norm_nonneg _) hR.le
          _ = (M * R * K₀ * ell2SeqNorm η) * (((n : ℕ) : ℝ))⁻¹ := by ring
      calc ‖κ‖ * ‖η n * P₁ + δ₂ n * (P₁ - P₂)‖
          ≤ Real.pi * (M * ‖η n‖ + (M * R * K₀ * ell2SeqNorm η) * (((n : ℕ) : ℝ))⁻¹) :=
            mul_le_mul hκ_le ((norm_add_le _ _).trans (add_le_add hterm1 hterm2))
              (norm_nonneg _) Real.pi_pos.le
        _ = Real.pi * M * ‖η n‖ +
              (Real.pi * M * R * K₀ * ell2SeqNorm η) * (((n : ℕ) : ℝ))⁻¹ := by ring
    have hseq_le : ell2SeqNorm seq ≤
        Real.pi * M * (1 + R * K₀ * Sinv) * ell2SeqNorm η := by
      have hc1_norm : ‖c1‖ = Real.pi * M := by
        simp only [c1, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ Real.pi * M)]
      have hc2_norm : ‖c2‖ = Real.pi * M * R * K₀ * ell2SeqNorm η := by
        rw [show c2 = ((Real.pi * M * R * K₀ * ell2SeqNorm η : ℝ) : ℂ) from rfl,
          Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (by positivity) (ell2SeqNorm_nonneg η))]
      calc ell2SeqNorm seq ≤ ell2SeqNorm maj_seq := ell2SeqNorm_le_of_forall_norm_le hmaj_mem hpt
        _ ≤ ell2SeqNorm (fun n : ℕ+ ↦ c1 * ((‖η n‖ : ℝ) : ℂ)) +
              ell2SeqNorm (fun n : ℕ+ ↦ c2 * (((n : ℕ) : ℂ))⁻¹) := by
            rw [hmaj_eq]; exact ell2SeqNorm_add_le hm1 hm2
        _ = Real.pi * M * ell2SeqNorm η +
              (Real.pi * M * R * K₀ * ell2SeqNorm η) * Sinv := by
            rw [ell2SeqNorm_const_mul, ell2SeqNorm_const_mul, hη_norm_eq, hc1_norm, hc2_norm]
        _ = Real.pi * M * (1 + R * K₀ * Sinv) * ell2SeqNorm η := by ring
    calc ‖W₁ - W₂‖ ≤ Real.sqrt (2 / Real.pi) * ell2SeqNorm seq := hparseval
      _ ≤ Real.sqrt (2 / Real.pi) * (Real.pi * M * (1 + R * K₀ * Sinv) * ell2SeqNorm η) :=
          mul_le_mul_of_nonneg_left hseq_le (Real.sqrt_nonneg _)
      _ = L * ell2SeqNorm η := by simp only [L]; ring
  let C : ℝ := max (L * R) L + 1
  refine ⟨C, by positivity, fun α β W₁ W₂ Λ₁ Λ₂ hW₁0 hW₂0 hΛ₁ hΛ₂ hb₁ hb₂ hEq₁ hEq₂ ↦ ?_⟩
  let Λ₀ : ℕ+ → ℂ := fun n ↦ ((asympNode α β n : ℝ) : ℂ) ^ 2
  have hΛ₀_mem : Memℓp (fun n : ℕ+ ↦ Λ₀ n - ((asympNode α β n : ℝ) : ℂ) ^ 2) 2 := by
    simp only [Λ₀, sub_self]; exact zero_memℓp
  have hΛ₀_bd : ell2SeqNorm (fun n : ℕ+ ↦ Λ₀ n - ((asympNode α β n : ℝ) : ℂ) ^ 2) ≤ R := by
    simp only [Λ₀, sub_self, show (fun _ : ℕ+ ↦ (0 : ℂ)) = 0 from rfl, ell2SeqNorm_zero]
    exact hR.le
  have h0_mean : α = 0 → β = 0 → ∫ t in (0 : ℝ)..Real.pi, ((0 : PotentialL2) : ℝ → ℂ) t = 0 :=
    fun _ _ ↦ by
      simpa using integral_potentialL2_zero_mul (left_mem_Icc.mpr Real.pi_pos.le)
        (right_mem_Icc.mpr Real.pi_pos.le) (fun _ ↦ 1)
  have h0_eq : ∀ μ : ℂ, charFunFromW α β 0 μ = canonicalSpecProd α β Λ₀ μ := fun μ ↦
    (charFunFromW_zero α β μ).trans (canonicalSpecProd_asympNodes α β μ).symm
  have hW₁_bd : ‖W₁‖ ≤ C := by
    have h := hdiff_core α β W₁ 0 Λ₁ Λ₀ hW₁0 h0_mean hΛ₁ hΛ₀_mem hb₁ hΛ₀_bd hEq₁ h0_eq
    rw [sub_zero] at h
    calc ‖W₁‖ ≤ L * ell2SeqNorm (fun n : ℕ+ ↦ Λ₁ n - Λ₀ n) := h
      _ ≤ L * R := mul_le_mul_of_nonneg_left hb₁ hL_pos.le
      _ ≤ C := (le_max_left _ _).trans (by dsimp [C]; linarith)
  have hW₂_bd : ‖W₂‖ ≤ C := by
    have h := hdiff_core α β W₂ 0 Λ₂ Λ₀ hW₂0 h0_mean hΛ₂ hΛ₀_mem hb₂ hΛ₀_bd hEq₂ h0_eq
    rw [sub_zero] at h
    calc ‖W₂‖ ≤ L * ell2SeqNorm (fun n : ℕ+ ↦ Λ₂ n - Λ₀ n) := h
      _ ≤ L * R := mul_le_mul_of_nonneg_left hb₂ hL_pos.le
      _ ≤ C := (le_max_left _ _).trans (by dsimp [C]; linarith)
  refine ⟨hW₁_bd, hW₂_bd, (hdiff_core α β W₁ W₂ Λ₁ Λ₂ hW₁0 hW₂0 hΛ₁ hΛ₂ hb₁ hb₂ hEq₁ hEq₂
    ).trans ?_⟩
  exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (by dsimp [C]; linarith))
    (ell2SeqNorm_nonneg _)

/-- Eigenvalue-perturbation stability of `kernelW q a α β` for `IsSpectrumSeq` (`[B1]` analogue). -/
theorem exists_kernelW_stability_lambda {r : ℝ} (hr : 0 < r) :
    ∃ C > (0 : ℝ), ∀ {a : ℝ} (_ : a ∈ Icc (0 : ℝ) Real.pi) (α β : Fin 2)
      (q₁ q₂ : PotentialL2) (Λ₁ Λ₂ : ℕ+ → ℂ),
      IsSpectrumSeq q₁ a α β Λ₁ → IsSpectrumSeq q₂ a α β Λ₂ →
      ell2SeqNorm (fun n : ℕ+ ↦ Λ₁ n - ((asympNode α β n : ℝ) : ℂ) ^ 2) ≤ r →
      ell2SeqNorm (fun n : ℕ+ ↦ Λ₂ n - ((asympNode α β n : ℝ) : ℂ) ^ 2) ≤ r →
      ‖kernelW q₁ a α β‖ ≤ C ∧ ‖kernelW q₂ a α β‖ ≤ C ∧
      ‖kernelW q₁ a α β - kernelW q₂ a α β‖ ≤ C * ell2SeqNorm (fun n : ℕ+ ↦ Λ₁ n - Λ₂ n) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_charFunFromW_stability_lambda hr
  refine ⟨C, hC_pos, fun {a} ha α β q₁ q₂ Λ₁ Λ₂ hΛ₁ hΛ₂ hb₁ hb₂ ↦ ?_⟩
  obtain ⟨ρ₁, hρ₁, hEq₁⟩ := isSpectrumSeq_iff.mp hΛ₁
  obtain ⟨ρ₂, hρ₂, hEq₂⟩ := isSpectrumSeq_iff.mp hΛ₂
  have hm₁ : Memℓp (fun n : ℕ+ ↦ Λ₁ n - ((asympNode α β n : ℝ) : ℂ) ^ 2) 2 := by
    rw [show Λ₁ = fun n ↦ (ρ₁ n) ^ 2 from funext hEq₁]; exact hρ₁.memℓp_sq_sub
  have hm₂ : Memℓp (fun n : ℕ+ ↦ Λ₂ n - ((asympNode α β n : ℝ) : ℂ) ^ 2) 2 := by
    rw [show Λ₂ = fun n ↦ (ρ₂ n) ^ 2 from funext hEq₂]; exact hρ₂.memℓp_sq_sub
  exact hC α β (kernelW q₁ a α β) (kernelW q₂ a α β) Λ₁ Λ₂
    (fun hα hβ ↦ by subst hα hβ; exact integral_kernelW_eq_zero ha q₁)
    (fun hα hβ ↦ by subst hα hβ; exact integral_kernelW_eq_zero ha q₂)
    hm₁ hm₂ hb₁ hb₂
    (fun μ ↦ (charFun_eq_charFunFromW q₁ ha α β μ).symm.trans
      (charFun_eq_canonicalSpecProd_of_isSpectrumSeq ha hΛ₁ μ))
    (fun μ ↦ (charFun_eq_charFunFromW q₂ ha α β μ).symm.trans
      (charFun_eq_canonicalSpecProd_of_isSpectrumSeq ha hΛ₂ μ))

/-- **Lemma 1** (`\eqref{l2 bounded}`–`\eqref{W}`, `main.tex:157–166`) for abstract kernels
$W_1, W_2 \in L_2(0, \pi; \mathbb{C})$ represented by `\eqref{Delta}`. -/
theorem lemma1_charFunFromW_stability {r : ℝ} (hr : 0 < r) :
    ∃ C > (0 : ℝ), ∀ (α β : Fin 2) (W₁ W₂ : PotentialL2) (ρ₁ ρ₂ : ℕ+ → ℂ),
      (α = 0 → β = 0 → ∫ t in (0 : ℝ)..Real.pi, (W₁ : ℝ → ℂ) t = 0) →
      (α = 0 → β = 0 → ∫ t in (0 : ℝ)..Real.pi, (W₂ : ℝ → ℂ) t = 0) →
      Memℓp (fun n : ℕ+ ↦ ((n : ℕ) : ℂ) * (ρ₁ n - (asympNode α β n : ℂ))) 2 →
      Memℓp (fun n : ℕ+ ↦ ((n : ℕ) : ℂ) * (ρ₂ n - (asympNode α β n : ℂ))) 2 →
      ell2SeqNorm (fun n : ℕ+ ↦ ((n : ℕ) : ℂ) * (ρ₁ n - (asympNode α β n : ℂ))) ≤ r →
      ell2SeqNorm (fun n : ℕ+ ↦ ((n : ℕ) : ℂ) * (ρ₂ n - (asympNode α β n : ℂ))) ≤ r →
      (∀ μ : ℂ, charFunFromW α β W₁ μ = canonicalSpecProd α β (fun n ↦ (ρ₁ n) ^ 2) μ) →
      (∀ μ : ℂ, charFunFromW α β W₂ μ = canonicalSpecProd α β (fun n ↦ (ρ₂ n) ^ 2) μ) →
      ‖W₁‖ ≤ C ∧ ‖W₂‖ ≤ C ∧
      ‖W₁ - W₂‖ ≤ C * ell2SeqNorm (fun n : ℕ+ ↦ ((n : ℕ) : ℂ) * (ρ₁ n - ρ₂ n)) := by
  let R : ℝ := (2 + r) * r
  have hR_pos : 0 < R := by dsimp [R]; positivity
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_charFunFromW_stability_lambda hR_pos
  let C : ℝ := max C₀ (C₀ * (2 + 2 * r))
  refine ⟨C, lt_of_lt_of_le hC₀_pos (le_max_left _ _),
    fun α β W₁ W₂ ρ₁ ρ₂ hW₁0 hW₂0 hd₁ hd₂ hb₁ hb₂ hEq₁ hEq₂ ↦ ?_⟩
  obtain ⟨hm₁, hsq_bd₁⟩ := memℓp_sq_sub_of_memℓp_nat_mul_sub hd₁
  obtain ⟨hm₂, hsq_bd₂⟩ := memℓp_sq_sub_of_memℓp_nat_mul_sub hd₂
  have hb₁' : ell2SeqNorm (fun n : ℕ+ ↦ (ρ₁ n) ^ 2 - ((asympNode α β n : ℝ) : ℂ) ^ 2) ≤ R :=
    hsq_bd₁.trans (mul_le_mul (add_le_add_right hb₁ 2) hb₁ (ell2SeqNorm_nonneg _) (by positivity))
  have hb₂' : ell2SeqNorm (fun n : ℕ+ ↦ (ρ₂ n) ^ 2 - ((asympNode α β n : ℝ) : ℂ) ^ 2) ≤ R :=
    hsq_bd₂.trans (mul_le_mul (add_le_add_right hb₂ 2) hb₂ (ell2SeqNorm_nonneg _) (by positivity))
  obtain ⟨hW₁, hW₂, hWdiff⟩ := hC₀ α β W₁ W₂ (fun n ↦ (ρ₁ n) ^ 2) (fun n ↦ (ρ₂ n) ^ 2)
    hW₁0 hW₂0 hm₁ hm₂ hb₁' hb₂' hEq₁ hEq₂
  have hdiff_sq := ell2SeqNorm_sq_diff_le_of_memℓp_nat_mul_sub hr.le hd₁ hd₂ hb₁ hb₂
  refine ⟨hW₁.trans (le_max_left _ _), hW₂.trans (le_max_left _ _), ?_⟩
  calc ‖W₁ - W₂‖
      ≤ C₀ * ((2 + 2 * r) * ell2SeqNorm (fun n : ℕ+ ↦ ((n : ℕ) : ℂ) * (ρ₁ n - ρ₂ n))) :=
        hWdiff.trans (mul_le_mul_of_nonneg_left hdiff_sq hC₀_pos.le)
    _ = (C₀ * (2 + 2 * r)) * ell2SeqNorm (fun n : ℕ+ ↦ ((n : ℕ) : ℂ) * (ρ₁ n - ρ₂ n)) := by ring
    _ ≤ C * ell2SeqNorm (fun n : ℕ+ ↦ ((n : ℕ) : ℂ) * (ρ₁ n - ρ₂ n)) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (ell2SeqNorm_nonneg _)

/-- **Lemma 1** (`\eqref{l2 bounded}`–`\eqref{W}`, `main.tex:157–166`) specialized to the
Sturm–Liouville kernels `kernelW q₁ a α β` and `kernelW q₂ a α β`. -/
theorem lemma1_kernelW_stability {r : ℝ} (hr : 0 < r) :
    ∃ C > (0 : ℝ), ∀ {a : ℝ} (_ : a ∈ Icc (0 : ℝ) Real.pi) (α β : Fin 2)
      (q₁ q₂ : PotentialL2) (ρ₁ ρ₂ : ℕ+ → ℂ),
      IsSpectralRootSeq q₁ a α β ρ₁ → IsSpectralRootSeq q₂ a α β ρ₂ →
      ell2SeqNorm (fun n : ℕ+ ↦ ((n : ℕ) : ℂ) * (ρ₁ n - (asympNode α β n : ℂ))) ≤ r →
      ell2SeqNorm (fun n : ℕ+ ↦ ((n : ℕ) : ℂ) * (ρ₂ n - (asympNode α β n : ℂ))) ≤ r →
      ‖kernelW q₁ a α β‖ ≤ C ∧ ‖kernelW q₂ a α β‖ ≤ C ∧
      ‖kernelW q₁ a α β - kernelW q₂ a α β‖ ≤
        C * ell2SeqNorm (fun n : ℕ+ ↦ ((n : ℕ) : ℂ) * (ρ₁ n - ρ₂ n)) := by
  obtain ⟨C, hC_pos, hC⟩ := lemma1_charFunFromW_stability hr
  refine ⟨C, hC_pos, fun {a} ha α β q₁ q₂ ρ₁ ρ₂ hρ₁ hρ₂ hb₁ hb₂ ↦ ?_⟩
  exact hC α β (kernelW q₁ a α β) (kernelW q₂ a α β) ρ₁ ρ₂
    (fun hα hβ ↦ by subst hα hβ; exact integral_kernelW_eq_zero ha q₁)
    (fun hα hβ ↦ by subst hα hβ; exact integral_kernelW_eq_zero ha q₂)
    hρ₁.memℓp_nat_mul_sub hρ₂.memℓp_nat_mul_sub hb₁ hb₂
    (fun μ ↦ (charFun_eq_charFunFromW q₁ ha α β μ).symm.trans
      (charFun_eq_canonicalSpecProd_of_isSpectralRootSeq ha hρ₁ μ))
    (fun μ ↦ (charFun_eq_charFunFromW q₂ ha α β μ).symm.trans
      (charFun_eq_canonicalSpecProd_of_isSpectralRootSeq ha hρ₂ μ))

end Papers.arxiv_2304_02090
end
