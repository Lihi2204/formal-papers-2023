module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xinyi Guan and Velibor V. Mišić, "Randomized Robust Price Optimization", arXiv:2306.09659 (v2),
https://arxiv.org/abs/2306.09659v2. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2306_09659.ConcaveRandomization
public import Papers.arxiv_2306_09659.FinitePriceDuality
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Finite-Price Minimax Extensions, Noncompact Counterexamples, and Distinct-Value Examples

This module formalizes four complementary extensions to Sections 4.1, 4.3, EC.1, and EC.2 of
Xinyi Guan and Velibor V. Mišić, "Randomized Robust Price Optimization" (`arXiv:2306.09659v2`):

1. **Topology-free Hahn–Banach minimax (`proposition:equivalence_SD_randproof_finitePcal`,
   Section EC.1.6)**: for any nonempty finite price set `P` and nonempty convex uncertainty set
   `U` in a real vector space `Θ` (with **no** `[TopologicalSpace Θ]` and **no** `ContinuousOn`
   hypotheses), if each slice `u ↦ R p u` is convex on `U`, finite-dimensional convex separation
   yields the unconditional `EReal` minimax equality
   (`rrpoDiscreteERealValue_eq_iInf_iSup_of_convexOn`), the unconditional lower bound
   `inf_sup_le_rrpoDiscreteValue_of_convexOn`, and the `ℝ`-valued minimax equality and
   strong-duality equivalence whenever `Real.sInf` is guarded against totalization
   (`rrpoDiscreteValue_eq_inf_sup_of_convexOn_of_bddBelow`,
   `randomizationProof_iff_strongDuality_of_convexOn_of_bddBelow`, plus sharpness witnesses
   `not_rrpoDiscreteValue_eq_inf_sup_without_bddBelow` and `proposition1_equivalence_witness`).
2. **Concave randomization-proofness without strong duality (`example:concave_strong_duality_fails`,
   Section EC.2.1)**: on `P = [5, 10]` with $R_1(p) = p(10 - p)$ and $R_2(p) = p(4 - 0.2p)$,
   $Z^*_{\mathrm{DR}} = Z^*_{\mathrm{RR}} = 75/4 < 20 = \min_{R \in \mathcal{R}} \max_{p \in P}
   R(p)$.
3. **Noncompact counterexample to `corollary:finite_Pcal_pDR` part (b)**: on `P = {1, 2}`,
   closed convex noncompact `U = [0, ∞)`, and $R(1, u) = 1 + u e^{-u}$, $R(2, u) = 2 e^{-u}$,
   $p^*_{\mathrm{DR}} = 1$ has unique worst-case minimizer $u^* = 0$ and the problem is
   randomization-proof ($Z^*_{\mathrm{DR}} = Z^*_{\mathrm{RR}} = 1$), yet $R(1, 0) = 1 < 2 = R(2,
   0)$ (`corollary2b_noncompact_counterexample`, `not_corollary2b_of_noncompact`).
4. **Distinct DRPO, RRPO, and dual values (`subsec:examples_benefits_DR_RR_dual_all_different`,
   Section EC.2.5)**: $Z^*_{\mathrm{DR}} = 15 < Z^*_{\mathrm{RR}} = 50/3 < Z_{\mathrm{dual}} = 20$
   on discrete `U = {0, 1}` (`distinct_values_discreteU_example`), and
   $Z^*_{\mathrm{DR}} = 15 < Z^*_{\mathrm{RR}} = 50/3 = Z_{\mathrm{dual}}$ on convex `U = [0, 1]`
   (`distinct_values_convexU_example`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2306_09659

open Set

/-! ### Private finite-simplex and Hahn–Banach separation helpers -/

section Helpers

private lemma sSup_finset_eq_sup' {E : Type*} {P : Finset E} (hP : P.Nonempty) (f : E → ℝ) :
    sSup (f '' (P : Set E)) = P.sup' hP f :=
  le_antisymm
    (csSup_le ((Finset.coe_nonempty.mpr hP).image f) fun _ ⟨_, hp, h⟩ ↦
      h ▸ Finset.le_sup' f hp)
    (Finset.sup'_le hP f fun p hp ↦ le_csSup (P.finite_toSet.image f).bddAbove ⟨p, hp, rfl⟩)

private lemma exists_simplexWeight_of_nonempty {E : Type*} {P : Finset E} (hP : P.Nonempty) :
    ∃ π₀ : E → ℝ, P.IsSimplexWeightOn π₀ := by
  classical
  obtain ⟨p₀, hp₀⟩ := hP
  exact ⟨fun q ↦ if q = p₀ then 1 else 0,
    fun q _ ↦ by by_cases h : q = p₀ <;> simp [h], by simp [hp₀]⟩

private lemma bddBelow_simplexSum_of_slices {E Θ : Type*} {P : Finset E} {U : Set Θ}
    {R : E → Θ → ℝ} (hbdd : ∀ p ∈ P, BddBelow ((fun u ↦ R p u) '' U))
    {π : E → ℝ} (hπ : P.IsSimplexWeightOn π) :
    BddBelow ((fun u ↦ ∑ p ∈ P, R p u * π p) '' U) := by
  classical
  have hlow : ∀ p ∈ P, ∃ m : ℝ, ∀ u ∈ U, m ≤ R p u := fun p hp ↦ by
    obtain ⟨m, hm⟩ := hbdd p hp
    exact ⟨m, fun u hu ↦ hm ⟨u, hu, rfl⟩⟩
  choose m hm using hlow
  refine ⟨∑ p ∈ P, (if hp : p ∈ P then m p hp else 0) * π p, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  refine Finset.sum_le_sum fun p hp ↦ ?_
  simp only [hp, ↓reduceDIte]
  exact mul_le_mul_of_nonneg_right (hm p hp u hu) (hπ.1 p hp)

private lemma hahnBanach_simplex_lower_bound {E Θ : Type*} [AddCommGroup Θ] [Module ℝ Θ]
    {P : Finset E} (hP : P.Nonempty) {U : Set Θ} (hU : U.Nonempty) (hUconv : Convex ℝ U)
    {R : E → Θ → ℝ} (hRconv : ∀ p ∈ P, ConvexOn ℝ U (R p))
    (hbddS : BddBelow ((fun u ↦ P.sup' hP (fun p ↦ R p u)) '' U))
    {c : ℝ} (hc : c < sInf ((fun u ↦ P.sup' hP (fun p ↦ R p u)) '' U)) :
    ∃ π : E → ℝ, P.IsSimplexWeightOn π ∧ ∀ u ∈ U, c ≤ ∑ p ∈ P, R p u * π p := by
  classical
  let PSub := {p : E // p ∈ P}
  let V := PSub → ℝ
  let B : Set V := Set.pi Set.univ fun _ : PSub ↦ Set.Iio c
  let A : Set V := {v : V | ∃ u ∈ U, ∀ p : PSub, R p.1 u ≤ v p}
  have hB_open : IsOpen B := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Iio
  have hB_conv : Convex ℝ B := convex_pi fun _ _ ↦ convex_Iio c
  have hA_conv : Convex ℝ A := by
    rintro v₁ ⟨u₁, hu₁, hv₁⟩ v₂ ⟨u₂, hu₂, hv₂⟩ a b ha hb hab
    refine ⟨a • u₁ + b • u₂, hUconv hu₁ hu₂ ha hb hab, fun p ↦ ?_⟩
    have hle := (hRconv p.1 p.2).2 hu₁ hu₂ ha hb hab
    simp only [smul_eq_mul] at hle
    exact hle.trans (add_le_add (mul_le_mul_of_nonneg_left (hv₁ p) ha)
      (mul_le_mul_of_nonneg_left (hv₂ p) hb))
  have hdisj : Disjoint B A := by
    rw [Set.disjoint_left]
    rintro v hvB ⟨u, hu, hvA⟩
    have hlt : ∀ p ∈ P, R p u < c := fun p hp ↦
      (hvA ⟨p, hp⟩).trans_lt (hvB ⟨p, hp⟩ (Set.mem_univ _))
    obtain ⟨p₀, hp₀, hmax⟩ := P.exists_mem_eq_sup' hP (fun p ↦ R p u)
    have hsup_lt : P.sup' hP (fun p ↦ R p u) < c := hmax.symm ▸ hlt p₀ hp₀
    have hle_sup : sInf ((fun u ↦ P.sup' hP (fun p ↦ R p u)) '' U) ≤
        P.sup' hP (fun p ↦ R p u) := csInf_le hbddS ⟨u, hu, rfl⟩
    linarith
  obtain ⟨f, α, hfB, hfA⟩ := geometric_hahn_banach_open hB_conv hB_open hA_conv hdisj
  let w : PSub → ℝ := fun p ↦ f (Pi.single p 1)
  have hw_nonneg : ∀ p : PSub, 0 ≤ w p := fun p ↦ by
    by_contra hneg
    push Not at hneg
    let v₀ : V := fun _ ↦ c - 1
    have hv₀B : v₀ ∈ B := fun _ _ ↦ show c - 1 < c by linarith
    let t : ℝ := max 0 ((α - f v₀ + 1) / (-w p))
    have ht0 : 0 ≤ t := le_max_left _ _
    let v : V := fun q ↦ if q = p then c - 1 - t else c - 1
    have hvB : v ∈ B := fun q _ ↦ by
      change v q < c
      dsimp only [v]
      split_ifs <;> linarith
    have hv_eq : v = v₀ - t • Pi.single p (1 : ℝ) := by
      ext q
      dsimp only [v, v₀]
      rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hqp : q = p
      · subst hqp; simp
      · simp [hqp]
    have hfv_lt : f v < α := hfB v hvB
    have hfv_eq : f v = f v₀ - t * w p := by
      rw [hv_eq, map_sub, map_smul, smul_eq_mul]
    have ht_ge : (α - f v₀ + 1) / (-w p) ≤ t := le_max_right _ _
    have hprod : α - f v₀ + 1 ≤ t * (-w p) := (div_le_iff₀ (neg_pos.mpr hneg)).mp ht_ge
    linarith
  have hf_eq : ∀ v : V, f v = ∑ p : PSub, v p * w p := fun v ↦ by
    conv_lhs => rw [pi_eq_sum_univ' v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [map_smul, smul_eq_mul]
  let W : ℝ := ∑ p : PSub, w p
  have hW_pos : 0 < W := by
    obtain ⟨u₀, hu₀⟩ := hU
    let v₀ : V := fun _ ↦ c - 1
    let v₁ : V := fun p ↦ R p.1 u₀
    have hv₀B : v₀ ∈ B := fun _ _ ↦ show c - 1 < c by linarith
    have hv₁A : v₁ ∈ A := ⟨u₀, hu₀, fun _ ↦ le_rfl⟩
    have hlt : f v₀ < f v₁ := (hfB v₀ hv₀B).trans_le (hfA v₁ hv₁A)
    have hne : W ≠ 0 := by
      intro hW0
      have hw0 : ∀ p : PSub, w p = 0 := fun p ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦ hw_nonneg q).mp hW0 p (Finset.mem_univ p)
      have hv0_eq : f v₀ = 0 := by
        rw [hf_eq v₀]
        exact Finset.sum_eq_zero fun p _ ↦ by simp [hw0 p]
      have hv1_eq : f v₁ = 0 := by
        rw [hf_eq v₁]
        exact Finset.sum_eq_zero fun p _ ↦ by simp [hw0 p]
      linarith
    exact lt_of_le_of_ne (Finset.sum_nonneg fun p _ ↦ hw_nonneg p) (Ne.symm hne)
  have hcW_le : c * W ≤ α := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let δ : ℝ := ε / W
    have hδ : 0 < δ := div_pos hε hW_pos
    let vδ : V := fun _ ↦ c - δ
    have hvδB : vδ ∈ B := fun _ _ ↦ show c - δ < c by linarith
    have hlt := hfB vδ hvδB
    rw [hf_eq vδ] at hlt
    have hsum : ∑ p : PSub, vδ p * w p = (c - δ) * W := by
      dsimp only [vδ, W]
      rw [← Finset.mul_sum]
    rw [hsum, sub_mul, div_mul_cancel₀ _ hW_pos.ne'] at hlt
    linarith
  let π : E → ℝ := fun p ↦ if hp : p ∈ P then w ⟨p, hp⟩ / W else 0
  refine ⟨π, ⟨fun p hp ↦ ?_, ?_⟩, fun u hu ↦ ?_⟩
  · simp only [π, hp, ↓reduceDIte]
    exact div_nonneg (hw_nonneg ⟨p, hp⟩) hW_pos.le
  · rw [← Finset.sum_attach P π, ← Finset.univ_eq_attach]
    have hsum_w : (∑ p : PSub, π p.1) = ∑ p : PSub, w p / W :=
      Finset.sum_congr rfl fun p _ ↦ by simp [π, p.2]
    rw [hsum_w, ← Finset.sum_div, div_self hW_pos.ne']
  · let vu : V := fun p ↦ R p.1 u
    have hvuA : vu ∈ A := ⟨u, hu, fun _ ↦ le_rfl⟩
    have hα_le : α ≤ f vu := hfA vu hvuA
    rw [hf_eq vu] at hα_le
    have hc_le_sum : c * W ≤ ∑ p : PSub, R p.1 u * w p := hcW_le.trans hα_le
    have hdiv := div_le_div_of_nonneg_right hc_le_sum hW_pos.le
    rw [mul_div_cancel_right₀ c hW_pos.ne', Finset.sum_div] at hdiv
    have hsum_eq : (∑ p ∈ P, R p u * π p) = ∑ p : PSub, R p.1 u * w p / W := by
      rw [← Finset.sum_attach P (fun p ↦ R p u * π p), ← Finset.univ_eq_attach]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [π, p.2, ↓reduceDIte]
      ring
    rw [hsum_eq]
    exact hdiv

end Helpers

/-! ### Proposition 1: Topology-free Hahn–Banach minimax -/

section Proposition1

/-- **Unconditional topology-free lower bound (`≥`)**: for any nonempty finite price set `P`,
nonempty convex set `U` in a real vector space `Θ`, and functions `R p` convex on `U` (without any
topology, continuity, or lower-boundedness hypotheses),
$$\inf_{u \in U} \sup_{p \in P} R(p, u) \le Z^*_{\mathrm{RR}}(P, U, R).$$ -/
theorem inf_sup_le_rrpoDiscreteValue_of_convexOn {E Θ : Type*} [AddCommGroup Θ] [Module ℝ Θ]
    {P : Finset E} (hP : P.Nonempty) {U : Set Θ} (hU : U.Nonempty) (hUconv : Convex ℝ U)
    {R : E → Θ → ℝ} (hRconv : ∀ p ∈ P, ConvexOn ℝ U (R p)) :
    sInf ((fun u ↦ sSup ((fun p ↦ R p u) '' (P : Set E))) '' U) ≤
      rrpoDiscreteValue P U R := by
  have himg : ((fun u ↦ sSup ((fun p ↦ R p u) '' (P : Set E))) '' U) =
      ((fun u ↦ P.sup' hP (fun p ↦ R p u)) '' U) := by
    ext y
    simp only [Set.mem_image, sSup_finset_eq_sup' hP]
  rw [himg]
  by_cases hbddS : BddBelow ((fun u ↦ P.sup' hP (fun p ↦ R p u)) '' U)
  · by_contra hlt
    push Not at hlt
    obtain ⟨c, hlt1, hlt2⟩ := exists_between hlt
    obtain ⟨π, hπ, hcπ⟩ := hahnBanach_simplex_lower_bound hP hU hUconv hRconv hbddS hlt2
    have hle_inf : c ≤ sInf ((fun u ↦ ∑ p ∈ P, R p u * π p) '' U) :=
      le_csInf (hU.image _) fun _ ⟨u, hu, h⟩ ↦ h ▸ hcπ u hu
    have hle_rr : sInf ((fun u ↦ ∑ p ∈ P, R p u * π p) '' U) ≤ rrpoDiscreteValue P U R := by
      rw [rrpoDiscreteValue_def]
      exact le_csSup (bddAbove_rrpoDiscreteValue P U R) ⟨π, hπ, rfl⟩
    linarith
  · rw [Real.sInf_of_not_bddBelow hbddS]
    obtain ⟨π₀, hπ₀⟩ := exists_simplexWeight_of_nonempty hP
    have hnot_bdd_π : ¬ BddBelow ((fun u ↦ ∑ p ∈ P, R p u * π₀ p) '' U) := by
      rintro ⟨b, hb⟩
      refine hbddS ⟨b, ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      have hbu : b ≤ ∑ p ∈ P, R p u * π₀ p := hb ⟨u, hu, rfl⟩
      calc
        b ≤ ∑ p ∈ P, R p u * π₀ p := hbu
        _ ≤ ∑ p ∈ P, P.sup' hP (fun q ↦ R q u) * π₀ p :=
            Finset.sum_le_sum fun p hp ↦
              mul_le_mul_of_nonneg_right (Finset.le_sup' (fun q ↦ R q u) hp) (hπ₀.1 p hp)
        _ = P.sup' hP (fun q ↦ R q u) * ∑ p ∈ P, π₀ p := (Finset.mul_sum P π₀ _).symm
        _ = P.sup' hP (fun q ↦ R q u) := by rw [hπ₀.2, mul_one]
    have hinf0 : sInf ((fun u ↦ ∑ p ∈ P, R p u * π₀ p) '' U) = 0 :=
      Real.sInf_of_not_bddBelow hnot_bdd_π
    rw [rrpoDiscreteValue_def]
    exact hinf0 ▸ le_csSup (bddAbove_rrpoDiscreteValue P U R) ⟨π₀, hπ₀, rfl⟩

/-- Extended-real discrete-price randomized robust optimal value
$\sup_{\pi \in \Delta_P} \inf_{u \in U} \sum_{p \in P} R(p, u) \pi_p$ in `EReal`. -/
@[expose] noncomputable def rrpoDiscreteERealValue {E Θ : Type*} (P : Finset E) (U : Set Θ)
    (R : E → Θ → ℝ) : EReal :=
  ⨆ π ∈ {π : E → ℝ | P.IsSimplexWeightOn π},
    ⨅ u ∈ U, ((∑ p ∈ P, R p u * π p : ℝ) : EReal)

/-- Definitional expansion of `rrpoDiscreteERealValue`. -/
lemma rrpoDiscreteERealValue_def {E Θ : Type*} (P : Finset E) (U : Set Θ) (R : E → Θ → ℝ) :
    rrpoDiscreteERealValue P U R =
      ⨆ π ∈ {π : E → ℝ | P.IsSimplexWeightOn π},
        ⨅ u ∈ U, ((∑ p ∈ P, R p u * π p : ℝ) : EReal) := rfl

/-- **Unconditional topology-free `EReal` minimax equality**: for any nonempty finite price set
`P`, nonempty convex set `U` in a real vector space `Θ`, and slices `R p` convex on `U` (with zero
topology, continuity, or boundedness hypotheses),
$$\sup_{\pi \in \Delta_P} \inf_{u \in U} \sum_{p \in P} R(p, u)\pi_p =
  \inf_{u \in U} \max_{p \in P} R(p, u)$$
in `EReal`. -/
theorem rrpoDiscreteERealValue_eq_iInf_iSup_of_convexOn {E Θ : Type*}
    [AddCommGroup Θ] [Module ℝ Θ] {P : Finset E} (hP : P.Nonempty)
    {U : Set Θ} (hU : U.Nonempty) (hUconv : Convex ℝ U) {R : E → Θ → ℝ}
    (hRconv : ∀ p ∈ P, ConvexOn ℝ U (R p)) :
    rrpoDiscreteERealValue P U R = ⨅ u ∈ U, ⨆ p ∈ (P : Set E), (R p u : EReal) := by
  have hiSup_eq : ∀ u : Θ,
      (⨆ p ∈ (P : Set E), (R p u : EReal)) = ((P.sup' hP (fun p ↦ R p u) : ℝ) : EReal) :=
    fun u ↦ by
      obtain ⟨p₀, hp₀, hmax⟩ := P.exists_mem_eq_sup' hP (fun p ↦ R p u)
      refine le_antisymm
        (iSup₂_le fun p hp ↦ EReal.coe_le_coe_iff.mpr (Finset.le_sup' (fun p ↦ R p u) hp)) ?_
      rw [hmax]
      exact le_iSup_of_le p₀ (le_iSup_of_le hp₀ le_rfl)
  refine le_antisymm ?_ ?_
  · rw [rrpoDiscreteERealValue_def]
    refine iSup₂_le fun π hπ ↦ le_iInf₂ fun u hu ↦ ?_
    rw [hiSup_eq u]
    refine iInf₂_le_of_le u hu (EReal.coe_le_coe_iff.mpr ?_)
    calc
      ∑ p ∈ P, R p u * π p
        ≤ ∑ p ∈ P, P.sup' hP (fun q ↦ R q u) * π p :=
          Finset.sum_le_sum fun p hp ↦
            mul_le_mul_of_nonneg_right (Finset.le_sup' (fun q ↦ R q u) hp) (hπ.1 p hp)
      _ = P.sup' hP (fun q ↦ R q u) * ∑ p ∈ P, π p := (Finset.mul_sum P π _).symm
      _ = P.sup' hP (fun q ↦ R q u) := by rw [hπ.2, mul_one]
  · have hrhs_eq : (⨅ u ∈ U, ⨆ p ∈ (P : Set E), (R p u : EReal)) =
        ⨅ u ∈ U, ((P.sup' hP (fun p ↦ R p u) : ℝ) : EReal) :=
      iInf_congr fun u ↦ iInf_congr fun _ ↦ hiSup_eq u
    rw [hrhs_eq]
    by_cases hbddS : BddBelow ((fun u ↦ P.sup' hP (fun p ↦ R p u)) '' U)
    · let γ : ℝ := sInf ((fun u ↦ P.sup' hP (fun p ↦ R p u)) '' U)
      have hrhs_le_γ :
          (⨅ u ∈ U, ((P.sup' hP (fun p ↦ R p u) : ℝ) : EReal)) ≤ (γ : EReal) := by
        refine EReal.le_of_forall_lt_iff_le.mp fun x hx ↦ ?_
        have hx' : γ < x := EReal.coe_lt_coe_iff.mp hx
        obtain ⟨y, hy, hy_lt⟩ :
            ∃ y ∈ (fun u ↦ P.sup' hP (fun p ↦ R p u)) '' U, y < x := by
          by_contra hall
          push Not at hall
          exact hx'.not_ge (le_csInf (hU.image _) fun y hy ↦ hall y hy)
        obtain ⟨u, hu, rfl⟩ := hy
        have hle : (⨅ v ∈ U, ((P.sup' hP (fun p ↦ R p v) : ℝ) : EReal)) ≤
            ((P.sup' hP (fun p ↦ R p u) : ℝ) : EReal) :=
          iInf₂_le (f := fun v _ ↦ ((P.sup' hP (fun p ↦ R p v) : ℝ) : EReal)) u hu
        exact hle.trans (EReal.coe_le_coe_iff.mpr hy_lt.le)
      have hγ_le_lhs : (γ : EReal) ≤ rrpoDiscreteERealValue P U R := by
        refine EReal.le_of_forall_ratCast_lt_imp_le fun q hq ↦ ?_
        have hc : (q : ℝ) < γ := EReal.coe_lt_coe_iff.mp hq
        obtain ⟨π, hπ, hcπ⟩ := hahnBanach_simplex_lower_bound hP hU hUconv hRconv hbddS hc
        refine le_trans (le_iInf₂ fun u hu ↦ EReal.coe_le_coe_iff.mpr (hcπ u hu)) ?_
        rw [rrpoDiscreteERealValue_def]
        exact le_iSup_of_le π (le_iSup_of_le hπ le_rfl)
      exact hrhs_le_γ.trans hγ_le_lhs
    · have hrhs_bot : (⨅ u ∈ U, ((P.sup' hP (fun p ↦ R p u) : ℝ) : EReal)) = ⊥ := by
        rw [EReal.eq_bot_iff_forall_lt]
        intro y
        obtain ⟨u, hu, hu_lt⟩ : ∃ u ∈ U, P.sup' hP (fun p ↦ R p u) < y := by
          by_contra hall
          push Not at hall
          exact hbddS ⟨y, by rintro _ ⟨u, hu, rfl⟩; exact hall u hu⟩
        exact (iInf₂_le (f := fun v _ ↦ ((P.sup' hP (fun p ↦ R p v) : ℝ) : EReal)) u hu).trans_lt
          (EReal.coe_lt_coe_iff.mpr hu_lt)
      rw [hrhs_bot]
      exact bot_le

/-- **Topology-free Hahn–Banach minimax equality (sharp simplex-mixture guard)**: for any
nonempty finite price set `P`, nonempty convex set `U` in a real vector space `Θ`, and convex
slices `R p` on `U` (zero `[TopologicalSpace Θ]` and zero `ContinuousOn`), if every simplex mixture
`u ↦ ∑ p ∈ P, R p u * π p` is bounded below on `U`, then
$$Z^*_{\mathrm{RR}}(P, U, R) = \inf_{u \in U} \sup_{p \in P} R(p, u).$$ -/
theorem rrpoDiscreteValue_eq_inf_sup_of_convexOn_of_bddBelow_simplex {E Θ : Type*}
    [AddCommGroup Θ] [Module ℝ Θ] {P : Finset E} (hP : P.Nonempty)
    {U : Set Θ} (hU : U.Nonempty) (hUconv : Convex ℝ U) {R : E → Θ → ℝ}
    (hbdd : ∀ π : E → ℝ, P.IsSimplexWeightOn π → BddBelow ((fun u ↦ ∑ p ∈ P, R p u * π p) '' U))
    (hRconv : ∀ p ∈ P, ConvexOn ℝ U (R p)) :
    rrpoDiscreteValue P U R = sInf ((fun u ↦ sSup ((fun p ↦ R p u) '' (P : Set E))) '' U) := by
  refine le_antisymm ?_ (inf_sup_le_rrpoDiscreteValue_of_convexOn hP hU hUconv hRconv)
  have himg : ((fun u ↦ sSup ((fun p ↦ R p u) '' (P : Set E))) '' U) =
      ((fun u ↦ P.sup' hP (fun p ↦ R p u)) '' U) := by
    ext y
    simp only [Set.mem_image, sSup_finset_eq_sup' hP]
  rw [himg, rrpoDiscreteValue_def]
  obtain ⟨π₀, hπ₀⟩ := exists_simplexWeight_of_nonempty hP
  refine csSup_le ⟨_, π₀, hπ₀, rfl⟩ fun _ ⟨π, hπ, h⟩ ↦ h ▸ le_csInf (hU.image _) ?_
  rintro _ ⟨u, hu, rfl⟩
  refine (csInf_le (hbdd π hπ) ⟨u, hu, rfl⟩).trans ?_
  calc
    ∑ p ∈ P, R p u * π p
      ≤ ∑ p ∈ P, P.sup' hP (fun q ↦ R q u) * π p :=
        Finset.sum_le_sum fun p hp ↦
          mul_le_mul_of_nonneg_right (Finset.le_sup' (fun q ↦ R q u) hp) (hπ.1 p hp)
    _ = P.sup' hP (fun q ↦ R q u) * ∑ p ∈ P, π p := (Finset.mul_sum P π _).symm
    _ = P.sup' hP (fun q ↦ R q u) := by rw [hπ.2, mul_one]

/-- **Topology-free Hahn–Banach minimax equality**: for any nonempty finite price set `P`, nonempty
convex set `U` in a real vector space `Θ`, and revenue slices `R p` that are convex and bounded
below on `U` (zero `[TopologicalSpace Θ]` and zero `ContinuousOn`),
$$Z^*_{\mathrm{RR}}(P, U, R) = \inf_{u \in U} \sup_{p \in P} R(p, u).$$ -/
theorem rrpoDiscreteValue_eq_inf_sup_of_convexOn_of_bddBelow {E Θ : Type*}
    [AddCommGroup Θ] [Module ℝ Θ] {P : Finset E} (hP : P.Nonempty)
    {U : Set Θ} (hU : U.Nonempty) (hUconv : Convex ℝ U) {R : E → Θ → ℝ}
    (hbdd : ∀ p ∈ P, BddBelow ((fun u ↦ R p u) '' U))
    (hRconv : ∀ p ∈ P, ConvexOn ℝ U (R p)) :
    rrpoDiscreteValue P U R = sInf ((fun u ↦ sSup ((fun p ↦ R p u) '' (P : Set E))) '' U) :=
  rrpoDiscreteValue_eq_inf_sup_of_convexOn_of_bddBelow_simplex hP hU hUconv
    (fun _ hπ ↦ bddBelow_simplexSum_of_slices hbdd hπ) hRconv

/-- **Topology-free Hahn–Banach minimax equality for nonnegative revenues**: when `0 ≤ R p u` for
all `p ∈ P` and `u ∈ U`, lower boundedness holds automatically, so no `[TopologicalSpace Θ]`,
`ContinuousOn`, or `BddBelow` hypotheses are needed. -/
theorem rrpoDiscreteValue_eq_inf_sup_of_convexOn_nonneg {E Θ : Type*}
    [AddCommGroup Θ] [Module ℝ Θ] {P : Finset E} (hP : P.Nonempty)
    {U : Set Θ} (hU : U.Nonempty) (hUconv : Convex ℝ U) {R : E → Θ → ℝ}
    (hRnn : ∀ p ∈ P, ∀ u ∈ U, 0 ≤ R p u) (hRconv : ∀ p ∈ P, ConvexOn ℝ U (R p)) :
    rrpoDiscreteValue P U R = sInf ((fun u ↦ sSup ((fun p ↦ R p u) '' (P : Set E))) '' U) :=
  rrpoDiscreteValue_eq_inf_sup_of_convexOn_of_bddBelow hP hU hUconv
    (fun p hp ↦ ⟨0, fun _ ⟨u, hu, h⟩ ↦ h ▸ hRnn p hp u hu⟩) hRconv

/-- **Necessity of `BddBelow` guard for `ℝ`-valued `sInf` equality**: without lower boundedness on
individual slices, `Real.sInf` totalizes unbounded-below sets to `0`, breaking the `ℝ`-valued
minimax equality even for affine slices on `U = [0, ∞)` (`0 ≠ -10`). -/
theorem not_rrpoDiscreteValue_eq_inf_sup_without_bddBelow :
    ¬ (∀ (E Θ : Type) [AddCommGroup Θ] [Module ℝ Θ]
        (P : Finset E) (_ : P.Nonempty) (U : Set Θ) (_ : U.Nonempty) (_ : Convex ℝ U)
        (R : E → Θ → ℝ) (_ : ∀ p ∈ P, ConvexOn ℝ U (R p)),
        rrpoDiscreteValue P U R = sInf ((fun u ↦ sSup ((fun p ↦ R p u) '' (P : Set E))) '' U)) := by
  intro hall
  let P : Finset ℝ := {1, 2}
  let U : Set ℝ := Set.Ici (0 : ℝ)
  let R : ℝ → ℝ → ℝ := fun p u ↦ if p = 1 then u - 10 else -u - 10
  have hP : P.Nonempty := ⟨1, by simp [P]⟩
  have hU : U.Nonempty := ⟨0, le_rfl⟩
  have hUconv : Convex ℝ U := convex_Ici 0
  have hRconv : ∀ p ∈ P, ConvexOn ℝ U (R p) := fun p hp ↦ by
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · have hf : R 1 = fun u ↦ u - 10 := funext fun u ↦ by simp [R]
      rw [hf]
      exact (convexOn_id hUconv).sub (concaveOn_const 10 hUconv)
    · have hf : R 2 = fun u ↦ -u - 10 :=
        funext fun u ↦ by simp [R, show (2 : ℝ) ≠ 1 by norm_num]
      rw [hf]
      exact ((concaveOn_id hUconv).neg).sub (concaveOn_const 10 hUconv)
  have heq := hall ℝ ℝ P hP U hU hUconv R hRconv
  have hrhs : sInf ((fun u ↦ sSup ((fun p ↦ R p u) '' (P : Set ℝ))) '' U) = -10 := by
    have hsup : ∀ u ∈ U, sSup ((fun p ↦ R p u) '' (P : Set ℝ)) = u - 10 := fun u hu ↦ by
      rw [sSup_finset_eq_sup' hP]
      refine le_antisymm (Finset.sup'_le hP _ fun p hp ↦ ?_) ?_
      · simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · simp [R]
        · have hu0 : 0 ≤ u := hu
          simp only [R, show (2 : ℝ) ≠ 1 by norm_num, ↓reduceIte]
          linarith
      · exact (show R 1 u = u - 10 by simp [R]) ▸ Finset.le_sup' (fun p ↦ R p u) (by simp [P])
    refine le_antisymm ?_ (le_csInf (hU.image _) ?_)
    · exact csInf_le ⟨-10, fun _ ⟨u, hu, h⟩ ↦ by
        dsimp only at h; rw [← h, hsup u hu]; linarith [show 0 ≤ u from hu]⟩
        ⟨0, le_rfl, (hsup 0 le_rfl).trans (by norm_num)⟩
    · rintro _ ⟨u, hu, rfl⟩
      dsimp only
      rw [hsup u hu]
      linarith [show 0 ≤ u from hu]
  have hlhs_ge : (0 : ℝ) ≤ rrpoDiscreteValue P U R := by
    let π₂ : ℝ → ℝ := fun p ↦ if p = 2 then 1 else 0
    have hπ₂ : P.IsSimplexWeightOn π₂ := by
      refine ⟨fun p _ ↦ by dsimp [π₂]; split_ifs <;> norm_num, ?_⟩
      rw [Finset.sum_pair (by norm_num : (1 : ℝ) ≠ 2)]
      simp [π₂]
    have hnot_bdd : ¬ BddBelow ((fun u ↦ ∑ p ∈ P, R p u * π₂ p) '' U) := by
      rintro ⟨b, hb⟩
      let u : ℝ := max 0 (-b - 9)
      have huU : u ∈ U := le_max_left _ _
      have hsum : ∑ p ∈ P, R p u * π₂ p = -u - 10 := by
        rw [Finset.sum_pair (by norm_num : (1 : ℝ) ≠ 2)]
        simp [π₂, R]
      have hbu : b ≤ -u - 10 := hsum ▸ hb ⟨u, huU, rfl⟩
      linarith [le_max_right (0 : ℝ) (-b - 9)]
    rw [rrpoDiscreteValue_def]
    exact (Real.sInf_of_not_bddBelow hnot_bdd) ▸
      le_csSup (bddAbove_rrpoDiscreteValue P U R) ⟨π₂, hπ₂, rfl⟩
  linarith

/-- **Proposition 1 (`proposition:equivalence_SD_randproof_finitePcal`, EC.1.6 lines 1547–1559)**:
without any topology on `Θ` or continuity of `R`, when `P` is a nonempty finite price set, `U` is
a nonempty convex set, and each slice `R p` is convex and bounded below on `U`, the problem is
randomization-proof if and only if strong duality holds:
$$Z^*_{\mathrm{DR}} = \inf_{u \in U} \sup_{p \in P} R(p, u).$$ -/
theorem randomizationProof_iff_strongDuality_of_convexOn_of_bddBelow {E Θ : Type*}
    [AddCommGroup Θ] [Module ℝ Θ] {P : Finset E} (hP : P.Nonempty)
    {U : Set Θ} (hU : U.Nonempty) (hUconv : Convex ℝ U) {R : E → Θ → ℝ}
    (hbdd : ∀ p ∈ P, BddBelow ((fun u ↦ R p u) '' U))
    (hRconv : ∀ p ∈ P, ConvexOn ℝ U (R p)) :
    IsRandomizationProof (drpoParamValue (P : Set E) U R) (rrpoDiscreteValue P U R) ↔
      drpoParamValue (P : Set E) U R = minimaxParamValue P U R := by
  have heq := rrpoDiscreteValue_eq_inf_sup_of_convexOn_of_bddBelow hP hU hUconv hbdd hRconv
  rw [← minimaxParamValue_def] at heq
  rw [isRandomizationProof_iff, heq, eq_comm]

/-- **Necessity of `BddBelow` guard in `ℝ` for Proposition 1 equivalence**: without slicewise
lower boundedness, `Real.sInf` totalization to `0` can yield `IsRandomizationProof` (`0 = 0`) while
strong duality fails (`0 ≠ -10`). -/
theorem not_randomizationProof_iff_strongDuality_without_bddBelow :
    ¬ (∀ (E Θ : Type) [AddCommGroup Θ] [Module ℝ Θ]
        (P : Finset E) (_ : P.Nonempty) (U : Set Θ) (_ : U.Nonempty) (_ : Convex ℝ U)
        (R : E → Θ → ℝ) (_ : ∀ p ∈ P, ConvexOn ℝ U (R p)),
        IsRandomizationProof (drpoParamValue (P : Set E) U R) (rrpoDiscreteValue P U R) →
        drpoParamValue (P : Set E) U R = minimaxParamValue P U R) := by
  intro hall
  let P : Finset ℝ := {1, 2}
  let U : Set ℝ := Set.Ici (0 : ℝ)
  let R : ℝ → ℝ → ℝ := fun p u ↦ if p = 1 then u - 10 else -u - 10
  have hP : P.Nonempty := ⟨1, by simp [P]⟩
  have hU : U.Nonempty := ⟨0, le_rfl⟩
  have hUconv : Convex ℝ U := convex_Ici 0
  have hRconv : ∀ p ∈ P, ConvexOn ℝ U (R p) := fun p hp ↦ by
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · have hf : R 1 = fun u ↦ u - 10 := funext fun u ↦ by simp [R]
      rw [hf]
      exact (convexOn_id hUconv).sub (concaveOn_const 10 hUconv)
    · have hf : R 2 = fun u ↦ -u - 10 :=
        funext fun u ↦ by simp [R, show (2 : ℝ) ≠ 1 by norm_num]
      rw [hf]
      exact ((concaveOn_id hUconv).neg).sub (concaveOn_const 10 hUconv)
  have hInf1 : sInf ((fun u ↦ R 1 u) '' U) = -10 := by
    refine le_antisymm ?_ (le_csInf (hU.image _) ?_)
    · exact csInf_le ⟨-10, fun _ ⟨u, hu, h⟩ ↦ by
        rw [← h]; simp only [R, ↓reduceIte]; linarith [show 0 ≤ u from hu]⟩
        ⟨0, le_rfl, by simp [R]⟩
    · rintro _ ⟨u, hu, rfl⟩; simp only [R, ↓reduceIte]; linarith [show 0 ≤ u from hu]
  have hInf2 : sInf ((fun u ↦ R 2 u) '' U) = 0 := by
    apply Real.sInf_of_not_bddBelow
    rintro ⟨b, hb⟩
    let u : ℝ := max 0 (-b - 9)
    have huU : u ∈ U := le_max_left _ _
    have hbu : b ≤ -u - 10 := by
      have h := hb ⟨u, huU, rfl⟩
      simpa [R] using h
    linarith [le_max_right (0 : ℝ) (-b - 9)]
  have hDR : drpoParamValue (P : Set ℝ) U R = 0 := by
    rw [drpoParamValue_def, show (P : Set ℝ) = {1, 2} by simp [P], Set.image_pair,
      hInf1, hInf2, csSup_pair]
    norm_num
  have hRR : rrpoDiscreteValue P U R = 0 := by
    refine le_antisymm ?_ (hDR ▸ drpoParamValue_le_rrpoDiscreteValue hP U R)
    rw [rrpoDiscreteValue_def]
    obtain ⟨π₀, hπ₀⟩ := exists_simplexWeight_of_nonempty hP
    refine csSup_le ⟨_, π₀, hπ₀, rfl⟩ fun _ ⟨π, hπ, h⟩ ↦ h ▸ ?_
    dsimp only
    by_cases hbddπ : BddBelow ((fun u ↦ ∑ p ∈ P, R p u * π p) '' U)
    · have hle0 := csInf_le hbddπ ⟨0, le_rfl, rfl⟩
      have hsum0 : ∑ p ∈ P, R p 0 * π p = -10 * π 1 + -10 * π 2 := by
        rw [Finset.sum_pair (by norm_num : (1 : ℝ) ≠ 2)]; simp [R]
      have hsumπ : π 1 + π 2 = 1 := by
        simpa [P, Finset.sum_pair (by norm_num : (1 : ℝ) ≠ 2)] using hπ.2
      dsimp only at hle0
      linarith
    · rw [Real.sInf_of_not_bddBelow hbddπ]
  have hMM : minimaxParamValue P U R = -10 := by
    rw [minimaxParamValue_eq_sInf_sup' hP]
    have hsup : ∀ u ∈ U, P.sup' hP (fun p ↦ R p u) = u - 10 := fun u hu ↦ by
      refine le_antisymm (Finset.sup'_le hP _ fun p hp ↦ ?_) ?_
      · simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · simp [R]
        · simp only [R, show (2 : ℝ) ≠ 1 by norm_num, ↓reduceIte]
          linarith [show 0 ≤ u from hu]
      · exact (show R 1 u = u - 10 by simp [R]) ▸ Finset.le_sup' (fun p ↦ R p u) (by simp [P])
    refine le_antisymm ?_ (le_csInf (hU.image _) ?_)
    · exact csInf_le ⟨-10, fun _ ⟨u, hu, h⟩ ↦ by
        dsimp only at h; rw [← h, hsup u hu]; linarith [show 0 ≤ u from hu]⟩
        ⟨0, le_rfl, by dsimp only; rw [hsup 0 le_rfl]; norm_num⟩
    · rintro _ ⟨u, hu, rfl⟩; dsimp only; rw [hsup u hu]; linarith [show 0 ≤ u from hu]
  have hproof : IsRandomizationProof (drpoParamValue (P : Set ℝ) U R) (rrpoDiscreteValue P U R)
    := by
    rw [isRandomizationProof_iff, hDR, hRR]
  have heq := hall ℝ ℝ P hP U hU hUconv R hRconv hproof
  linarith

private lemma fin2_erase_zero_ext : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
private lemma fin2_erase_one_ext : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide

private lemma linearDemand_fin2_zero (u : DemandParams 2) (p : Fin 2 → ℝ) :
    linearDemand u p 0 = u.alpha 0 - u.beta 0 * p 0 + u.gamma 0 1 * p 1 := by
  simp only [linearDemand_def, fin2_erase_zero_ext, Finset.sum_singleton]

private lemma linearDemand_fin2_one (u : DemandParams 2) (p : Fin 2 → ℝ) :
    linearDemand u p 1 = u.alpha 1 - u.beta 1 * p 1 + u.gamma 1 0 * p 0 := by
  simp only [linearDemand_def, fin2_erase_one_ext, Finset.sum_singleton]

private lemma linearRevenue_fin2_ext (u : DemandParams 2) (p : Fin 2 → ℝ) :
    linearRevenue u p =
      p 0 * (u.alpha 0 - u.beta 0 * p 0 + u.gamma 0 1 * p 1) +
      p 1 * (u.alpha 1 - u.beta 1 * p 1 + u.gamma 1 0 * p 0) := by
  simp only [linearRevenue_def, revenue_def, Fin.sum_univ_two, linearDemand_def,
    fin2_erase_zero_ext, fin2_erase_one_ext, Finset.sum_singleton]

/-- **Non-degenerate two-product (`I = 2`) noncompact witness for Proposition 1**:
on `P = {![1, 1], ![2, 1]}` and the noncompact convex ray
`U = {u₀ + t • v | t ≥ 0}` in `DemandParams 2` (with cross-price sensitivities `1/2`),
demands are strictly positive throughout `P × U`, `Z^*_{DR} = Z^*_{RR} = minimaxParamValue = 9`,
and `randomizationProof_iff_strongDuality_of_convexOn_of_bddBelow` certifies both strong duality
and randomization-proofness without compactness. -/
theorem proposition1_equivalence_witness :
    let p₁ : Fin 2 → ℝ := ![1, 1]
    let p₂ : Fin 2 → ℝ := ![2, 1]
    let P : Finset (Fin 2 → ℝ) := {p₁, p₂}
    let u₀ : DemandParams 2 := ⟨![4, 4], ![1, 1], !![0, 1 / 2; 1 / 2, 0]⟩
    let v : DemandParams 2 := ⟨![1, 0], ![0, 0], !![0, 0; 0, 0]⟩
    let U : Set (DemandParams 2) := Set.image (fun t : ℝ ↦ u₀ + t • v) (Set.Ici 0)
    let R : (Fin 2 → ℝ) → DemandParams 2 → ℝ := fun p u ↦ linearRevenue u p
    p₁ ≠ p₂ ∧ P.Nonempty ∧ U.Nonempty ∧ Convex ℝ U ∧ ¬ IsCompact U ∧
      (∀ p ∈ P, ∀ u ∈ U, ∀ i, 0 < linearDemand u p i) ∧
      (∀ p ∈ P, ConvexOn ℝ U (R p)) ∧
      drpoParamValue (P : Set (Fin 2 → ℝ)) U R = 9 ∧
      rrpoDiscreteValue P U R = 9 ∧
      minimaxParamValue P U R = 9 ∧
      IsRandomizationProof (drpoParamValue (P : Set (Fin 2 →
        ℝ)) U R) (rrpoDiscreteValue P U R) := by
  intro p₁ p₂ P u₀ v U R
  have hp12 : p₁ ≠ p₂ := fun h ↦ by have := congrFun h 0; norm_num [p₁, p₂] at this
  have hP_ne : P.Nonempty := ⟨p₁, by simp [P]⟩
  have hU_ne : U.Nonempty := ⟨u₀, 0, le_rfl, by simp⟩
  have hU_conv : Convex ℝ U := by
    rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ a b ha hb hab
    refine ⟨a * t₁ + b * t₂, add_nonneg (mul_nonneg ha ht₁) (mul_nonneg hb ht₂), ?_⟩
    ext i
    · simp only [DemandParams.add_alpha, DemandParams.smul_alpha, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      linear_combination -(u₀.alpha i) * hab
    · simp only [DemandParams.add_beta, DemandParams.smul_beta, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      linear_combination -(u₀.beta i) * hab
    · simp only [DemandParams.add_gamma, DemandParams.smul_gamma, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      linear_combination -(u₀.gamma i _) * hab
  have hU_not_comp : ¬ IsCompact U := by
    intro hcomp
    have hcont_a : ContinuousOn (fun u : DemandParams 2 ↦ u.alpha 0) U :=
      ((continuous_apply (0 : Fin 2)).comp DemandParams.continuous_alpha).continuousOn
    obtain ⟨M, hM⟩ := (hcomp.image_of_continuousOn hcont_a).bddAbove
    let t : ℝ := max 0 (M + 1)
    have hle : 4 + t ≤ M := by
      have hm := hM ⟨u₀ + t • v, ⟨t, le_max_left _ _, rfl⟩, rfl⟩
      simpa [u₀, v] using hm
    linarith [le_max_right (0 : ℝ) (M + 1)]
  have hgam : ∀ (t : ℝ) (i j : Fin 2), (u₀ + t • v).gamma i j = u₀.gamma i j := fun t i j ↦ by
    change u₀.gamma i j + t * v.gamma i j = u₀.gamma i j
    have hv0 : v.gamma i j = 0 := by fin_cases i <;> fin_cases j <;> simp [v]
    rw [hv0, mul_zero, add_zero]
  have hu0_g01 : u₀.gamma 0 1 = 1 / 2 := by simp [u₀]
  have hu0_g10 : u₀.gamma 1 0 = 1 / 2 := by simp [u₀]
  have hd_pos : ∀ p ∈ P, ∀ u ∈ U, ∀ i, 0 < linearDemand u p i := by
    rintro p hp _ ⟨t, ht, rfl⟩ i
    have ht0 : 0 ≤ t := ht
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> fin_cases i
    · change 0 < linearDemand (u₀ + t • v) p₁ 0
      rw [linearDemand_fin2_zero, hgam, hu0_g01]; simp [u₀, v, p₁]; linarith
    · change 0 < linearDemand (u₀ + t • v) p₁ 1
      rw [linearDemand_fin2_one, hgam, hu0_g10]; simp [u₀, v, p₁]; linarith
    · change 0 < linearDemand (u₀ + t • v) p₂ 0
      rw [linearDemand_fin2_zero, hgam, hu0_g01]; simp [u₀, v, p₂]; linarith
    · change 0 < linearDemand (u₀ + t • v) p₂ 1
      rw [linearDemand_fin2_one, hgam, hu0_g10]; simp [u₀, v, p₂]
  have hR_nonneg : ∀ p ∈ P, ∀ u ∈ U, 0 ≤ R p u := fun p hp u hu ↦ by
    dsimp [R]; rw [linearRevenue_def, revenue_def]
    refine Finset.sum_nonneg fun i _ ↦ mul_nonneg ?_ (hd_pos p hp u hu i).le
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> fin_cases i <;> norm_num [p₁, p₂]
  have hR_conv : ∀ p ∈ P, ConvexOn ℝ U (R p) := fun p _ ↦
    (convexOn_linearRevenue_param p).subset (Set.subset_univ U) hU_conv
  have hR1_t : ∀ t : ℝ, R p₁ (u₀ + t • v) = 7 + t := fun t ↦ by
    dsimp [R]; rw [linearRevenue_fin2_ext, hgam, hgam, hu0_g01, hu0_g10]
    simp [u₀, v, p₁]; ring
  have hR2_t : ∀ t : ℝ, R p₂ (u₀ + t • v) = 9 + 2 * t := fun t ↦ by
    dsimp [R]; rw [linearRevenue_fin2_ext, hgam, hgam, hu0_g01, hu0_g10]
    simp [u₀, v, p₂]; ring
  have hu0_mem : u₀ ∈ U := ⟨0, le_rfl, by simp⟩
  have hInf1 : sInf ((fun u ↦ R p₁ u) '' U) = 7 := by
    refine le_antisymm (csInf_le ⟨7, ?_⟩ ⟨u₀, hu0_mem, by simpa using hR1_t 0⟩)
      (le_csInf (hU_ne.image _) ?_)
    · rintro _ ⟨_, ⟨t, ht, rfl⟩, h⟩; dsimp only at h; rw [← h, hR1_t]; linarith [show 0 ≤ t from ht]
    · rintro _ ⟨_, ⟨t, ht, rfl⟩, h⟩; dsimp only at h; rw [← h, hR1_t]; linarith [show 0 ≤ t from ht]
  have hInf2 : sInf ((fun u ↦ R p₂ u) '' U) = 9 := by
    refine le_antisymm (csInf_le ⟨9, ?_⟩ ⟨u₀, hu0_mem, by simpa using hR2_t 0⟩)
      (le_csInf (hU_ne.image _) ?_)
    · rintro _ ⟨_, ⟨t, ht, rfl⟩, h⟩; dsimp only at h; rw [← h, hR2_t]; linarith [show 0 ≤ t from ht]
    · rintro _ ⟨_, ⟨t, ht, rfl⟩, h⟩; dsimp only at h; rw [← h, hR2_t]; linarith [show 0 ≤ t from ht]
  have hDR : drpoParamValue (P : Set (Fin 2 → ℝ)) U R = 9 := by
    rw [drpoParamValue_def, show (P : Set (Fin 2 → ℝ)) = {p₁, p₂} by simp [P], Set.image_pair,
      hInf1, hInf2, csSup_pair]
    norm_num
  have hMM : minimaxParamValue P U R = 9 := by
    rw [minimaxParamValue_eq_sInf_sup' hP_ne]
    have hsup_ge : ∀ u ∈ U, 9 ≤ P.sup' hP_ne (fun p ↦ R p u) := by
      rintro _ ⟨t, ht, rfl⟩
      have h2 := Finset.le_sup' (fun p ↦ R p (u₀ + t • v)) (show p₂ ∈ P by simp [P])
      rw [hR2_t] at h2
      linarith [show 0 ≤ t from ht]
    have hsup_0 : P.sup' hP_ne (fun p ↦ R p u₀) = 9 := by
      refine le_antisymm (Finset.sup'_le hP_ne _ fun p hp ↦ ?_) ?_
      · simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · have h := hR1_t 0; simp only [zero_smul, add_zero] at h; linarith
        · have h := hR2_t 0; simp only [zero_smul, add_zero, mul_zero] at h; linarith
      · have h := hR2_t 0; simp only [zero_smul, add_zero, mul_zero] at h
        exact h ▸ Finset.le_sup' (fun p ↦ R p u₀) (by simp [P])
    exact le_antisymm (csInf_le ⟨9, fun _ ⟨u, hu, h⟩ ↦ h ▸ hsup_ge u hu⟩
      ⟨u₀, hu0_mem, hsup_0⟩) (le_csInf (hU_ne.image _) fun _ ⟨u, hu, h⟩ ↦ h ▸ hsup_ge u hu)
  have hRR : rrpoDiscreteValue P U R = 9 := by
    rw [rrpoDiscreteValue_eq_inf_sup_of_convexOn_nonneg hP_ne hU_ne hU_conv hR_nonneg hR_conv,
      ← minimaxParamValue_def, hMM]
  have hproof : IsRandomizationProof (drpoParamValue (P : Set (Fin 2 → ℝ)) U R)
      (rrpoDiscreteValue P U R) :=
    (randomizationProof_iff_strongDuality_of_convexOn_of_bddBelow hP_ne hU_ne hU_conv
      (fun p hp ↦ ⟨0, fun _ ⟨u, hu, h⟩ ↦ h ▸ hR_nonneg p hp u hu⟩) hR_conv).mpr
      (hDR.trans hMM.symm)
  exact ⟨hp12, hP_ne, hU_ne, hU_conv, hU_not_comp, hd_pos, hR_conv, hDR, hRR, hMM, hproof⟩

end Proposition1

/-! ### Example 3 (`example:concave_strong_duality_fails`, EC.2.1 lines 1892–1912) -/

section Example3StrongDualityFails

/-- **Example 3 (`example:concave_strong_duality_fails`, EC.2.1 lines 1892–1912)**:
on `P = [5, 10]` with concave quadratic revenues $R_1(p) = p(10 - p)$ and
$R_2(p) = p(4 - 0.2 p)$, the problem is randomization-proof with
$Z^*_{\mathrm{DR}} = Z^*_{\mathrm{RR}} = 75/4$, whereas the strong-duality upper value is
$\min_{R \in \{R_1, R_2\}} \max_{p \in [5, 10]} R(p) = \min\{25, 20\} = 20 \neq 75/4$. -/
theorem example3_concave_strong_duality_fails :
    let P : Set ℝ := Set.Icc 5 10
    let R₁ : ℝ → ℝ := fun p ↦ p * (10 - p)
    let R₂ : ℝ → ℝ := fun p ↦ p * (4 - 0.2 * p)
    let Rcal : Set (ℝ → ℝ) := {R₁, R₂}
    P.Nonempty ∧ IsCompact P ∧ Convex ℝ P ∧
      ConcaveOn ℝ P R₁ ∧ ConcaveOn ℝ P R₂ ∧
      drpoValue P Rcal = 75 / 4 ∧
      rrpoValue P Rcal = 75 / 4 ∧
      IsRandomizationProof (drpoValue P Rcal) (rrpoValue P Rcal) ∧
      sInf ((fun R : ℝ → ℝ ↦ sSup (R '' P)) '' Rcal) = 20 ∧
      drpoValue P Rcal ≠ sInf ((fun R : ℝ → ℝ ↦ sSup (R '' P)) '' Rcal) := by
  intro P R₁ R₂ Rcal
  have hP_ne : P.Nonempty := ⟨5, by norm_num [P]⟩
  have hP_comp : IsCompact P := isCompact_Icc
  have hP_conv : Convex ℝ P := convex_Icc 5 10
  have hR1_eq : R₁ = example2Rev1 := rfl
  have hR2_eq : R₂ = example2Rev2 := funext fun p ↦ by simp only [R₂, example2Rev2_def]; norm_num
  have hRcal_eq : Rcal = example2RevSet := by simp only [Rcal, example2RevSet_def, hR1_eq, hR2_eq]
  have hR1_conc : ConcaveOn ℝ P R₁ :=
    hR1_eq ▸ concaveOn_example2Rev1.subset (Set.subset_univ P) hP_conv
  have hR2_conc : ConcaveOn ℝ P R₂ :=
    hR2_eq ▸ concaveOn_example2Rev2.subset (Set.subset_univ P) hP_conv
  have hR1_cont : ContinuousOn R₁ P :=
    (continuous_id.mul (continuous_const.sub continuous_id)).continuousOn
  have hR2_cont : ContinuousOn R₂ P :=
    (continuous_id.mul (continuous_const.sub (continuous_const.mul continuous_id))).continuousOn
  have hproof : IsRandomizationProof (drpoValue P Rcal) (rrpoValue P Rcal) := by
    refine randomizationProof_of_concaveOn_compact_of_finite hP_ne hP_comp hP_conv
      ⟨R₁, by simp [Rcal]⟩ ((Set.finite_singleton R₂).insert R₁) ?_ ?_
    · rintro R hR
      simp only [Rcal, Set.mem_insert_iff, Set.mem_singleton_iff] at hR
      rcases hR with rfl | rfl
      · exact hR1_conc
      · exact hR2_conc
    · rintro R hR
      simp only [Rcal, Set.mem_insert_iff, Set.mem_singleton_iff] at hR
      rcases hR with rfl | rfl
      · exact hR1_cont
      · exact hR2_cont
  have hDR : drpoValue P Rcal = 75 / 4 := by
    rw [drpoValue_def]
    have hpair : ∀ p : ℝ, sInf ((fun R : ℝ → ℝ ↦ R p) '' Rcal) = min (R₁ p) (R₂ p) := fun p ↦ by
      rw [show Rcal = {R₁, R₂} from rfl, Set.image_pair, csInf_pair]
    have hub : ∀ p ∈ P, sInf ((fun R : ℝ → ℝ ↦ R p) '' Rcal) ≤ 75 / 4 := fun p hp ↦ by
      rw [hpair p]
      rcases le_total p (15 / 2) with hle | hge
      · refine (min_le_right _ _).trans ?_
        have h1 : 0 ≤ (15 / 2 - p) * (25 / 2 - p) / 5 := by
          have ha : 0 ≤ 15 / 2 - p := by linarith
          have hb : 0 ≤ 25 / 2 - p := by linarith
          positivity
        dsimp only [R₂]
        linarith
      · refine (min_le_left _ _).trans ?_
        have h1 : 0 ≤ (p - 15 / 2) * (p - 5 / 2) := by
          have ha : 0 ≤ p - 15 / 2 := by linarith
          have hb : 0 ≤ p - 5 / 2 := by linarith [hp.1]
          positivity
        dsimp only [R₁]
        linarith
    refine le_antisymm (csSup_le (hP_ne.image _) fun _ ⟨p, hp, h⟩ ↦ h ▸ hub p hp) ?_
    refine le_csSup ⟨75 / 4, fun _ ⟨p, hp, h⟩ ↦ h ▸ hub p hp⟩
      ⟨15 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    dsimp only
    rw [hpair]
    dsimp only [R₁, R₂]
    norm_num
  have hRR : rrpoValue P Rcal = 75 / 4 := by
    rw [isRandomizationProof_iff] at hproof
    exact hproof.trans hDR
  have hSup1 : sSup (R₁ '' P) = 25 := by
    refine le_antisymm (csSup_le (hP_ne.image _) fun _ ⟨p, _, h⟩ ↦ ?_)
      (le_csSup ⟨25, fun _ ⟨p, _, h⟩ ↦ ?_⟩ ⟨5, ⟨le_rfl, by norm_num⟩, by dsimp [R₁]; norm_num⟩)
    · rw [← h]; dsimp only [R₁]; nlinarith [sq_nonneg (p - 5)]
    · rw [← h]; dsimp only [R₁]; nlinarith [sq_nonneg (p - 5)]
  have hSup2 : sSup (R₂ '' P) = 20 := by
    refine le_antisymm (csSup_le (hP_ne.image _) fun _ ⟨p, _, h⟩ ↦ ?_)
      (le_csSup ⟨20, fun _ ⟨p, _, h⟩ ↦ ?_⟩ ⟨10, ⟨by norm_num, le_rfl⟩, by dsimp [R₂]; norm_num⟩)
    · rw [← h]; dsimp only [R₂]; nlinarith [sq_nonneg (p - 10)]
    · rw [← h]; dsimp only [R₂]; nlinarith [sq_nonneg (p - 10)]
  have hDual : sInf ((fun R : ℝ → ℝ ↦ sSup (R '' P)) '' Rcal) = 20 := by
    rw [show Rcal = {R₁, R₂} from rfl, Set.image_pair, hSup1, hSup2, csInf_pair]
    norm_num
  exact ⟨hP_ne, hP_comp, hP_conv, hR1_conc, hR2_conc, hDR, hRR, hproof, hDual, by linarith⟩

end Example3StrongDualityFails

/-! ### Corollary 2(b) noncompact counterexample (`corollary:finite_Pcal_pDR`) -/

section Corollary2bNoncompact

private lemma exp_lower_quad_of_nonneg {u : ℝ} (hu : 0 ≤ u) :
    1 + u + u ^ 2 / 2 ≤ Real.exp u := by
  have h := Real.sum_le_exp_of_nonneg hu 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_ofNat] at h
  linarith

/-- **Noncompact counterexample to `corollary:finite_Pcal_pDR` part (b)**:
on `P = {1, 2}`, closed convex noncompact `U = [0, ∞)`, and nonnegative continuous revenue functions
`R 1 u = 1 + u * exp (-u)` and `R 2 u = 2 * exp (-u)`:
- `pDR = 1` is the unique DRPO maximizer with $Z^*_{\mathrm{DR}} = 1$;
- `u* = 0` is the unique minimizer of `R 1` on `U`;
- $Z^*_{\mathrm{RR}} = 1 = Z^*_{\mathrm{DR}}$, so the problem is randomization-proof;
- yet `R 1 0 = 1 < 2 = R 2 0`, so `pDR = 1` does not maximize `R · 0` over `P`. -/
theorem corollary2b_noncompact_counterexample :
    let P : Finset ℝ := {1, 2}
    let U : Set ℝ := Set.Ici (0 : ℝ)
    let R : ℝ → ℝ → ℝ := fun p u ↦
      if p = 1 then 1 + u * Real.exp (-u) else 2 * Real.exp (-u)
    P.Nonempty ∧ U.Nonempty ∧ Convex ℝ U ∧ IsClosed U ∧ ¬ IsCompact U ∧
      (∀ p ∈ P, ContinuousOn (R p) U) ∧
      (∀ p ∈ P, ∀ u ∈ U, 0 ≤ R p u) ∧
      (1 : ℝ) ∈ P ∧
      sInf ((fun u ↦ R 1 u) '' U) = drpoParamValue (P : Set ℝ) U R ∧
      (∀ p ∈ P, sInf ((fun u ↦ R p u) '' U) = drpoParamValue (P : Set ℝ) U R → p = 1) ∧
      drpoParamValue (P : Set ℝ) U R = 1 ∧
      (0 : ℝ) ∈ U ∧
      R 1 0 = sInf ((fun u ↦ R 1 u) '' U) ∧
      (∀ u ∈ U, u ≠ 0 → R 1 0 < R 1 u) ∧
      (∀ u ∈ U, R 1 u = sInf ((fun v ↦ R 1 v) '' U) → u = 0) ∧
      rrpoDiscreteValue P U R = 1 ∧
      IsRandomizationProof (drpoParamValue (P : Set ℝ) U R) (rrpoDiscreteValue P U R) ∧
      R 1 0 < R 2 0 ∧
      ¬ (∀ p ∈ P, R p 0 ≤ R 1 0) := by
  intro P U R
  have hP_ne : P.Nonempty := ⟨1, by simp [P]⟩
  have hU_ne : U.Nonempty := ⟨0, le_rfl⟩
  have hU_conv : Convex ℝ U := convex_Ici 0
  have hU_closed : IsClosed U := isClosed_Ici
  have hU_not_comp : ¬ IsCompact U := by
    intro hcomp
    obtain ⟨M, hM⟩ := hcomp.bddAbove
    have hle : max 0 (M + 1) ≤ M := hM (le_max_left _ _)
    linarith [le_max_right (0 : ℝ) (M + 1)]
  have hcont : ∀ p ∈ P, ContinuousOn (R p) U := fun p _ ↦ by
    dsimp only [R]
    split_ifs
    · exact (continuous_const.add
        (continuous_id.mul (Real.continuous_exp.comp continuous_neg))).continuousOn
    · exact (continuous_const.mul (Real.continuous_exp.comp continuous_neg)).continuousOn
  have hR_nonneg : ∀ p ∈ P, ∀ u ∈ U, 0 ≤ R p u := fun p _ u hu ↦ by
    dsimp only [R]
    split_ifs
    · have hexp : 0 ≤ u * Real.exp (-u) := mul_nonneg hu (Real.exp_pos (-u)).le
      linarith
    · exact mul_nonneg (by norm_num) (Real.exp_pos (-u)).le
  have hR1_0 : R 1 0 = 1 := by simp [R]
  have hR2_0 : R 2 0 = 2 := by simp [R]
  have hR1_strict : ∀ u ∈ U, u ≠ 0 → R 1 0 < R 1 u := fun u hu hne ↦ by
    have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hne)
    rw [hR1_0]
    simp only [R, ↓reduceIte]
    linarith [mul_pos hu_pos (Real.exp_pos (-u))]
  have hInf1 : sInf ((fun u ↦ R 1 u) '' U) = 1 := by
    refine le_antisymm (csInf_le ⟨1, ?_⟩ ⟨0, le_rfl, hR1_0⟩) (le_csInf (hU_ne.image _) ?_)
    · rintro _ ⟨u, hu, rfl⟩; simp only [R,
      ↓reduceIte]; linarith [mul_nonneg hu (Real.exp_pos (-u)).le]
    · rintro _ ⟨u, hu, rfl⟩; simp only [R,
      ↓reduceIte]; linarith [mul_nonneg hu (Real.exp_pos (-u)).le]
  have hR1_uniq : ∀ u ∈ U, R 1 u = sInf ((fun v ↦ R 1 v) '' U) → u = 0 := fun u hu heq ↦ by
    by_contra hne
    linarith [hR1_strict u hu hne, hR1_0]
  have hInf2 : sInf ((fun u ↦ R 2 u) '' U) = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      (le_csInf (hU_ne.image _) fun _ ⟨u, hu, h⟩ ↦ h ▸ hR_nonneg 2 (by simp [P]) u hu)
    rw [zero_add]
    let u : ℝ := 2 / ε
    have hu_pos : 0 < u := div_pos (by norm_num) hε
    have hexp : u + 1 ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    have hR2_le : R 2 u ≤ ε := by
      simp only [R, show (2 : ℝ) ≠ 1 by norm_num, ↓reduceIte, Real.exp_neg]
      have hinv : (Real.exp u)⁻¹ ≤ (u + 1)⁻¹ :=
        inv_anti₀ (by linarith) hexp
      have hmul : 2 * (u + 1)⁻¹ ≤ ε := by
        rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]
        have h2 : 2 = ε * u := by dsimp [u]; field_simp [hε.ne']
        nlinarith
      linarith
    have hbdd2 : BddBelow ((fun v ↦ R 2 v) '' U) :=
      ⟨0, fun _ ⟨v, hv, h⟩ ↦ h ▸ hR_nonneg 2 (by simp [P]) v hv⟩
    exact (csInf_le hbdd2 ⟨u, hu_pos.le, rfl⟩).trans hR2_le
  have hDR : drpoParamValue (P : Set ℝ) U R = 1 := by
    rw [drpoParamValue_def, show (P : Set ℝ) = {1, 2} by simp [P], Set.image_pair,
      hInf1, hInf2, csSup_pair]
    norm_num
  have hpDR_uniq : ∀ p ∈ P, sInf ((fun u ↦ R p u) '' U) = drpoParamValue (P : Set ℝ) U R →
    p = 1 := by
    intro p hp heq
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · rfl
    · rw [hInf2, hDR] at heq; norm_num at heq
  have hRR : rrpoDiscreteValue P U R = 1 := by
    refine le_antisymm ?_ (hDR ▸ drpoParamValue_le_rrpoDiscreteValue hP_ne U R)
    rw [rrpoDiscreteValue_def]
    obtain ⟨π₀, hπ₀⟩ := exists_simplexWeight_of_nonempty hP_ne
    refine csSup_le ⟨_, π₀, hπ₀, rfl⟩ fun _ ⟨π, hπ, h⟩ ↦ h ▸ le_of_forall_pos_le_add fun ε hε ↦ ?_
    let u : ℝ := 2 / ε
    have hu_pos : 0 < u := div_pos (by norm_num) hε
    have hexp_ge : 1 + u + u ^ 2 / 2 ≤ Real.exp u := exp_lower_quad_of_nonneg hu_pos.le
    have hu_exp_le : u * Real.exp (-u) ≤ 2 / u := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos u) hu_pos]
      have hsq : u ^ 2 / 2 ≤ Real.exp u := by linarith
      nlinarith
    have h2_exp_le : 2 * Real.exp (-u) ≤ 2 / u := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos u) hu_pos]
      have hu_le : u ≤ Real.exp u := by linarith [sq_nonneg u]
      nlinarith
    have hbdd_π : BddBelow ((fun v ↦ ∑ p ∈ P, R p v * π p) '' U) :=
      ⟨0, fun _ ⟨v, hv, h'⟩ ↦ h' ▸ Finset.sum_nonneg fun p hp ↦
        mul_nonneg (hR_nonneg p hp v hv) (hπ.1 p hp)⟩
    have hle_u : sInf ((fun v ↦ ∑ p ∈ P, R p v * π p) '' U) ≤ ∑ p ∈ P, R p u * π p :=
      csInf_le hbdd_π ⟨u, hu_pos.le, rfl⟩
    have hπ1_nn : 0 ≤ π 1 := hπ.1 1 (by simp [P])
    have hπ2_nn : 0 ≤ π 2 := hπ.1 2 (by simp [P])
    have hsumπ : π 1 + π 2 = 1 := by
      simpa [P, Finset.sum_pair (by norm_num : (1 : ℝ) ≠ 2)] using hπ.2
    have h2u_eq : 2 / u = ε := by dsimp [u]; field_simp [hε.ne']
    have hsum_eval : ∑ p ∈ P, R p u * π p =
        (1 + u * Real.exp (-u)) * π 1 + (2 * Real.exp (-u)) * π 2 := by
      rw [Finset.sum_pair (by norm_num : (1 : ℝ) ≠ 2)]
      simp [R]
    have hbound : ∑ p ∈ P, R p u * π p ≤ 1 + ε := by
      rw [hsum_eval]
      calc
        (1 + u * Real.exp (-u)) * π 1 + (2 * Real.exp (-u)) * π 2
          ≤ (1 + 2 / u) * π 1 + (2 / u) * π 2 := by
              nlinarith [mul_le_mul_of_nonneg_right hu_exp_le hπ1_nn,
                mul_le_mul_of_nonneg_right h2_exp_le hπ2_nn]
        _ = π 1 + (2 / u) * (π 1 + π 2) := by ring
        _ = π 1 + ε := by rw [hsumπ, h2u_eq, mul_one]
        _ ≤ 1 + ε := by linarith
    exact hle_u.trans hbound
  have hproof : IsRandomizationProof (drpoParamValue (P : Set ℝ) U R) (rrpoDiscreteValue P U R)
    := by
    rw [isRandomizationProof_iff, hDR, hRR]
  have hnot_max : ¬ (∀ p ∈ P, R p 0 ≤ R 1 0) := fun hall ↦ by
    have hle := hall 2 (by simp [P])
    linarith [hR1_0, hR2_0]
  exact ⟨hP_ne, hU_ne, hU_conv, hU_closed, hU_not_comp, hcont, hR_nonneg, by simp [P],
    hInf1.trans hDR.symm, hpDR_uniq, hDR, le_rfl, hR1_0.trans hInf1.symm, hR1_strict,
    hR1_uniq, hRR, hproof, by linarith [hR1_0, hR2_0], hnot_max⟩

/-- **Refutation of unguarded `corollary:finite_Pcal_pDR` part (b) without compactness**:
even when `U` is a nonempty closed convex subset of a real topological vector space, every slice
`R p` is continuous and nonnegative on `U`, `pDR` is the unique DRPO maximizer, `uStar` is the
unique worst-case minimizer of `R pDR` on `U`, and the problem is randomization-proof, `pDR` can
fail to maximize `R · uStar` over `P` when `U` is not compact. -/
theorem not_corollary2b_of_noncompact :
    ¬ (∀ (E Θ : Type) [TopologicalSpace Θ] [T2Space Θ] [AddCommGroup Θ] [Module ℝ Θ]
        [IsTopologicalAddGroup Θ] [ContinuousSMul ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
        (P : Finset E) (U : Set Θ) (R : E → Θ → ℝ) (pDR : E) (uStar : Θ),
        P.Nonempty → U.Nonempty → Convex ℝ U → IsClosed U →
        (∀ p ∈ P, ContinuousOn (R p) U) →
        (∀ p ∈ P, ∀ u ∈ U, 0 ≤ R p u) →
        pDR ∈ P →
        sInf ((fun u ↦ R pDR u) '' U) = drpoParamValue (P : Set E) U R →
        (∀ p ∈ P, sInf ((fun u ↦ R p u) '' U) = drpoParamValue (P : Set E) U R → p = pDR) →
        uStar ∈ U →
        R pDR uStar = sInf ((fun u ↦ R pDR u) '' U) →
        (∀ u ∈ U, R pDR u = sInf ((fun v ↦ R pDR v) '' U) → u = uStar) →
        IsRandomizationProof (drpoParamValue (P : Set E) U R) (rrpoDiscreteValue P U R) →
        ∀ p ∈ P, R p uStar ≤ R pDR uStar) := by
  intro hall
  obtain ⟨hP, hU, hUc, hUcl, -, hcont, hRnn, hp1, hDRopt, hpuniq, -, hu0, hmin, -, huuniq, -,
    hproof, -, hnot⟩ := corollary2b_noncompact_counterexample
  exact hnot (hall ℝ ℝ _ _ _ 1 0 hP hU hUc hUcl hcont hRnn hp1 hDRopt hpuniq hu0 hmin huuniq hproof)

end Corollary2bNoncompact

/-! ### Section EC.2.5 distinct-values examples (DR, RR, dual) -/

section DistinctValuesExamples

/-- **Section EC.2.5 Example A (`U = {0, 1}`, lines 2091–2103)**:
with `P = {5, 10}`, `U = {0, 1}`, and $R(p, u) = u \cdot p(10 - p) + (1 - u) \cdot p(4 - 0.2 p)$,
all three objective values are strictly distinct:
$Z^*_{\mathrm{DR}} = 15 < Z^*_{\mathrm{RR}} = 50/3 < \min_{u \in U} \max_{p \in P} R(p, u) = 20$. -/
theorem distinct_values_discreteU_example :
    let P : Finset ℝ := {5, 10}
    let U : Set ℝ := (({0, 1} : Finset ℝ) : Set ℝ)
    let R : ℝ → ℝ → ℝ := fun p u ↦ u * (p * (10 - p)) + (1 - u) * (p * (4 - 0.2 * p))
    P.Nonempty ∧ U.Nonempty ∧ U.Finite ∧
      (∀ p ∈ P, ∀ u ∈ U, 0 ≤ R p u) ∧
      drpoParamValue (P : Set ℝ) U R = 15 ∧
      rrpoDiscreteValue P U R = 50 / 3 ∧
      minimaxParamValue P U R = 20 ∧
      sInf ((fun u ↦ sSup ((fun p ↦ R p u) '' (P : Set ℝ))) '' U) = 20 ∧
      drpoParamValue (P : Set ℝ) U R < rrpoDiscreteValue P U R ∧
      rrpoDiscreteValue P U R < minimaxParamValue P U R := by
  intro P U R
  have hP_ne : P.Nonempty := ⟨5, by simp [P]⟩
  have hU_ne : U.Nonempty := ⟨0, by simp [U]⟩
  have hU_fin : U.Finite := Finset.finite_toSet {0, 1}
  have hR5 : ∀ u : ℝ, R 5 u = 10 * u + 15 := fun u ↦ by dsimp [R]; ring
  have hR10 : ∀ u : ℝ, R 10 u = 20 - 20 * u := fun u ↦ by dsimp [R]; ring
  have hR_nonneg : ∀ p ∈ P, ∀ u ∈ U, 0 ≤ R p u := fun p hp u hu ↦ by
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
    simp only [U, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu
    rcases hp with rfl | rfl <;> rcases hu with rfl | rfl <;> norm_num [R]
  have hInf5 : sInf ((fun u ↦ R 5 u) '' U) = 15 := by
    rw [show U = {0, 1} by simp [U], Set.image_pair, hR5, hR5, csInf_pair]
    norm_num
  have hInf10 : sInf ((fun u ↦ R 10 u) '' U) = 0 := by
    rw [show U = {0, 1} by simp [U], Set.image_pair, hR10, hR10, csInf_pair]
    norm_num
  have hDR : drpoParamValue (P : Set ℝ) U R = 15 := by
    rw [drpoParamValue_def, show (P : Set ℝ) = {5, 10} by simp [P], Set.image_pair,
      hInf5, hInf10, csSup_pair]
    norm_num
  have hRR : rrpoDiscreteValue P U R = 50 / 3 := by
    have hBdd := bddAbove_rrpoDiscreteValue P U R
    rw [rrpoDiscreteValue_def]
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨_, example2OptWeight, ?_, rfl⟩ fun _ ⟨π, hπ, h⟩ ↦ h ▸ ?_
      · refine ⟨fun p _ ↦ by rw [example2OptWeight_def]; split_ifs <;> positivity, ?_⟩
        rw [Finset.sum_pair (by norm_num : (5 : ℝ) ≠ 10), example2OptWeight_def,
          example2OptWeight_def]
        norm_num
      · have hbddπ := (hU_fin.image (fun u ↦ ∑ p ∈ P, R p u * π p)).bddBelow
        have hle0 := csInf_le hbddπ ⟨0, by simp [U], rfl⟩
        have hle1 := csInf_le hbddπ ⟨1, by simp [U], rfl⟩
        have hsum0 : ∑ p ∈ P, R p 0 * π p = 15 * π 5 + 20 * π 10 := by
          rw [Finset.sum_pair (by norm_num : (5 : ℝ) ≠ 10), hR5, hR10]; ring
        have hsum1 : ∑ p ∈ P, R p 1 * π p = 25 * π 5 := by
          rw [Finset.sum_pair (by norm_num : (5 : ℝ) ≠ 10), hR5, hR10]; ring
        have hsumπ : π 5 + π 10 = 1 := by
          simpa [P, Finset.sum_pair (by norm_num : (5 : ℝ) ≠ 10)] using hπ.2
        dsimp only at hle0 hle1; linarith
    · have hopt : P.IsSimplexWeightOn example2OptWeight := by
        refine ⟨fun p _ ↦ by rw [example2OptWeight_def]; split_ifs <;> positivity, ?_⟩
        rw [Finset.sum_pair (by norm_num : (5 : ℝ) ≠ 10), example2OptWeight_def,
          example2OptWeight_def]
        norm_num
      refine le_trans ?_ (le_csSup hBdd ⟨example2OptWeight, hopt, rfl⟩)
      have hsum_eq : ∀ u : ℝ, ∑ p ∈ P, R p u * example2OptWeight p = 50 / 3 := fun u ↦ by
        rw [Finset.sum_pair (by norm_num : (5 : ℝ) ≠ 10), hR5, hR10, example2OptWeight_def,
          example2OptWeight_def]
        norm_num; ring
      have himg : ((fun u ↦ ∑ p ∈ P, R p u * example2OptWeight p) '' U) = {50 / 3} := by
        ext y; simp only [Set.mem_image, Set.mem_singleton_iff, hsum_eq]
        exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨0, by simp [U], h.symm⟩⟩
      dsimp only
      rw [himg, csInf_singleton]
  have hMM : minimaxParamValue P U R = 20 := by
    rw [minimaxParamValue_def, show (P : Set ℝ) = {5, 10} by simp [P],
      show U = {0, 1} by simp [U], Set.image_pair]
    rw [Set.image_pair, Set.image_pair, hR5, hR10, hR5, hR10, csSup_pair, csSup_pair, csInf_pair]
    norm_num
  have hDual : sInf ((fun u ↦ sSup ((fun p ↦ R p u) '' (P : Set ℝ))) '' U) = 20 :=
    minimaxParamValue_def P U R ▸ hMM
  exact ⟨hP_ne, hU_ne, hU_fin, hR_nonneg, hDR, hRR, hMM, hDual, by linarith, by linarith⟩

/-- **Section EC.2.5 Example B (`U = [0, 1]`, lines 2107–2115)**:
replacing `U = {0, 1}` with its convex hull `U = [0, 1]` preserves
$Z^*_{\mathrm{DR}} = 15$ and $Z^*_{\mathrm{RR}} = 50/3$ while reducing the minimax dual objective
from `20` to `50/3`, matching `rrpoDiscreteValue_eq_inf_sup_of_convexOn_of_bddBelow`. -/
theorem distinct_values_convexU_example :
    let P : Finset ℝ := {5, 10}
    let U : Set ℝ := Set.Icc (0 : ℝ) 1
    let R : ℝ → ℝ → ℝ := fun p u ↦ u * (p * (10 - p)) + (1 - u) * (p * (4 - 0.2 * p))
    P.Nonempty ∧ U.Nonempty ∧ IsCompact U ∧ Convex ℝ U ∧
      (∀ p ∈ P, ConvexOn ℝ U (R p)) ∧
      (∀ p ∈ P, ∀ u ∈ U, 0 ≤ R p u) ∧
      drpoParamValue (P : Set ℝ) U R = 15 ∧
      rrpoDiscreteValue P U R = 50 / 3 ∧
      minimaxParamValue P U R = 50 / 3 ∧
      sInf ((fun u ↦ sSup ((fun p ↦ R p u) '' (P : Set ℝ))) '' U) = 50 / 3 ∧
      drpoParamValue (P : Set ℝ) U R < rrpoDiscreteValue P U R ∧
      rrpoDiscreteValue P U R = minimaxParamValue P U R := by
  intro P U R
  have hP_ne : P.Nonempty := ⟨5, by simp [P]⟩
  have hU_ne : U.Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
  have hU_comp : IsCompact U := isCompact_Icc
  have hU_conv : Convex ℝ U := convex_Icc 0 1
  have hR5 : ∀ u : ℝ, R 5 u = 10 * u + 15 := fun u ↦ by dsimp [R]; ring
  have hR10 : ∀ u : ℝ, R 10 u = 20 - 20 * u := fun u ↦ by dsimp [R]; ring
  have hR_conv : ∀ p ∈ P, ConvexOn ℝ U (R p) := fun p hp ↦ by
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · have hf : R 5 = fun u ↦ 10 * u + 15 := funext hR5
      rw [hf]
      exact ((convexOn_id hU_conv).smul (by norm_num)).add (convexOn_const 15 hU_conv)
    · have hf : R 10 = fun u ↦ 20 - 20 * u := funext hR10
      rw [hf]
      exact (convexOn_const 20 hU_conv).sub ((concaveOn_id hU_conv).smul (by norm_num))
  have hR_nonneg : ∀ p ∈ P, ∀ u ∈ U, 0 ≤ R p u := fun p hp u hu ↦ by
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · rw [hR5]; linarith [hu.1]
    · rw [hR10]; linarith [hu.2]
  have hInf5 : sInf ((fun u ↦ R 5 u) '' U) = 15 := by
    refine le_antisymm (csInf_le ⟨15, ?_⟩ ⟨0, ⟨le_rfl, zero_le_one⟩,
      by dsimp only; rw [hR5]; norm_num⟩)
      (le_csInf (hU_ne.image _) ?_)
    · rintro _ ⟨u, hu, rfl⟩; dsimp only; rw [hR5]; linarith [hu.1]
    · rintro _ ⟨u, hu, rfl⟩; dsimp only; rw [hR5]; linarith [hu.1]
  have hInf10 : sInf ((fun u ↦ R 10 u) '' U) = 0 := by
    refine le_antisymm (csInf_le ⟨0, ?_⟩ ⟨1, ⟨zero_le_one, le_rfl⟩,
      by dsimp only; rw [hR10]; norm_num⟩)
      (le_csInf (hU_ne.image _) ?_)
    · rintro _ ⟨u, hu, rfl⟩; dsimp only; rw [hR10]; linarith [hu.2]
    · rintro _ ⟨u, hu, rfl⟩; dsimp only; rw [hR10]; linarith [hu.2]
  have hDR : drpoParamValue (P : Set ℝ) U R = 15 := by
    rw [drpoParamValue_def, show (P : Set ℝ) = {5, 10} by simp [P], Set.image_pair,
      hInf5, hInf10, csSup_pair]
    norm_num
  have hRR : rrpoDiscreteValue P U R = 50 / 3 := by
    have hBdd := bddAbove_rrpoDiscreteValue P U R
    rw [rrpoDiscreteValue_def]
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨_, example2OptWeight, ?_, rfl⟩ fun _ ⟨π, hπ, h⟩ ↦ h ▸ ?_
      · refine ⟨fun p _ ↦ by rw [example2OptWeight_def]; split_ifs <;> positivity, ?_⟩
        rw [Finset.sum_pair (by norm_num : (5 : ℝ) ≠ 10), example2OptWeight_def,
          example2OptWeight_def]
        norm_num
      · have hbddπ : BddBelow ((fun u ↦ ∑ p ∈ P, R p u * π p) '' U) :=
          ⟨0, fun _ ⟨u, hu, h'⟩ ↦ h' ▸ Finset.sum_nonneg fun p hp ↦
            mul_nonneg (hR_nonneg p hp u hu) (hπ.1 p hp)⟩
        have hle0 := csInf_le hbddπ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
        have hle1 := csInf_le hbddπ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
        have hsum0 : ∑ p ∈ P, R p 0 * π p = 15 * π 5 + 20 * π 10 := by
          rw [Finset.sum_pair (by norm_num : (5 : ℝ) ≠ 10), hR5, hR10]; ring
        have hsum1 : ∑ p ∈ P, R p 1 * π p = 25 * π 5 := by
          rw [Finset.sum_pair (by norm_num : (5 : ℝ) ≠ 10), hR5, hR10]; ring
        have hsumπ : π 5 + π 10 = 1 := by
          simpa [P, Finset.sum_pair (by norm_num : (5 : ℝ) ≠ 10)] using hπ.2
        dsimp only at hle0 hle1; linarith
    · have hopt : P.IsSimplexWeightOn example2OptWeight := by
        refine ⟨fun p _ ↦ by rw [example2OptWeight_def]; split_ifs <;> positivity, ?_⟩
        rw [Finset.sum_pair (by norm_num : (5 : ℝ) ≠ 10), example2OptWeight_def,
          example2OptWeight_def]
        norm_num
      refine le_trans ?_ (le_csSup hBdd ⟨example2OptWeight, hopt, rfl⟩)
      have hsum_eq : ∀ u : ℝ, ∑ p ∈ P, R p u * example2OptWeight p = 50 / 3 := fun u ↦ by
        rw [Finset.sum_pair (by norm_num : (5 : ℝ) ≠ 10), hR5, hR10, example2OptWeight_def,
          example2OptWeight_def]
        norm_num; ring
      have himg : ((fun u ↦ ∑ p ∈ P, R p u * example2OptWeight p) '' U) = {50 / 3} := by
        ext y; simp only [Set.mem_image, Set.mem_singleton_iff, hsum_eq]
        exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨0, ⟨le_rfl, zero_le_one⟩, h.symm⟩⟩
      dsimp only
      rw [himg, csInf_singleton]
  have hDual : sInf ((fun u ↦ sSup ((fun p ↦ R p u) '' (P : Set ℝ))) '' U) = 50 / 3 := by
    have heq := rrpoDiscreteValue_eq_inf_sup_of_convexOn_nonneg
      hP_ne hU_ne hU_conv hR_nonneg hR_conv
    exact heq.symm.trans hRR
  have hMM : minimaxParamValue P U R = 50 / 3 :=
    (minimaxParamValue_def P U R).trans hDual
  exact ⟨hP_ne, hU_ne, hU_comp, hU_conv, hR_conv, hR_nonneg, hDR, hRR, hMM, hDual,
    by linarith, hRR.trans hMM.symm⟩

end DistinctValuesExamples

end Papers.arxiv_2306_09659
