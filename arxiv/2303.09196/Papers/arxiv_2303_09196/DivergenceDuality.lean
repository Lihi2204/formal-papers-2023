module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Coppens, Panagiotis Patrinos,
   "Ordered Risk Minimization: Learning More from Less Data", arXiv:2303.09196,
   https://arxiv.org/abs/2303.09196. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09196.DivergenceAmbiguity

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Data.EReal.BigOperators

/-!
# Adjoint $\phi$-Divergence and Fenchel–Moreau Strong Duality

Adjoint $\phi$-divergence functional `phiDivAdj`, weak duality `weak_duality_phiDiv_le`,
Fenchel–Moreau strong duality and primal attainment `primal_phiDiv_inf_eq_phiDivAdj`,
nonnegativity `phiDivAdj_nonneg`, and the exact Minkowski-sum characterization
`mem_phiDivergenceAmbiguity_add_majorizationCone_iff`.

## Source correspondence

- `content/statistics.tex`, Section `\label{sec:calibration}`, `\label{prop:divergence-bound-pre}`
  and `\label{eq:div-adj}` (lines 215–244): `phiDivAdj`, `weak_duality_phiDiv_le`,
  `primal_phiDiv_inf_eq_phiDivAdj`, `phiDivAdj_nonneg`,
  `mem_phiDivergenceAmbiguity_add_majorizationCone_iff`.

## Proof note

In the proof of `\label{prop:divergence-bound-pre}` (`content/statistics.tex`, lines 238–243),
the primal inf-sup over $\mu \in \mathbb{R}_+^n$ and $\lambda \in \mathbb{R}_\uparrow^n$ equals
the dual sup-inf (`phiDivAdj`) by Fenchel–Moreau strong duality under convexity and lower
semicontinuity of $\phi$ on $[0, \infty)$ (`primal_phiDiv_inf_eq_phiDivAdj`), whereas weak
duality alone yields the reverse inequality (`weak_duality_phiDiv_le`).
-/

@[expose] public section

noncomputable section

open Filter Finset Function MeasureTheory Real Set Topology
open scoped ENNReal Pointwise

namespace Papers.arxiv_2303_09196

/-! ### Adjoint divergence and Fenchel–Moreau strong duality -/

section AdjointAndStrongDuality

/-- The adjoint divergence functional `I_φ^⋄(ν)` (`eq:div-adj`):
$I_\phi^\diamond(\nu) = \sup_{\lambda \in \mathbb{R}^n_{\uparrow}}
\sum_{i=1}^n \left(\nu_i \lambda_i - \frac{1}{n}\phi^*(\lambda_i)\right)$. -/
def phiDivAdj {n : ℕ} (φ : ℝ → ℝ) (ν : Fin n → ℝ) : EReal :=
  ⨆ lam ∈ monotoneCone n,
    ∑ i : Fin n,
      (((ν i * lam i : ℝ) : EReal) - (((n : ℝ)⁻¹ : ℝ) : EReal) * phiDivConjugate φ (lam i))

/-- Definitional unfolding of `phiDivAdj`. -/
lemma phiDivAdj_def {n : ℕ} (φ : ℝ → ℝ) (ν : Fin n → ℝ) :
    phiDivAdj φ ν = ⨆ lam ∈ monotoneCone n,
      ∑ i : Fin n, (((ν i * lam i : ℝ) : EReal) -
        (((n : ℝ)⁻¹ : ℝ) : EReal) * phiDivConjugate φ (lam i)) := rfl

private lemma ereal_sum_eq_bot {ι : Type*} (s : Finset ι) (f : ι → EReal) :
    (∑ i ∈ s, f i = ⊥) ↔ ∃ i ∈ s, f i = ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, EReal.add_eq_bot_iff, ih]
    simp

private lemma ereal_sum_eq_top {ι : Type*} (s : Finset ι) (f : ι → EReal)
    (hf : ∀ i ∈ s, f i ≠ ⊥) : (∑ i ∈ s, f i = ⊤) ↔ ∃ i ∈ s, f i = ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, EReal.add_eq_top_iff]
    have hs_nb : ∀ i ∈ s, f i ≠ ⊥ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_nb : ∑ i ∈ s, f i ≠ ⊥ := fun h ↦ by
      obtain ⟨i, hi, hbot⟩ := (ereal_sum_eq_bot s f).mp h
      exact hs_nb i hi hbot
    constructor
    · rintro (⟨hfa, _⟩ | ⟨_, hsum⟩)
      · exact ⟨a, Finset.mem_insert_self a s, hfa⟩
      · obtain ⟨i, hi, hfi⟩ := (ih hs_nb).mp hsum
        exact ⟨i, Finset.mem_insert_of_mem hi, hfi⟩
    · rintro ⟨i, hi, hfi⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact Or.inl ⟨hfi, hsum_nb⟩
      · exact Or.inr ⟨hf a (Finset.mem_insert_self a s), (ih hs_nb).mpr ⟨i, his, hfi⟩⟩

private lemma ereal_le_of_forall_pos_le_add {a b : EReal}
    (h : ∀ ε : ℝ, 0 < ε → b ≠ ⊤ → a ≤ b + (ε : EReal)) : a ≤ b := by
  refine EReal.le_of_forall_lt_iff_le.mp fun z hz ↦ ?_
  induction b with
  | bot =>
    have hbot : a ≤ ⊥ := by simpa using h 1 one_pos (by simp)
    exact hbot.trans (EReal.bot_lt_coe z).le
  | top => exact absurd hz not_top_lt
  | coe r =>
    have hr : r < z := EReal.coe_lt_coe_iff.mp hz
    refine (h (z - r) (sub_pos.mpr hr) (EReal.coe_ne_top r)).trans_eq ?_
    rw [← EReal.coe_add, add_sub_cancel]

private lemma ereal_coe_add_iSup {ι : Sort*} (c : ℝ) (f : ι → EReal) :
    (c : EReal) + ⨆ i, f i = ⨆ i, ((c : EReal) + f i) := by
  refine le_antisymm ?_ (iSup_le fun i ↦ add_le_add le_rfl (le_iSup f i))
  rw [add_comm]
  refine EReal.add_le_of_le_sub (iSup_le fun i ↦ ?_)
  rw [EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot c)) (.inl (EReal.coe_ne_top c)), add_comm]
  exact le_iSup (fun j ↦ (c : EReal) + f j) i

private lemma ereal_sub_iInf {ι : Sort*} (r : ℝ) (f : ι → EReal) :
    (r : EReal) - ⨅ i, f i = ⨆ i, ((r : EReal) - f i) := by
  refine le_antisymm ?_ (iSup_le fun i ↦ EReal.sub_le_sub le_rfl (iInf_le f i))
  rw [EReal.coe_sub_le_comm]
  exact le_iInf fun i ↦ EReal.coe_sub_le_comm.mp (le_iSup (fun j ↦ (r : EReal) - f j) i)

private lemma iSup_majorizationCone_dotProduct {m : ℕ} (lam : Fin (m + 1) → ℝ) :
    (⨆ s ∈ majorizationCone (m + 1), ((s ⬝ᵥ lam : ℝ) : EReal)) =
      by classical
         exact if lam ∈ monotoneCone (m + 1) then (0 : EReal) else ⊤ := by
  classical
  by_cases hlam : lam ∈ monotoneCone (m + 1)
  · rw [ite_eq_left hlam]
    apply le_antisymm
    · refine iSup₂_le fun s hs ↦ EReal.coe_le_coe_iff.mpr ?_
      have hs_pol : s ∈ polarCone (monotoneCone (m + 1)) := by
        rwa [polarCone_monotoneCone_eq_majorizationCone]
      rw [dotProduct_comm]
      exact mem_polarCone_iff.mp hs_pol lam hlam
    · refine le_iSup₂_of_le (0 : Fin (m + 1) → ℝ) (zero_mem_majorizationCone (m + 1)) ?_
      simp
  · rw [ite_eq_right hlam]
    rw [mem_monotoneCone_iff, Fin.monotone_iff_le_succ] at hlam
    push Not at hlam
    obtain ⟨k, hk⟩ := hlam
    let v : Fin (m + 1) → ℝ := Pi.single k.castSucc 1 - Pi.single k.succ 1
    have hv_mem : v ∈ majorizationCone (m + 1) := by
      rw [mem_majorizationCone_succ_iff]
      have hne : k.succ ≠ k.castSucc := Fin.castSucc_lt_succ.ne'
      refine ⟨fun j ↦ ?_, ?_⟩
      · simp only [v, Pi.sub_apply, Finset.sum_sub_distrib, Pi.single_apply,
          Finset.sum_ite_eq', Finset.mem_Iic]
        by_cases hj : k ≤ j
        · have h1 : k.castSucc ≤ j.castSucc := hj
          by_cases h2 : k.succ ≤ j.castSucc <;> simp [h1, h2]
        · have hj' : j.1 < k.1 := Fin.not_le.mp hj
          have h1 : ¬ k.castSucc ≤ j.castSucc := fun h ↦ by
            have : k.1 ≤ j.1 := h; omega
          have h2 : ¬ k.succ ≤ j.castSucc := fun h ↦ by
            have : k.1 + 1 ≤ j.1 := h; omega
          simp [h1, h2]
      · simp [v]
    have hv_pos : 0 < v ⬝ᵥ lam := by
      simp only [v, sub_dotProduct, single_dotProduct, one_mul]
      linarith
    refine eq_top_iff.mpr (EReal.ge_of_forall_gt_iff_ge.mp fun r _ ↦ ?_)
    let c : ℝ := max 0 ((r + 1) / (v ⬝ᵥ lam))
    have hc : 0 ≤ c := le_max_left _ _
    have hcmem : c • v ∈ majorizationCone (m + 1) := smul_mem_majorizationCone hv_mem hc
    have hr_lt : r < (c • v) ⬝ᵥ lam := by
      rw [smul_dotProduct, smul_eq_mul]
      have hm := (div_le_iff₀ hv_pos).mp (le_max_right 0 ((r + 1) / (v ⬝ᵥ lam)))
      linarith
    exact (EReal.coe_lt_coe_iff.mpr hr_lt).le.trans (le_iSup₂_of_le (c • v) hcmem le_rfl)

private lemma ereal_sub_sum_ne_bot {ι : Type*} [Fintype ι] (a : ι → ℝ) {b : ι → EReal}
    (hb : ∀ i, b i ≠ ⊥) :
    (((∑ i, a i : ℝ) : EReal) - ∑ i, b i) = ∑ i : ι, ((a i : EReal) - b i) := by
  by_cases htop : ∃ i, b i = ⊤
  · obtain ⟨i₀, hi₀⟩ := htop
    have hsum_top : ∑ i, b i = ⊤ :=
      (ereal_sum_eq_top Finset.univ b (fun i _ ↦ hb i)).mpr ⟨i₀, Finset.mem_univ i₀, hi₀⟩
    rw [hsum_top, EReal.sub_top]
    symm
    exact (ereal_sum_eq_bot Finset.univ _).mpr ⟨i₀, Finset.mem_univ i₀, by simp [hi₀]⟩
  · push Not at htop
    have hcoe : ∀ i, (b i) = ((b i).toReal : EReal) := fun i ↦
      (EReal.coe_toReal (htop i) (hb i)).symm
    have hsum_coe : ∑ i, b i = ((∑ i, (b i).toReal : ℝ) : EReal) := by
      conv_lhs => arg 2; ext i; rw [hcoe i]
      rw [← EReal.coe_finsetSum]
    have hsub_coe : ∀ i, (a i : EReal) - b i = ((a i - (b i).toReal : ℝ) : EReal) := fun i ↦ by
      calc (a i : EReal) - b i = (a i : EReal) - ((b i).toReal : EReal) := by rw [← hcoe i]
        _ = ((a i - (b i).toReal : ℝ) : EReal) := (EReal.coe_sub _ _).symm
    rw [hsum_coe, ← EReal.coe_sub]
    conv_rhs => arg 2; ext i; rw [hsub_coe i]
    rw [← EReal.coe_finsetSum, EReal.coe_eq_coe_iff, Finset.sum_sub_distrib]

private lemma iSup_nonneg_sum_div_eq_sum_phiDivConjugate {m : ℕ} (φ : ℝ → ℝ)
    (lam : Fin (m + 1) → ℝ) :
    (⨆ μ ∈ {μ : Fin (m + 1) → ℝ | ∀ i, 0 ≤ μ i},
        ((μ ⬝ᵥ lam - centeredPhiDiv φ μ : ℝ) : EReal)) =
      ∑ i : Fin (m + 1), (((m + 1 : ℝ)⁻¹ : ℝ) : EReal) * phiDivConjugate φ (lam i) := by
  let n : ℝ := (m + 1 : ℝ)
  have hn_pos : 0 < n := Nat.cast_add_one_pos m
  have hn_ne : n ≠ 0 := hn_pos.ne'
  have hterm_eq : ∀ (μ : Fin (m + 1) → ℝ),
      μ ⬝ᵥ lam - centeredPhiDiv φ μ =
        ∑ i : Fin (m + 1), n⁻¹ * ((n * μ i) * lam i - φ (n * μ i)) := fun μ ↦ by
    rw [dotProduct, centeredPhiDiv_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change μ i * lam i - φ (((m + 1 : ℕ) : ℝ) * μ i) / ((m + 1 : ℕ) : ℝ) =
      n⁻¹ * (n * μ i * lam i - φ (n * μ i))
    have hnat : ((m + 1 : ℕ) : ℝ) = n := by push_cast; rfl
    rw [hnat, div_eq_inv_mul]
    field_simp [hn_ne]
  have hnbot : ∀ i, (((n⁻¹ : ℝ) : EReal) * phiDivConjugate φ (lam i)) ≠ ⊥ := fun i ↦ by
    have hge : ((n⁻¹ * (1 * lam i - φ 1) : ℝ) : EReal) ≤
        ((n⁻¹ : ℝ) : EReal) * phiDivConjugate φ (lam i) := by
      rw [EReal.coe_mul]
      exact mul_le_mul_of_nonneg_left (coe_sub_le_phiDivConjugate φ zero_le_one (lam i))
        (EReal.coe_nonneg.mpr (inv_nonneg.mpr hn_pos.le))
    exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hge
  apply le_antisymm
  · refine iSup₂_le fun μ hμ ↦ ?_
    rw [hterm_eq μ, EReal.coe_finsetSum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [EReal.coe_mul]
    exact mul_le_mul_of_nonneg_left
      (coe_sub_le_phiDivConjugate φ (mul_nonneg hn_pos.le (hμ i)) (lam i))
      (EReal.coe_nonneg.mpr (inv_nonneg.mpr hn_pos.le))
  · by_cases htop : ∃ i, phiDivConjugate φ (lam i) = ⊤
    · obtain ⟨i₀, hi₀⟩ := htop
      have hrhs_top :
          (∑ i : Fin (m + 1), (((m + 1 : ℝ)⁻¹ : ℝ) : EReal) * phiDivConjugate φ (lam i)) = ⊤ :=
        (ereal_sum_eq_top Finset.univ _ (fun i _ ↦ hnbot i)).mpr
          ⟨i₀, Finset.mem_univ i₀, by
            rw [hi₀, EReal.coe_mul_top_of_pos (inv_pos.mpr hn_pos)]⟩
      rw [hrhs_top]
      refine EReal.ge_of_forall_gt_iff_ge.mp fun r _ ↦ ?_
      let rest : ℝ := ∑ i ∈ Finset.univ.erase i₀, n⁻¹ * (-φ 0)
      let target : ℝ := n * (r + 1 - rest)
      have hlt_conj : (target : EReal) < phiDivConjugate φ (lam i₀) := by
        rw [hi₀]; exact EReal.coe_lt_top target
      rw [phiDivConjugate_def] at hlt_conj
      obtain ⟨t₀, ht₀_sup⟩ := lt_iSup_iff.mp hlt_conj
      obtain ⟨ht₀, ht₀_gt⟩ := lt_iSup_iff.mp ht₀_sup
      let μ : Fin (m + 1) → ℝ := Function.update (fun _ ↦ 0) i₀ (n⁻¹ * t₀)
      have hμ_nn : ∀ i, 0 ≤ μ i := fun i ↦ by
        by_cases hi : i = i₀
        · subst hi; simp [μ, mul_nonneg (inv_nonneg.mpr hn_pos.le) ht₀]
        · simp [μ, hi]
      have hlt_val : r < μ ⬝ᵥ lam - centeredPhiDiv φ μ := by
        rw [hterm_eq μ, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        have hi₀_eq : n⁻¹ * (n * μ i₀ * lam i₀ - φ (n * μ i₀)) =
            n⁻¹ * (t₀ * lam i₀ - φ t₀) := by
          simp [μ, mul_inv_cancel_left₀ hn_ne]
        have hrest_eq : ∑ i ∈ Finset.univ.erase i₀, n⁻¹ * (n * μ i * lam i - φ (n * μ i)) =
            rest := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          simp [μ, Finset.ne_of_mem_erase hi]
        rw [hi₀_eq, hrest_eq]
        have ht₀_real := EReal.coe_lt_coe_iff.mp ht₀_gt
        have hmul := mul_lt_mul_of_pos_left ht₀_real (inv_pos.mpr hn_pos)
        have hmul_target : n⁻¹ * target = r + 1 - rest := by
          dsimp [target]; rw [inv_mul_cancel_left₀ hn_ne]
        linarith
      exact (EReal.coe_lt_coe_iff.mpr hlt_val).le.trans (le_iSup₂_of_le μ hμ_nn le_rfl)
    · push Not at htop
      refine ereal_le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      have hchoose : ∀ i : Fin (m + 1), ∃ t : ℝ, 0 ≤ t ∧
          (phiDivConjugate φ (lam i)).toReal - ε < t * lam i - φ t := fun i ↦ by
        have hlt_real :
            (phiDivConjugate φ (lam i)).toReal - ε < (phiDivConjugate φ (lam i)).toReal :=
          sub_lt_self _ hε
        have hlt : (((phiDivConjugate φ (lam i)).toReal - ε : ℝ) : EReal) <
            phiDivConjugate φ (lam i) :=
          (EReal.coe_lt_coe_iff.mpr hlt_real).trans_eq
            (EReal.coe_toReal (htop i) (phiDivConjugate_ne_bot φ (lam i)))
        rw [phiDivConjugate_def] at hlt
        obtain ⟨t, ht_sup⟩ := lt_iSup_iff.mp hlt
        obtain ⟨ht, ht_gt⟩ := lt_iSup_iff.mp ht_sup
        exact ⟨t, ht, EReal.coe_lt_coe_iff.mp ht_gt⟩
      choose t ht_nn ht_gt using hchoose
      let μ : Fin (m + 1) → ℝ := fun i ↦ n⁻¹ * t i
      have hμ_nn : ∀ i, 0 ≤ μ i := fun i ↦ mul_nonneg (inv_nonneg.mpr hn_pos.le) (ht_nn i)
      refine le_trans ?_ (add_le_add (le_iSup₂_of_le μ hμ_nn le_rfl) le_rfl)
      have hrhs_coe :
          (∑ i : Fin (m + 1), (((m + 1 : ℝ)⁻¹ : ℝ) : EReal) * phiDivConjugate φ (lam i)) =
            ((∑ i : Fin (m + 1), n⁻¹ * (phiDivConjugate φ (lam i)).toReal : ℝ) : EReal) := by
        rw [EReal.coe_finsetSum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← EReal.coe_toReal (htop i) (phiDivConjugate_ne_bot φ (lam i)), EReal.coe_mul]
        congr 1
      rw [hrhs_coe, ← EReal.coe_add, EReal.coe_le_coe_iff, hterm_eq μ]
      have hpt : ∀ i : Fin (m + 1),
          n⁻¹ * (phiDivConjugate φ (lam i)).toReal ≤
            n⁻¹ * (n * μ i * lam i - φ (n * μ i)) + n⁻¹ * ε := fun i ↦ by
        have hmul : n⁻¹ * ((phiDivConjugate φ (lam i)).toReal - ε) ≤
            n⁻¹ * (t i * lam i - φ (t i)) :=
          mul_le_mul_of_nonneg_left (ht_gt i).le (inv_nonneg.mpr hn_pos.le)
        simp only [μ, mul_inv_cancel_left₀ hn_ne]
        linarith
      calc ∑ i : Fin (m + 1), n⁻¹ * (phiDivConjugate φ (lam i)).toReal
          ≤ ∑ i : Fin (m + 1),
              (n⁻¹ * (n * μ i * lam i - φ (n * μ i)) + n⁻¹ * ε) :=
            Finset.sum_le_sum fun i _ ↦ hpt i
        _ = (∑ i : Fin (m + 1), n⁻¹ * (n * μ i * lam i - φ (n * μ i))) + ε := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
            have hc : ((m + 1 : ℕ) : ℝ) * (n⁻¹ * ε) = ε := by
              have : ((m + 1 : ℕ) : ℝ) = n := by push_cast; rfl
              rw [this, mul_inv_cancel_left₀ hn_ne]
            rw [hc]

/-- **Weak duality remark (`statistics.tex`, lines 238–243)**: for any `φ` and `ν`, the adjoint
sup-inf dual value `phiDivAdj φ ν` never exceeds the primal inf-sup over `(μ, λ)`. -/
theorem weak_duality_phiDiv_le {m : ℕ} (φ : ℝ → ℝ) (ν : Fin (m + 1) → ℝ) :
    phiDivAdj φ ν ≤
      ⨅ μ ∈ {μ : Fin (m + 1) → ℝ | ∀ i, 0 ≤ μ i},
        ⨆ lam ∈ monotoneCone (m + 1),
          ((centeredPhiDiv φ μ + lam ⬝ᵥ (ν - μ) : ℝ) : EReal) := by
  have hm_cast : ((m + 1 : ℕ) : ℝ) = (m + 1 : ℝ) := by push_cast; rfl
  simp_rw [phiDivAdj_def, hm_cast]
  refine iSup₂_le fun lam hlam ↦ le_iInf₂ fun μ hμ ↦ ?_
  have hconj := iSup_nonneg_sum_div_eq_sum_phiDivConjugate φ lam
  have hμ_le : ((μ ⬝ᵥ lam - centeredPhiDiv φ μ : ℝ) : EReal) ≤
      ∑ i : Fin (m + 1), (((m + 1 : ℝ)⁻¹ : ℝ) : EReal) * phiDivConjugate φ (lam i) :=
    (le_iSup₂_of_le μ hμ le_rfl).trans_eq hconj
  have hnb : ∀ i, (((m + 1 : ℝ)⁻¹ : ℝ) : EReal) * phiDivConjugate φ (lam i) ≠ ⊥ := fun i ↦ by
    have hm_pos : (0 : ℝ) < m + 1 := Nat.cast_add_one_pos m
    have hge : (((m + 1 : ℝ)⁻¹ * (1 * lam i - φ 1) : ℝ) : EReal) ≤
        (((m + 1 : ℝ)⁻¹ : ℝ) : EReal) * phiDivConjugate φ (lam i) := by
      rw [EReal.coe_mul]
      exact mul_le_mul_of_nonneg_left (coe_sub_le_phiDivConjugate φ zero_le_one (lam i))
        (EReal.coe_nonneg.mpr (inv_nonneg.mpr hm_pos.le))
    exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hge
  have hsub_le : (∑ i : Fin (m + 1),
      (((ν i * lam i : ℝ) : EReal) -
        (((m + 1 : ℝ)⁻¹ : ℝ) : EReal) * phiDivConjugate φ (lam i))) ≤
      ((centeredPhiDiv φ μ + lam ⬝ᵥ (ν - μ) : ℝ) : EReal) := by
    rw [← ereal_sub_sum_ne_bot (fun i ↦ ν i * lam i) hnb]
    have hsub := EReal.sub_le_sub (le_rfl : ((∑ i, ν i * lam i : ℝ) : EReal) ≤ _) hμ_le
    refine hsub.trans_eq ?_
    rw [← EReal.coe_sub, EReal.coe_eq_coe_iff]
    simp only [dotProduct, Pi.sub_apply]
    have hsum : ∑ i : Fin (m + 1), lam i * (ν i - μ i) =
        (∑ i : Fin (m + 1), ν i * lam i) - ∑ i : Fin (m + 1), μ i * lam i := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  exact hsub_le.trans (le_iSup_of_le lam (le_iSup_of_le hlam le_rfl))

private def dotPairing (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (· ⬝ᵥ ·) (fun _ _ _ ↦ add_dotProduct _ _ _)
    (fun _ _ _ ↦ smul_dotProduct _ _ _) (fun _ _ _ ↦ dotProduct_add _ _ _)
    (fun _ _ _ ↦ dotProduct_smul _ _ _)

private lemma dotPairing_apply {n : ℕ} (x y : Fin n → ℝ) : dotPairing n x y = x ⬝ᵥ y := rfl

private lemma flip_dotPairing {n : ℕ} : (dotPairing n).flip = dotPairing n :=
  LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ dotProduct_comm y x

private lemma isCompact_perturbationSet {m : ℕ} (ν δ : Fin (m + 1) → ℝ) :
    IsCompact {μ : Fin (m + 1) → ℝ | (∀ i, 0 ≤ μ i) ∧ ν - μ - δ ∈ majorizationCone (m + 1)} := by
  let S : Set (Fin (m + 1) → ℝ) :=
    {μ | (∀ i, 0 ≤ μ i) ∧ ν - μ - δ ∈ majorizationCone (m + 1)}
  let B : ℝ := max 0 (∑ i : Fin (m + 1), (ν i - δ i))
  have hsub : S ⊆ Set.univ.pi fun _ : Fin (m + 1) ↦ Set.Icc (0 : ℝ) B := by
    intro μ ⟨hμ_nn, hμ_maj⟩ i _
    have hsum0 : ∑ j : Fin (m + 1), (ν j - μ j - δ j) = 0 := hμ_maj.2
    have hsum_eq : ∑ j : Fin (m + 1), μ j = ∑ j : Fin (m + 1), (ν j - δ j) := by
      have hs : ∑ j : Fin (m + 1), (ν j - δ j) - ∑ j : Fin (m + 1), μ j = 0 := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun j _ ↦ by ring) |>.trans hsum0
      linarith
    have hle : μ i ≤ ∑ j : Fin (m + 1), μ j :=
      Finset.single_le_sum (fun j _ ↦ hμ_nn j) (Finset.mem_univ i)
    exact ⟨hμ_nn i, hle.trans (hsum_eq ▸ le_max_right _ _)⟩
  have hclosed : IsClosed S := by
    have heq : S = (⋂ i : Fin (m + 1), {μ : Fin (m + 1) → ℝ | 0 ≤ μ i}) ∩
        ((fun μ : Fin (m + 1) → ℝ ↦ ν - μ - δ) ⁻¹' majorizationCone (m + 1)) := by
      ext μ; simp [S]
    rw [heq]
    refine (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter ?_
    exact (isClosed_majorizationCone (m + 1)).preimage
      ((continuous_const.sub continuous_id).sub continuous_const)
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hclosed hsub

/-- **Strong duality (`prop:divergence-bound-pre`)**: for any convex, lower-semicontinuous `φ` on
`[0, ∞)` and any `ν ∈ simplex (m + 1)`, the infimum of `centeredPhiDiv φ μ` over
`{μ ≥ 0 : ν - μ ∈ majorizationCone (m + 1)}` is attained and equals `phiDivAdj φ ν`. -/
theorem primal_phiDiv_inf_eq_phiDivAdj {m : ℕ} {φ : ℝ → ℝ} (hcvx : ConvexOn ℝ (Set.Ici (0 : ℝ)) φ)
    (hlsc : LowerSemicontinuousOn φ (Set.Ici (0 : ℝ))) {ν : Fin (m + 1) → ℝ}
    (hν : ν ∈ simplex (m + 1)) :
    (⨅ μ ∈ {μ : Fin (m + 1) → ℝ | (∀ i, 0 ≤ μ i) ∧ ν - μ ∈ majorizationCone (m + 1)},
        (centeredPhiDiv φ μ : EReal)) = phiDivAdj φ ν ∧
      ∃ μ₀ : Fin (m + 1) → ℝ,
        ((∀ i, 0 ≤ μ₀ i) ∧ ν - μ₀ ∈ majorizationCone (m + 1)) ∧
          (centeredPhiDiv φ μ₀ : EReal) = phiDivAdj φ ν := by
  let n : ℕ := m + 1
  let S : (Fin n → ℝ) → Set (Fin n → ℝ) :=
    fun δ ↦ {μ | (∀ i, 0 ≤ μ i) ∧ ν - μ - δ ∈ majorizationCone n}
  let F : (Fin n → ℝ) → ℝ := centeredPhiDiv φ
  let h : (Fin n → ℝ) → EReal := fun δ ↦ ⨅ μ ∈ S δ, (F μ : EReal)
  have hlsc_F : LowerSemicontinuousOn F {μ : Fin n → ℝ | ∀ i, 0 ≤ μ i} :=
    lowerSemicontinuousOn_centeredPhiDiv hlsc
  have hS_att : ∀ δ, (S δ).Nonempty → ∃ μ₀ ∈ S δ, IsMinOn F (S δ) μ₀ := fun δ hSne ↦ by
    have hsub : S δ ⊆ {μ : Fin n → ℝ | ∀ i, 0 ≤ μ i} := fun μ hμ ↦ hμ.1
    exact (hlsc_F.mono hsub).exists_isMinOn hSne (isCompact_perturbationSet ν δ)
  have h_eq_att : ∀ δ, (S δ).Nonempty → ∃ μ₀ ∈ S δ, h δ = (F μ₀ : EReal) ∧ IsMinOn F (S δ) μ₀ :=
    fun δ hSne ↦ by
      obtain ⟨μ₀, hμ₀, hmin⟩ := hS_att δ hSne
      refine ⟨μ₀, hμ₀, le_antisymm (iInf₂_le μ₀ hμ₀) (le_iInf₂ fun μ hμ ↦ ?_), hmin⟩
      exact EReal.coe_le_coe_iff.mpr (hmin hμ)
  have h_le_iff : ∀ (δ : Fin n → ℝ) (r : ℝ), h δ ≤ (r : EReal) ↔ ∃ μ ∈ S δ, F μ ≤ r := by
    intro δ r
    constructor
    · intro hr
      by_cases hSne : (S δ).Nonempty
      · obtain ⟨μ₀, hμ₀, hval, _⟩ := h_eq_att δ hSne
        rw [hval, EReal.coe_le_coe_iff] at hr
        exact ⟨μ₀, hμ₀, hr⟩
      · have hSe : S δ = ∅ := Set.not_nonempty_iff_eq_empty.mp hSne
        have htop : h δ = ⊤ := by simp [h, hSe]
        rw [htop] at hr
        exact absurd hr (not_le_of_gt (EReal.coe_lt_top r))
    · rintro ⟨μ, hμ, hFr⟩
      exact (iInf₂_le μ hμ).trans (EReal.coe_le_coe_iff.mpr hFr)
  have hbot : ∀ δ, h δ ≠ ⊥ := fun δ ↦ by
    by_cases hSne : (S δ).Nonempty
    · obtain ⟨μ₀, _, hval, _⟩ := h_eq_att δ hSne
      rw [hval]; exact EReal.coe_ne_bot _
    · have hSe : S δ = ∅ := Set.not_nonempty_iff_eq_empty.mp hSne
      simp [h, hSe]
  have hcvx_F : ∀ {μ₁ μ₂ : Fin n → ℝ} {a b : ℝ},
      (∀ i, 0 ≤ μ₁ i) → (∀ i, 0 ≤ μ₂ i) → 0 ≤ a → 0 ≤ b → a + b = 1 →
        F (a • μ₁ + b • μ₂) ≤ a * F μ₁ + b * F μ₂ := by
    intro μ₁ μ₂ a b h1 h2 ha hb hab
    simp only [F, centeredPhiDiv_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have harg : (n : ℝ) * (a * μ₁ i + b * μ₂ i) = a • ((n : ℝ) * μ₁ i) + b • ((n : ℝ) * μ₂ i) := by
      simp only [smul_eq_mul]; ring
    have hterm := hcvx.2 (mul_nonneg (Nat.cast_nonneg n) (h1 i))
      (mul_nonneg (Nat.cast_nonneg n) (h2 i)) ha hb hab
    rw [← harg] at hterm
    simp only [smul_eq_mul] at hterm
    have hdiv := div_le_div_of_nonneg_right hterm (Nat.cast_nonneg n)
    linarith [show (a * φ ((n : ℝ) * μ₁ i) + b * φ ((n : ℝ) * μ₂ i)) / (n : ℝ) =
      a * (φ ((n : ℝ) * μ₁ i) / n) + b * (φ ((n : ℝ) * μ₂ i) / n) by ring]
  have hcvx_h : Convex ℝ {p : (Fin n → ℝ) × ℝ | h p.1 ≤ (p.2 : EReal)} := by
    rintro ⟨δ₁, r₁⟩ hr₁ ⟨δ₂, r₂⟩ hr₂ a b ha hb hab
    obtain ⟨μ₁, hμ₁, hF₁⟩ := (h_le_iff δ₁ r₁).mp hr₁
    obtain ⟨μ₂, hμ₂, hF₂⟩ := (h_le_iff δ₂ r₂).mp hr₂
    refine (h_le_iff (a • δ₁ + b • δ₂) (a * r₁ + b * r₂)).mpr ⟨a • μ₁ + b • μ₂, ⟨fun i ↦
      add_nonneg (mul_nonneg ha (hμ₁.1 i)) (mul_nonneg hb (hμ₂.1 i)), ?_⟩, ?_⟩
    · have hid : ν - (a • μ₁ + b • μ₂) - (a • δ₁ + b • δ₂) =
          a • (ν - μ₁ - δ₁) + b • (ν - μ₂ - δ₂) := by
        ext i
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination -(ν i) * hab
      rw [hid]
      exact (convex_majorizationCone n) hμ₁.2 hμ₂.2 ha hb hab
    · calc F (a • μ₁ + b • μ₂) ≤ a * F μ₁ + b * F μ₂ := hcvx_F hμ₁.1 hμ₂.1 ha hb hab
        _ ≤ a * r₁ + b * r₂ := add_le_add (mul_le_mul_of_nonneg_left hF₁ ha)
            (mul_le_mul_of_nonneg_left hF₂ hb)
  have hlsc_h : LowerSemicontinuous h := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro y
    induction y with
    | bot =>
      have heq : h ⁻¹' Set.Iic ⊥ = ∅ := by
        ext δ; simp [hbot δ]
      rw [heq]; exact isClosed_empty
    | top =>
      have heq : h ⁻¹' Set.Iic ⊤ = Set.univ := by ext δ; simp
      rw [heq]; exact isClosed_univ
    | coe r =>
      rw [← isSeqClosed_iff_isClosed]
      intro δs δ hmem htend
      choose μs hμs_S hμs_F using fun k ↦ (h_le_iff (δs k) r).mp (hmem k)
      have hsum_tend : Tendsto (fun k ↦ ∑ i : Fin n, (ν i - δs k i)) atTop
          (𝓝 (∑ i : Fin n, (ν i - δ i))) :=
        (by fun_prop : Continuous fun x : Fin n → ℝ ↦ ∑ i : Fin n, (ν i - x i))
          |>.continuousAt.tendsto.comp htend
      obtain ⟨B, hB⟩ := hsum_tend.bddAbove_range
      let M : ℝ := max 0 B
      have hbox : ∀ k, μs k ∈ Set.univ.pi fun _ : Fin n ↦ Set.Icc (0 : ℝ) M := fun k i _ ↦ by
        have hsum0 : ∑ j : Fin n, (ν j - μs k j - δs k j) = 0 := (hμs_S k).2.2
        have hsum_eq : ∑ j : Fin n, μs k j = ∑ j : Fin n, (ν j - δs k j) := by
          have hs : ∑ j : Fin n, (ν j - δs k j) - ∑ j : Fin n, μs k j = 0 := by
            rw [← Finset.sum_sub_distrib]
            exact (Finset.sum_congr rfl fun j _ ↦ by ring).trans hsum0
          linarith
        have hle : μs k i ≤ ∑ j : Fin n, μs k j :=
          Finset.single_le_sum (fun j _ ↦ (hμs_S k).1 j) (Finset.mem_univ i)
        exact ⟨(hμs_S k).1 i, hle.trans (hsum_eq ▸ (hB ⟨k, rfl⟩).trans (le_max_right _ _))⟩
      obtain ⟨μ, -, φ_sub, hφ_mono, hμ_lim⟩ :=
        (isCompact_univ_pi fun _ : Fin n ↦ isCompact_Icc).isSeqCompact hbox
      have hμ_nn : ∀ i, 0 ≤ μ i := fun i ↦
        isClosed_Ici.mem_of_tendsto ((continuous_apply i).continuousAt.tendsto.comp hμ_lim)
          (Eventually.of_forall fun k ↦ (hμs_S (φ_sub k)).1 i)
      have hmaj_lim : Tendsto (fun k ↦ ν - μs (φ_sub k) - δs (φ_sub k)) atTop (𝓝 (ν - μ - δ)) :=
        (tendsto_const_nhds.sub hμ_lim).sub (htend.comp hφ_mono.tendsto_atTop)
      have hμ_maj : ν - μ - δ ∈ majorizationCone n :=
        (isClosed_majorizationCone n).mem_of_tendsto hmaj_lim
          (Eventually.of_forall fun k ↦ (hμs_S (φ_sub k)).2)
      have hF_le : F μ ≤ r := by
        by_contra! hlt
        have hlsc_μ := hlsc_F μ hμ_nn r hlt
        have hwithin : Tendsto (fun k ↦ μs (φ_sub k)) atTop
            (𝓝[{x : Fin n → ℝ | ∀ i, 0 ≤ x i}] μ) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hμ_lim
            (Eventually.of_forall fun k ↦ (hμs_S (φ_sub k)).1)
        obtain ⟨k, hk⟩ := (hwithin.eventually hlsc_μ).exists
        exact absurd hk (not_lt_of_ge (hμs_F (φ_sub k)))
      exact (h_le_iff δ r).mpr ⟨μ, ⟨hμ_nn, hμ_maj⟩, hF_le⟩
  have hB : ∀ ℓ : (Fin n → ℝ) →L[ℝ] ℝ, ∃ y, ∀ x, dotPairing n x y = ℓ x := fun ℓ ↦
    ⟨fun i ↦ ℓ (Pi.single i 1), fun x ↦ by
      have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hx, map_sum]
      simp only [map_smul, smul_eq_mul, dotPairing_apply, dotProduct]⟩
  have hFM := TauCeti.fenchelConjugate_flip_fenchelConjugate_eq hB hcvx_h hlsc_h hbot
  classical
  have hconj_val : ∀ lam : Fin n → ℝ,
      TauCeti.fenchelConjugate (dotPairing n) h (-lam) =
        if lam ∈ monotoneCone n then
          -((ν ⬝ᵥ lam : ℝ) : EReal) +
            ∑ i : Fin n, (((m + 1 : ℝ)⁻¹ : ℝ) : EReal) * phiDivConjugate φ (lam i)
        else ⊤ := fun lam ↦ by
    rw [TauCeti.fenchelConjugate_apply]
    have hstep1 : (⨆ δ : Fin n → ℝ, ((dotPairing n δ (-lam) : ℝ) : EReal) - h δ) =
        ⨆ δ : Fin n → ℝ, ⨆ μ : Fin n → ℝ,
          if (∀ i, 0 ≤ μ i) ∧ ν - μ - δ ∈ majorizationCone n then
            ((-(δ ⬝ᵥ lam) - F μ : ℝ) : EReal)
          else ⊥ := by
      refine iSup_congr fun δ ↦ ?_
      have heq : h δ = ⨅ μ : Fin n → ℝ,
          (if (∀ i, 0 ≤ μ i) ∧ ν - μ - δ ∈ majorizationCone n then (F μ : EReal) else ⊤) := by
        rw [show h δ = ⨅ μ ∈ S δ, (F μ : EReal) from rfl]
        refine le_antisymm ?_ ?_
        · refine le_iInf fun μ ↦ ?_
          by_cases hμ : (∀ i, 0 ≤ μ i) ∧ ν - μ - δ ∈ majorizationCone n
          · rw [ite_eq_left hμ]; exact iInf₂_le μ hμ
          · rw [ite_eq_right hμ]; exact le_top
        · refine le_iInf₂ fun μ hμ ↦ ?_
          have hμ' : (∀ i, 0 ≤ μ i) ∧ ν - μ - δ ∈ majorizationCone n := hμ
          exact (iInf_le _ μ).trans_eq (ite_eq_left hμ')
      rw [heq, dotPairing_apply, dotProduct_neg, ereal_sub_iInf]
      refine iSup_congr fun μ ↦ ?_
      by_cases hμ : (∀ i, 0 ≤ μ i) ∧ ν - μ - δ ∈ majorizationCone n
      · rw [ite_eq_left hμ, ite_eq_left hμ, ← EReal.coe_sub]
      · rw [ite_eq_right hμ, ite_eq_right hμ, EReal.sub_top]
    rw [hstep1, iSup_comm]
    have hstep2 : (⨆ μ : Fin n → ℝ, ⨆ δ : Fin n → ℝ,
        if (∀ i, 0 ≤ μ i) ∧ ν - μ - δ ∈ majorizationCone n then
          ((-(δ ⬝ᵥ lam) - F μ : ℝ) : EReal)
        else ⊥) =
        ⨆ μ ∈ {μ : Fin n → ℝ | ∀ i, 0 ≤ μ i},
          ((μ ⬝ᵥ lam - F μ - ν ⬝ᵥ lam : ℝ) : EReal) +
            ⨆ s ∈ majorizationCone n, ((s ⬝ᵥ lam : ℝ) : EReal) := by
      refine le_antisymm ?_ ?_
      · refine iSup_le fun μ ↦ iSup_le fun δ ↦ ?_
        by_cases hμ : (∀ i, 0 ≤ μ i) ∧ ν - μ - δ ∈ majorizationCone n
        · rw [ite_eq_left hμ]
          refine le_trans ?_ (le_iSup₂_of_le μ hμ.1 le_rfl)
          let s : Fin n → ℝ := ν - μ - δ
          have hs_mem : s ∈ majorizationCone n := hμ.2
          have hdot_eq : -(δ ⬝ᵥ lam) - F μ = (μ ⬝ᵥ lam - F μ - ν ⬝ᵥ lam) + s ⬝ᵥ lam := by
            simp only [s, sub_dotProduct]; ring
          rw [hdot_eq, EReal.coe_add]
          exact add_le_add le_rfl (le_iSup_of_le s (le_iSup_of_le hs_mem le_rfl))
        · rw [ite_eq_right hμ]; exact bot_le
      · refine iSup₂_le fun μ hμ ↦ ?_
        have hconst : ((μ ⬝ᵥ lam - F μ - ν ⬝ᵥ lam : ℝ) : EReal) +
            ⨆ s ∈ majorizationCone n, ((s ⬝ᵥ lam : ℝ) : EReal) =
            ⨆ s ∈ majorizationCone n,
              (((μ ⬝ᵥ lam - F μ - ν ⬝ᵥ lam : ℝ) + s ⬝ᵥ lam : ℝ) : EReal) := by
          rw [ereal_coe_add_iSup]
          refine iSup_congr fun s ↦ ?_
          rw [ereal_coe_add_iSup]
          refine iSup_congr fun _ ↦ ?_
          rw [EReal.coe_add]
        rw [hconst]
        refine iSup₂_le fun s hs ↦ ?_
        let δ : Fin n → ℝ := ν - μ - s
        have hδ : (∀ i, 0 ≤ μ i) ∧ ν - μ - δ ∈ majorizationCone n := ⟨hμ, by
          have : ν - μ - δ = s := by ext i; simp [δ]
          rwa [this]⟩
        have hdot_eq : (μ ⬝ᵥ lam - F μ - ν ⬝ᵥ lam) + s ⬝ᵥ lam = -(δ ⬝ᵥ lam) - F μ := by
          simp only [δ, sub_dotProduct]; ring
        rw [hdot_eq]
        exact (ite_eq_left hδ).symm.le.trans (le_iSup_of_le μ (le_iSup_of_le δ le_rfl))
    rw [hstep2]
    have hs_sup := iSup_majorizationCone_dotProduct lam
    change (⨆ μ ∈ {μ : Fin n → ℝ | ∀ i, 0 ≤ μ i},
        ((μ ⬝ᵥ lam - F μ - ν ⬝ᵥ lam : ℝ) : EReal) +
          ⨆ s ∈ majorizationCone n, ((s ⬝ᵥ lam : ℝ) : EReal)) = _
    rw [hs_sup]
    by_cases hlam : lam ∈ monotoneCone n
    · rw [ite_eq_left hlam, ite_eq_left hlam]
      have hsplit : (⨆ μ ∈ {μ : Fin n → ℝ | ∀ i, 0 ≤ μ i},
          ((μ ⬝ᵥ lam - F μ - ν ⬝ᵥ lam : ℝ) : EReal) + 0) =
          -((ν ⬝ᵥ lam : ℝ) : EReal) +
            ⨆ μ ∈ {μ : Fin n → ℝ | ∀ i, 0 ≤ μ i}, ((μ ⬝ᵥ lam - F μ : ℝ) : EReal) := by
        simp only [add_zero]
        rw [← EReal.coe_neg, ereal_coe_add_iSup]
        refine iSup_congr fun μ ↦ ?_
        rw [ereal_coe_add_iSup]
        refine iSup_congr fun _ ↦ ?_
        rw [← EReal.coe_add]
        congr 1; ring
      rw [hsplit, iSup_nonneg_sum_div_eq_sum_phiDivConjugate φ lam]
    · rw [ite_eq_right hlam, ite_eq_right hlam]
      refine top_le_iff.mp ?_
      refine le_iSup₂_of_le (0 : Fin n → ℝ) (fun _ ↦ le_rfl) ?_
      rw [EReal.coe_add_top]
  have hFM_0 := congrFun hFM 0
  rw [flip_dotPairing, TauCeti.fenchelConjugate_apply] at hFM_0
  have hdual_eq : (⨆ lam : Fin n → ℝ,
      ((dotPairing n lam 0 : ℝ) : EReal) - TauCeti.fenchelConjugate (dotPairing n) h lam) =
      phiDivAdj φ ν := by
    have hsub_neg : (⨆ lam : Fin n → ℝ,
        ((dotPairing n lam 0 : ℝ) : EReal) - TauCeti.fenchelConjugate (dotPairing n) h lam) =
        ⨆ lam : Fin n → ℝ, (0 : EReal) - TauCeti.fenchelConjugate (dotPairing n) h (-lam) := by
      refine le_antisymm (iSup_le fun lam ↦ ?_) (iSup_le fun lam ↦ ?_)
      · refine le_iSup_of_le (-lam) ?_
        simp [dotPairing_apply]
      · refine le_iSup_of_le (-lam) ?_
        simp [dotPairing_apply]
    have hconj_sub_eq : ∀ lam : Fin n → ℝ,
        (0 : EReal) - (-((ν ⬝ᵥ lam : ℝ) : EReal) +
          ∑ i : Fin n, (((m + 1 : ℝ)⁻¹ : ℝ) : EReal) * phiDivConjugate φ (lam i)) =
        ∑ i : Fin n, (((ν i * lam i : ℝ) : EReal) -
          (((m + 1 : ℝ)⁻¹ : ℝ) : EReal) * phiDivConjugate φ (lam i)) := fun lam ↦ by
      have hnb : ∀ i, (((m + 1 : ℝ)⁻¹ : ℝ) : EReal) * phiDivConjugate φ (lam i) ≠ ⊥ := fun i ↦ by
        have hn_pos : (0 : ℝ) < m + 1 := Nat.cast_add_one_pos m
        have hge : (((m + 1 : ℝ)⁻¹ * (1 * lam i - φ 1) : ℝ) : EReal) ≤
            (((m + 1 : ℝ)⁻¹ : ℝ) : EReal) * phiDivConjugate φ (lam i) := by
          rw [EReal.coe_mul]
          exact mul_le_mul_of_nonneg_left (coe_sub_le_phiDivConjugate φ zero_le_one (lam i))
            (EReal.coe_nonneg.mpr (inv_nonneg.mpr hn_pos.le))
        exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hge
      have hsum_nb :
          (∑ i : Fin n, (((m + 1 : ℝ)⁻¹ : ℝ) : EReal) * phiDivConjugate φ (lam i)) ≠ ⊥ :=
        fun h ↦ by
          obtain ⟨i, _, hi⟩ := (ereal_sum_eq_bot Finset.univ _).mp h
          exact hnb i hi
      have hzero_sub : (0 : EReal) - (-((ν ⬝ᵥ lam : ℝ) : EReal) +
          ∑ i : Fin n, (((m + 1 : ℝ)⁻¹ : ℝ) : EReal) * phiDivConjugate φ (lam i)) =
          ((ν ⬝ᵥ lam : ℝ) : EReal) -
            ∑ i : Fin n, (((m + 1 : ℝ)⁻¹ : ℝ) : EReal) * phiDivConjugate φ (lam i) := by
        generalize hc : (∑ i : Fin n, (((m + 1 : ℝ)⁻¹ : ℝ) : EReal) *
          phiDivConjugate φ (lam i)) = C
        have hC_nb : C ≠ ⊥ := hc ▸ hsum_nb
        induction C with
        | bot => exact absurd rfl hC_nb
        | top => simp
        | coe r =>
          rw [← EReal.coe_neg, ← EReal.coe_add, ← EReal.coe_zero, ← EReal.coe_sub,
            ← EReal.coe_sub, EReal.coe_eq_coe_iff]
          ring
      rw [hzero_sub, dotProduct]
      exact ereal_sub_sum_ne_bot (fun i ↦ ν i * lam i) hnb
    have hm_cast : ((m + 1 : ℕ) : ℝ) = (m + 1 : ℝ) := by push_cast; rfl
    rw [hsub_neg, phiDivAdj_def]
    simp_rw [hm_cast]
    refine le_antisymm (iSup_le fun lam ↦ ?_) (iSup₂_le fun lam hlam ↦ ?_)
    · rw [hconj_val lam]
      by_cases hlam : lam ∈ monotoneCone n
      · rw [ite_eq_left hlam]
        exact (hconj_sub_eq lam).le.trans (le_iSup₂_of_le lam hlam le_rfl)
      · rw [ite_eq_right hlam]; simp
    · refine le_trans ?_ (le_iSup _ lam)
      rw [hconj_val lam, ite_eq_left hlam, hconj_sub_eq lam]
  have hS0_ne : (S 0).Nonempty := ⟨ν, (mem_simplex_iff.mp hν).1, by simp⟩
  obtain ⟨μ₀, hμ₀_S, hval₀, _⟩ := h_eq_att 0 hS0_ne
  have hS0_eq : S 0 =
      {μ : Fin (m + 1) → ℝ | (∀ i, 0 ≤ μ i) ∧ ν - μ ∈ majorizationCone (m + 1)} := by
    ext μ; simp [S, n]
  have hh0_eq : h 0 = phiDivAdj φ ν := hFM_0.symm.trans hdual_eq
  have hh0_lhs : h 0 =
      ⨅ μ ∈ {μ : Fin (m + 1) → ℝ | (∀ i, 0 ≤ μ i) ∧ ν - μ ∈ majorizationCone (m + 1)},
        (centeredPhiDiv φ μ : EReal) := by
    change (⨅ μ ∈ S 0, (F μ : EReal)) = _
    rw [hS0_eq]
  have hμ₀_mem : (∀ i, 0 ≤ μ₀ i) ∧ ν - μ₀ ∈ majorizationCone (m + 1) := by
    change μ₀ ∈ {μ : Fin (m + 1) → ℝ | (∀ i, 0 ≤ μ i) ∧ ν - μ ∈ majorizationCone (m + 1)}
    rw [← hS0_eq]
    exact hμ₀_S
  exact ⟨hh0_lhs.symm.trans hh0_eq, μ₀, hμ₀_mem, hval₀.symm.trans hh0_eq⟩

/-- **Nonnegativity of `phiDivAdj`**: when `φ` is convex and lower semicontinuous on `[0, ∞)`
with `φ 1 = 0`, `phiDivAdj φ ν ≥ 0` for every `ν ∈ simplex (m + 1)`. -/
theorem phiDivAdj_nonneg {m : ℕ} {φ : ℝ → ℝ} (hcvx : ConvexOn ℝ (Set.Ici (0 : ℝ)) φ)
    (hlsc : LowerSemicontinuousOn φ (Set.Ici (0 : ℝ))) (hφ1 : φ 1 = 0)
    {ν : Fin (m + 1) → ℝ} (hν : ν ∈ simplex (m + 1)) :
    (0 : EReal) ≤ phiDivAdj φ ν := by
  obtain ⟨_, μ₀, hμ₀, hval₀⟩ := primal_phiDiv_inf_eq_phiDivAdj hcvx hlsc hν
  rw [← hval₀, ← EReal.coe_zero, EReal.coe_le_coe_iff]
  have hμ₀_sum : ∑ i : Fin (m + 1), μ₀ i = 1 := by
    have h := hμ₀.2.2
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, (mem_simplex_iff.mp hν).2] at h
    linarith
  let n : ℝ := ((m + 1 : ℕ) : ℝ)
  have hn_pos : 0 < n := by positivity
  have hjensen := hcvx.map_sum_le (t := Finset.univ) (w := fun _ : Fin (m + 1) ↦ n⁻¹)
    (p := fun i : Fin (m + 1) ↦ n * μ₀ i)
    (fun _ _ ↦ inv_nonneg.mpr hn_pos.le)
    (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hn_pos.ne'])
    (fun i _ ↦ mul_nonneg hn_pos.le (hμ₀.1 i))
  have harg : (∑ i : Fin (m + 1), n⁻¹ • (n * μ₀ i)) = 1 := by
    simp only [smul_eq_mul, inv_mul_cancel_left₀ hn_pos.ne', hμ₀_sum]
  rw [harg, hφ1] at hjensen
  refine hjensen.trans_eq ?_
  rw [centeredPhiDiv_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [smul_eq_mul, div_eq_inv_mul, n]

/-- **Exact event characterization (`statistics.tex`, lines 227–234)**: when `φ` is convex and
lower semicontinuous on `[0, ∞)` and `ν ∈ simplex (m + 1)`,
`ν ∈ phiDivergenceAmbiguity φ α + majorizationCone (m + 1) ↔ phiDivAdj φ ν ≤ (α : EReal)`. -/
theorem mem_phiDivergenceAmbiguity_add_majorizationCone_iff {m : ℕ} {φ : ℝ → ℝ}
    (hcvx : ConvexOn ℝ (Set.Ici (0 : ℝ)) φ) (hlsc : LowerSemicontinuousOn φ (Set.Ici (0 : ℝ)))
    {ν : Fin (m + 1) → ℝ} (hν : ν ∈ simplex (m + 1)) (α : ℝ) :
    ν ∈ phiDivergenceAmbiguity φ α + majorizationCone (m + 1) ↔
      phiDivAdj φ ν ≤ (α : EReal) := by
  obtain ⟨hinf, μ₀, hμ₀, hval₀⟩ := primal_phiDiv_inf_eq_phiDivAdj hcvx hlsc hν
  constructor
  · rintro ⟨μ, hμ, s, hs, rfl⟩
    have hμ_diff : (μ + s) - μ ∈ majorizationCone (m + 1) := by
      simpa only [add_sub_cancel_left] using hs
    have hle : (centeredPhiDiv φ μ : EReal) ≤ (α : EReal) := EReal.coe_le_coe_iff.mpr hμ.2
    refine le_trans ?_ hle
    rw [← hinf]
    exact iInf₂_le μ ⟨(mem_simplex_iff.mp hμ.1).1, hμ_diff⟩
  · intro hle
    rw [← hval₀, EReal.coe_le_coe_iff] at hle
    have hμ₀_sum : ∑ i : Fin (m + 1), μ₀ i = 1 := by
      have h := hμ₀.2.2
      simp only [Pi.sub_apply, Finset.sum_sub_distrib, (mem_simplex_iff.mp hν).2] at h
      linarith
    have hμ₀_amb : μ₀ ∈ phiDivergenceAmbiguity φ α :=
      ⟨mem_simplex_iff.mpr ⟨hμ₀.1, hμ₀_sum⟩, hle⟩
    exact ⟨μ₀, hμ₀_amb, ν - μ₀, hμ₀.2, by ext i; simp⟩

end AdjointAndStrongDuality

end Papers.arxiv_2303_09196
