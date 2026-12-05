module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dániel Keliger, László Lovász, Tamás Móri, and Gergely Ódor,
"Switchover phenomenon for general graphs", arXiv:2304.11971v1
(https://arxiv.org/abs/2304.11971; Journal of Graph Theory, 2024-10-08,
DOI 10.1002/jgt.23184). Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2304_11971.ChungLu
public import Papers.arxiv_2304_11971.LargeBeta
public import Papers.arxiv_2304_11971.WeakSwitchover

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Asymptotic Weak Switchover for Chung–Lu Random Graphs

Formalization of Corollary 4.3 (`corollary:CL`) from
`swtichover_2023_april.tex`: for a sequence of Chung–Lu random
graphs sampled from $\mathcal{CL}(\tau)$ with $\tau \in (2, 3)$ and central core $C_n$ of size
$\lfloor c_n n \rfloor$, whenever $s_n = k_n / n = \Theta(c_n)$, $c_n - s_n = \Theta(c_n)$,
$\beta_n \in (0, 1)$ with $1 - \beta_n = \Theta(1)$, and
$\sqrt{\log n / n} \ll s_n \ll (\beta_n / \log n)^{(\tau - 1) / (3 - \tau)}$, uniform seeding
strictly outperforms central seeding at $\beta_n$ and $G_n$ satisfies the weak switchover property
asymptotically almost surely under standard Lean axioms.

## Main declarations

- **Asymptotic switchover on Chung–Lu graphs**: `chungLu_switchover_aas`.
- **Non-vacuity witness**: `chungLu_switchover_aas_witness`.

## Source correspondence

- `swtichover_2023_april.tex`:
  - `\label{corollary:CL}` and `\label{eq:range}` (lines 984–996, proof lines 1022–1072):
    `chungLu_switchover_aas`, `chungLu_switchover_aas_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_11971

open SimpleGraph MeasureTheory ProbabilityTheory

/-! ### Auxiliary graph, measure, and asymptotic lemmas -/

section Helpers

private lemma measurableSet_simpleGraph {n : ℕ} (S : Set (SimpleGraph (Fin n))) :
    MeasurableSet S := by
  have hsingle : ∀ G₀ : SimpleGraph (Fin n), MeasurableSet ({G₀} : Set (SimpleGraph (Fin n))) := by
    intro G₀
    have heq : ({G₀} : Set (SimpleGraph (Fin n))) =
        ⋂ u : Fin n, ⋂ v : Fin n,
          (fun G : SimpleGraph (Fin n) ↦ G.Adj u v) ⁻¹' {G₀.Adj u v} := by
      ext G
      simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_preimage]
      constructor
      · rintro rfl _ _; rfl
      · intro h; ext u v; exact Eq.to_iff (h u v)
    rw [heq]
    refine MeasurableSet.iInter fun u ↦ MeasurableSet.iInter fun v ↦ ?_
    exact ((SimpleGraph.measurable_iff_adj.mp measurable_id) u v)
      (show MeasurableSet ({G₀.Adj u v} : Set Prop) from trivial)
  rw [← Set.biUnion_of_singleton S]
  exact (Set.toFinite S).measurableSet_biUnion fun G₀ _ ↦ hsingle G₀

private lemma probReal_inter_ge_add_sub_one {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {A B : Set α} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    μ.real A + μ.real B - 1 ≤ μ.real (A ∩ B) := by
  have hcompl_AB := probReal_compl_eq_one_sub (μ := μ) (hA.inter hB)
  have hcompl_A := probReal_compl_eq_one_sub (μ := μ) hA
  have hcompl_B := probReal_compl_eq_one_sub (μ := μ) hB
  have hunion : μ.real (A ∩ B)ᶜ ≤ μ.real Aᶜ + μ.real Bᶜ := by
    rw [Set.compl_inter]
    exact measureReal_union_le Aᶜ Bᶜ
  linarith

private lemma hasEdgeExpansion_of_zero {V : Type*} [Fintype V] {G : SimpleGraph V} {a q : ℝ}
    (h0 : HasEdgeExpansion G a 0) (hq0 : 0 ≤ q) (hq2 : q < 1 / 2) :
    HasEdgeExpansion G a q := by
  rw [hasEdgeExpansion_iff] at h0 ⊢
  refine ⟨h0.1, hq0, hq2, fun X hlo hhi ↦ h0.2.2.2 X ?_ hhi⟩
  have hnn : 0 ≤ q * (Fintype.card V : ℝ) := mul_nonneg hq0 (Nat.cast_nonneg _)
  linarith

private lemma avgDeg_induce_univ_le {V : Type*} [Finite V] (G : SimpleGraph V) (C : Finset V) :
    avgDeg (G.induce (C : Set V)) Finset.univ ≤ avgDeg G C := by
  have hC_card : Fintype.card (C : Set V) = C.card := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  rw [avgDeg_def, avgDeg_def, Finset.card_univ, hC_card]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg C.card)
  have hsum_eq : ∑ v : (C : Set V), ((G.neighborSet v.1).ncard : ℝ) =
      ∑ v ∈ C, ((G.neighborSet v).ncard : ℝ) := by
    refine Finset.sum_bij (fun (v : (C : Set V)) _ ↦ v.1) (fun v _ ↦ v.2)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun v hv ↦ ⟨⟨v, hv⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [← hsum_eq]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  have hle : ((G.induce (C : Set V)).neighborSet v).ncard ≤ (G.neighborSet v.1).ncard := by
    have himg : Subtype.val '' ((G.induce (C : Set V)).neighborSet v) ⊆ G.neighborSet v.1 := by
      rintro w ⟨u, hu, rfl⟩
      exact hu
    rw [← Set.ncard_image_of_injective ((G.induce (C : Set V)).neighborSet v)
      Subtype.val_injective]
    exact Set.ncard_le_ncard himg (Set.toFinite _)
  exact_mod_cast hle

private lemma one_le_log_of_three_le {n : ℕ} (h3 : 3 ≤ n) : (1 : ℝ) ≤ Real.log (n : ℝ) := by
  have he : Real.exp 1 < (n : ℝ) := by
    have h3r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h3
    linarith [Real.exp_one_lt_d9]
  have := Real.log_le_log (Real.exp_pos 1) he.le
  rwa [Real.log_exp] at this

private lemma expandRho_pow_le_exp_of_two_mul_le {a q : ℝ} {β : unitInterval} (hq : 0 < q)
    (h2 : 2 * Real.exp 1 * (1 - (β : ℝ)) ^ a ≤ q) (r : ℕ) :
    expandRho a q β ^ r ≤ Real.exp (-(Real.log 2) * q * (r : ℝ)) := by
  have h1mb : 0 ≤ 1 - (β : ℝ) := sub_nonneg.mpr β.2.2
  have hbase_nn : 0 ≤ (Real.exp 1 * (1 - (β : ℝ)) ^ a) / q :=
    div_nonneg (mul_nonneg (Real.exp_pos 1).le (Real.rpow_nonneg h1mb a)) hq.le
  have hbase_le : (Real.exp 1 * (1 - (β : ℝ)) ^ a) / q ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hq (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hrho_le : expandRho a q β ≤ (1 / 2 : ℝ) ^ q := by
    rw [expandRho_def]
    exact Real.rpow_le_rpow hbase_nn hbase_le hq.le
  have hpow : expandRho a q β ^ r ≤ ((1 / 2 : ℝ) ^ q) ^ r :=
    pow_le_pow_left₀ (expandRho_nonneg a hq.le β) hrho_le r
  refine hpow.trans_eq ?_
  rw [← Real.rpow_natCast ((1 / 2 : ℝ) ^ q) r, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  congr 1
  rw [one_div, Real.log_inv]
  ring

private lemma exp_neg_two_mul_log {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (-(2 * Real.log (n : ℝ))) = ((n : ℝ) ^ 2)⁻¹ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [Real.exp_neg, show 2 * Real.log (n : ℝ) = Real.log (n : ℝ) + Real.log (n : ℝ) by ring,
    Real.exp_add, Real.exp_log hn_pos, sq]

private lemma chungLu_deterministic_largeBeta {n k : ℕ} {c a B α₁ δ₁ γ₀ : ℝ} {β : unitInterval}
    (G : SimpleGraph (Fin n))
    (hα₁ : 0 < α₁) (hδ₁ : 0 < δ₁) (hγ₀ : 0 < γ₀) (hB_pos : 0 < B)
    (h3 : 3 ≤ n) (hc0 : 0 < c) (hc_half : c < 1 / 2)
    (hsl : α₁ * c ≤ (k : ℝ) / (n : ℝ)) (hcs : δ₁ * c ≤ c - (k : ℝ) / (n : ℝ))
    (hβh : γ₀ ≤ 1 - (β : ℝ))
    (hc_sqrt1 : 1 ≤ c * Real.sqrt (n : ℝ))
    (hcn_big : max 6 (max (4 / δ₁) (2 / α₁)) ≤ c * (n : ℝ))
    (haβ4 : 4 ≤ a * (β : ℝ) / Real.log (n : ℝ))
    (ha_pos : 0 < a)
    (hs2n : 2 / min (Real.log 2 * ((α₁ / 2) * (δ₁ / 2) * (1 / 2) * γ₀ ^ B) / 2) (1 / 3) ≤
      ((k : ℝ) / (n : ℝ)) ^ 2 * (n : ℝ) / Real.log (n : ℝ))
    (hlog_big : max (Real.log (2 * Real.exp 1) / 2)
      (-(2 / 3 : ℝ) * Real.log ((α₁ / 2) * (δ₁ / 2) * (1 / 2) * γ₀ ^ B)) ≤ Real.log (n : ℝ))
    (hn_big : (2 + 2 / δ₁) / (2 * ((1 / 4 : ℝ) * γ₀ ^ B)) < (n : ℝ))
    (hG1 : HasEdgeExpansion (G.induce (chungLuCentral n c : Set (Fin n))) a 0)
    (hG2c : avgDeg G (chungLuCentral n c)ᶜ ≤ B) :
    expectedInfectedRand G β Finset.univ k >
      expectedInfectedRand G β (chungLuCentral n c) k := by
  classical
  set s : ℝ := (k : ℝ) / (n : ℝ)
  set C : Finset (Fin n) := chungLuCentral n c
  set r : ℕ := C.card
  set c' : ℝ := (r : ℝ) / (n : ℝ)
  set K₁ : ℝ := (α₁ / 2) * (δ₁ / 2) * (1 / 2) * γ₀ ^ B
  set K₂ : ℝ := (1 / 4 : ℝ) * γ₀ ^ B
  set K₃ : ℝ := min (Real.log 2 * K₁ / 2) (1 / 3 : ℝ)
  set q : ℝ := s * (c' - s) * (1 - c') * (1 - (β : ℝ)) ^ B / (2 * c')
  have hK₁_pos : 0 < K₁ := by positivity
  have hK₂_pos : 0 < K₂ := by positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK₃_pos : 0 < K₃ := lt_min (by positivity) (by norm_num)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := one_le_log_of_three_le h3
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith only [hlog1]
  have h1mb_pos : 0 < 1 - (β : ℝ) := lt_of_lt_of_le hγ₀ hβh
  have h1mb_le1 : 1 - (β : ℝ) ≤ 1 := by linarith only [unitInterval.nonneg β]
  have hβ_lt1 : (β : ℝ) < 1 := by linarith only [h1mb_pos]
  have hsc : s ≤ c := by
    have hpos : 0 < δ₁ * c := mul_pos hδ₁ hc0
    linarith only [hcs, hpos]
  have hr_eq : r = Nat.floor (c * (n : ℝ)) :=
    card_chungLuCentral hc0.le (by linarith only [hc_half])
  have hcn_ge6 : 6 ≤ c * (n : ℝ) := le_trans (le_max_left _ _) hcn_big
  have hcn_geδ : 4 / δ₁ ≤ c * (n : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hcn_big
  have hcn_geα : 2 / α₁ ≤ c * (n : ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hcn_big
  have hr_hi : (r : ℝ) ≤ c * (n : ℝ) := by
    rw [hr_eq]; exact Nat.floor_le (mul_nonneg hc0.le hn_pos.le)
  have hr_lo : c * (n : ℝ) - 1 < (r : ℝ) := by
    rw [hr_eq]; exact Nat.sub_one_lt_floor (c * (n : ℝ))
  have hc'_le : c' ≤ c := (div_le_iff₀ hn_pos).mpr hr_hi
  have hinv_n_le_half : (1 : ℝ) / (n : ℝ) ≤ (1 / 2 : ℝ) * c := by
    rw [div_le_iff₀ hn_pos]; linarith only [hcn_ge6]
  have hinv_n_le_δ : (1 : ℝ) / (n : ℝ) ≤ (δ₁ / 2) * c := by
    rw [div_le_iff₀ hn_pos]
    have hmul : 4 ≤ δ₁ * (c * (n : ℝ)) := (div_le_iff₀' hδ₁).mp hcn_geδ
    linarith only [hmul]
  have hc'_gt : c - 1 / (n : ℝ) < c' := by
    have hdiv := div_lt_div_of_pos_right hr_lo hn_pos
    rw [sub_div, mul_div_cancel_right₀ _ hn_pos.ne'] at hdiv
    exact hdiv
  have hc'_lo : (1 / 2 : ℝ) * c ≤ c' := by linarith only [hc'_gt, hinv_n_le_half]
  have hc'_pos : 0 < c' := by linarith only [hc'_lo, hc0]
  have hc's_lo : (δ₁ / 2) * c ≤ c' - s := by linarith only [hc'_gt, hinv_n_le_δ, hcs]
  have hc's_pos : 0 < c' - s := lt_of_lt_of_le (mul_pos (by positivity) hc0) hc's_lo
  have h1mc'_lo : (1 / 2 : ℝ) ≤ 1 - c' := by linarith only [hc'_le, hc_half]
  have hsn_pos : 0 < s := lt_of_lt_of_le (mul_pos hα₁ hc0) hsl
  have hk2 : 2 ≤ k := by
    have h2r : (2 : ℝ) ≤ (k : ℝ) := by
      have h1 : 2 ≤ α₁ * (c * (n : ℝ)) := (div_le_iff₀' hα₁).mp hcn_geα
      have h2 : α₁ * c * (n : ℝ) ≤ (k : ℝ) := (le_div_iff₀ hn_pos).mp hsl
      linarith only [h1, h2]
    exact_mod_cast h2r
  have hk_pos : 0 < k := by omega
  have hkC : k < r := by
    have hlt : (k : ℝ) < (r : ℝ) :=
      (div_lt_div_iff_of_pos_right hn_pos).mp (by linarith only [hc's_pos])
    exact_mod_cast hlt
  have hCn : r < n := by
    have hlt : (r : ℝ) < (n : ℝ) := (div_lt_one hn_pos).mp (by linarith only [hc'_le, hc_half])
    exact_mod_cast hlt
  have hq_pos : 0 < q := by
    dsimp only [q]
    have hpow : 0 < (1 - (β : ℝ)) ^ B := Real.rpow_pos_of_pos h1mb_pos B
    positivity
  have hq_lt3 : q < 1 / 3 := by
    have hpow1 : (1 - (β : ℝ)) ^ B ≤ 1 := Real.rpow_le_one h1mb_pos.le h1mb_le1 hB_pos.le
    have hnum : s * (c' - s) * (1 - c') * (1 - (β : ℝ)) ^ B ≤ s * c' := by
      have h2 : (c' - s) * (1 - c') ≤ c' * 1 :=
        mul_le_mul (by linarith only [hsn_pos]) (by linarith only [hc'_pos])
          (by linarith only [h1mc'_lo]) hc'_pos.le
      have h3' : s * (c' - s) * (1 - c') ≤ s * c' := by
        rw [mul_assoc]
        simpa [mul_one] using mul_le_mul_of_nonneg_left h2 hsn_pos.le
      have h4 : s * (c' - s) * (1 - c') * (1 - (β : ℝ)) ^ B ≤ s * (c' - s) * (1 - c') * 1 :=
        mul_le_mul_of_nonneg_left hpow1
          (mul_nonneg (mul_nonneg hsn_pos.le hc's_pos.le) (by linarith only [h1mc'_lo]))
      linarith only [h3', h4]
    have hq_le : q ≤ s / 2 := by
      dsimp only [q]
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      linarith only [hnum]
    linarith only [hq_le, hsc, hc_half]
  have hq_lo : K₁ * c ≤ q := by
    have hpow_ge : γ₀ ^ B ≤ (1 - (β : ℝ)) ^ B := Real.rpow_le_rpow hγ₀.le hβh hB_pos.le
    have hnum_ge : (α₁ * c) * ((δ₁ / 2) * c) * (1 / 2) * γ₀ ^ B ≤
        s * (c' - s) * (1 - c') * (1 - (β : ℝ)) ^ B := by
      have h1 := mul_le_mul hsl hc's_lo (mul_nonneg (by positivity) hc0.le) hsn_pos.le
      have h2 := mul_le_mul h1 h1mc'_lo (by norm_num) (mul_nonneg hsn_pos.le hc's_pos.le)
      exact mul_le_mul h2 hpow_ge (Real.rpow_nonneg hγ₀.le B)
        (mul_nonneg (mul_nonneg hsn_pos.le hc's_pos.le) (by linarith only [h1mc'_lo]))
    have hden_le : 2 * c' ≤ 2 * c := by linarith only [hc'_le]
    calc
      K₁ * c
          = ((α₁ * c) * ((δ₁ / 2) * c) * (1 / 2) * γ₀ ^ B) / (2 * c) := by
            dsimp only [K₁]; field_simp [hc0.ne']
      _ ≤ ((α₁ * c) * ((δ₁ / 2) * c) * (1 / 2) * γ₀ ^ B) / (2 * c') :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
      _ ≤ q := div_le_div_of_nonneg_right hnum_ge (by positivity)
  have h2e_le_q : 2 * Real.exp 1 * (1 - (β : ℝ)) ^ a ≤ q := by
    have hlhs_pos : 0 < 2 * Real.exp 1 * (1 - (β : ℝ)) ^ a :=
      mul_pos (mul_pos two_pos (Real.exp_pos 1)) (Real.rpow_pos_of_pos h1mb_pos _)
    rw [← Real.log_le_log_iff hlhs_pos hq_pos, Real.log_mul (by positivity)
      (Real.rpow_pos_of_pos h1mb_pos _).ne', Real.log_rpow h1mb_pos]
    have hlog1mb : Real.log (1 - (β : ℝ)) ≤ -(β : ℝ) := by
      linarith only [Real.log_le_sub_one_of_pos h1mb_pos]
    have haβ_ge : 4 * Real.log (n : ℝ) ≤ a * (β : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right haβ4 hlog_pos.le
      rwa [div_mul_cancel₀ _ hlog_pos.ne'] at h1
    have hlog2e_le : Real.log (2 * Real.exp 1) ≤ 2 * Real.log (n : ℝ) := by
      have h1 := le_trans (le_max_left _ _) hlog_big
      linarith only [h1]
    have hlogK1_ge : -(3 / 2 : ℝ) * Real.log (n : ℝ) ≤ Real.log K₁ := by
      have h1 := le_trans (le_max_right _ _) hlog_big
      linarith only [h1]
    have hlogc_ge : -(1 / 2 : ℝ) * Real.log (n : ℝ) ≤ Real.log c := by
      have hlog_prod : 0 ≤ Real.log (c * Real.sqrt (n : ℝ)) := Real.log_nonneg hc_sqrt1
      rw [Real.log_mul hc0.ne' (Real.sqrt_pos.mpr hn_pos).ne', Real.log_sqrt hn_pos.le] at hlog_prod
      linarith only [hlog_prod]
    have hlogq_ge : -(2 : ℝ) * Real.log (n : ℝ) ≤ Real.log q := by
      have h1 : -(2 : ℝ) * Real.log (n : ℝ) ≤ Real.log K₁ + Real.log c := by
        linarith only [hlogK1_ge, hlogc_ge]
      rw [← Real.log_mul hK₁_pos.ne' hc0.ne'] at h1
      exact h1.trans (Real.log_le_log (mul_pos hK₁_pos hc0) hq_lo)
    have hterm : a * Real.log (1 - (β : ℝ)) ≤ -(a * (β : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hlog1mb ha_pos.le
      linarith only [h1]
    linarith only [hlog2e_le, hterm, haβ_ge, hlogq_ge]
  have hexp_q : HasEdgeExpansion (G.induce (C : Set (Fin n))) a q :=
    hasEdgeExpansion_of_zero hG1 hq_pos.le (by linarith only [hq_lt3])
  have hlarge_raw := expectedInfectedRand_sub_ge_of_largeBeta G β hk_pos hkC
    (by simpa only [Fintype.card_fin] using hCn) hexp_q hq_pos hq_lt3 hβ_lt1
  dsimp only at hlarge_raw
  simp only [Fintype.card_fin] at hlarge_raw
  have hs2n_ge : 2 * Real.log (n : ℝ) ≤ K₃ * (s ^ 2 * (n : ℝ)) := by
    have h1 : 2 / K₃ * Real.log (n : ℝ) ≤ s ^ 2 * (n : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hs2n hlog_pos.le
      rwa [div_mul_cancel₀ _ hlog_pos.ne'] at hmul
    have h2 := mul_le_mul_of_nonneg_left h1 hK₃_pos.le
    rwa [← mul_assoc, mul_div_cancel₀ _ hK₃_pos.ne'] at h2
  have hqr_ge : 2 * Real.log (n : ℝ) ≤ Real.log 2 * q * (r : ℝ) := by
    have hq_ge_s : K₁ * s ≤ q := le_trans (mul_le_mul_of_nonneg_left hsc hK₁_pos.le) hq_lo
    have hr_ge_s : (1 / 2 : ℝ) * s * (n : ℝ) ≤ (r : ℝ) := by
      have h1 : (1 / 2 : ℝ) * c * (n : ℝ) ≤ (r : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right hc'_lo hn_pos.le
        dsimp only [c'] at hmul
        rwa [div_mul_cancel₀ _ hn_pos.ne'] at hmul
      have h2 : (1 / 2 : ℝ) * s * (n : ℝ) ≤ (1 / 2 : ℝ) * c * (n : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsc (by norm_num)) hn_pos.le
      exact h2.trans h1
    calc
      2 * Real.log (n : ℝ)
          ≤ K₃ * (s ^ 2 * (n : ℝ)) := hs2n_ge
      _ ≤ (Real.log 2 * K₁ / 2) * (s ^ 2 * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ = Real.log 2 * (K₁ * s) * ((1 / 2 : ℝ) * s * (n : ℝ)) := by ring
      _ ≤ Real.log 2 * q * (r : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hq_ge_s hlog2_pos.le) hr_ge_s
            (by positivity) (by positivity)
  have hck_ge : 2 * Real.log (n : ℝ) ≤ 2 * c' * (k : ℝ) / 3 := by
    have hc'_ge_s : (1 / 2 : ℝ) * s ≤ c' := by linarith only [hc'_lo, hsc]
    have hk_eq : (k : ℝ) = s * (n : ℝ) := by
      dsimp only [s]; exact (div_mul_cancel₀ _ hn_pos.ne').symm
    calc
      2 * Real.log (n : ℝ)
          ≤ K₃ * (s ^ 2 * (n : ℝ)) := hs2n_ge
      _ ≤ (1 / 3 : ℝ) * (s ^ 2 * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = 2 * ((1 / 2 : ℝ) * s) * (s * (n : ℝ)) / 3 := by ring
      _ ≤ 2 * c' * (k : ℝ) / 3 := by
          rw [← hk_eq]
          have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc'_ge_s two_pos.le)
            (Nat.cast_nonneg (α := ℝ) k)
          linarith only [h1]
  have hrho_pow_le : expandRho a q β ^ r ≤ ((n : ℝ) ^ 2)⁻¹ := by
    calc
      expandRho a q β ^ r
          ≤ Real.exp (-(Real.log 2) * q * (r : ℝ)) :=
        expandRho_pow_le_exp_of_two_mul_le hq_pos h2e_le_q r
      _ ≤ Real.exp (-(2 * Real.log (n : ℝ))) := Real.exp_le_exp.mpr (by linarith only [hqr_ge])
      _ = ((n : ℝ) ^ 2)⁻¹ := exp_neg_two_mul_log (by omega)
  have hexp_ck_le : Real.exp (-(2 * c' * (k : ℝ) / 3)) ≤ ((n : ℝ) ^ 2)⁻¹ := by
    calc
      Real.exp (-(2 * c' * (k : ℝ) / 3))
          ≤ Real.exp (-(2 * Real.log (n : ℝ))) := Real.exp_le_exp.mpr (by linarith only [hck_ge])
      _ = ((n : ℝ) ^ 2)⁻¹ := exp_neg_two_mul_log (by omega)
  have hratio_le : c' / (c' - s) ≤ 2 / δ₁ := by
    calc
      c' / (c' - s) ≤ c / ((δ₁ / 2) * c) :=
        div_le_div₀ hc0.le hc'_le (mul_pos (by positivity) hc0) hc's_lo
      _ = 2 / δ₁ := by field_simp [hc0.ne', hδ₁.ne']
  have hq_cancel : (c' / (c' - s)) * q * (n : ℝ) =
      (1 / 2 : ℝ) * s * (1 - c') * (1 - (β : ℝ)) ^ B * (n : ℝ) := by
    dsimp only [q]
    field_simp [hc'_pos.ne', hc's_pos.ne']
  have hpow_b_ge : (1 - (β : ℝ)) ^ B ≤ (1 - (β : ℝ)) ^ avgDeg G Cᶜ :=
    Real.rpow_le_rpow_of_exponent_ge h1mb_pos h1mb_le1 hG2c
  have hlead_ge : 2 * K₂ ≤
      s * (1 - c') * (1 - (β : ℝ)) ^ avgDeg G Cᶜ * (n : ℝ) - (c' / (c' - s)) * q * (n : ℝ) := by
    have h1mc'_nn : 0 ≤ 1 - c' := by linarith only [h1mc'_lo]
    have h1 : (1 / 2 : ℝ) * s * (1 - c') * (1 - (β : ℝ)) ^ B * (n : ℝ) ≤
        s * (1 - c') * (1 - (β : ℝ)) ^ avgDeg G Cᶜ * (n : ℝ) - (c' / (c' - s)) * q * (n : ℝ) := by
      rw [hq_cancel]
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow_b_ge (mul_nonneg hsn_pos.le h1mc'_nn)) hn_pos.le
      linarith only [hmul]
    have hpow_γ : γ₀ ^ B ≤ (1 - (β : ℝ)) ^ B := Real.rpow_le_rpow hγ₀.le hβh hB_pos.le
    have hsn_n_ge2 : (2 : ℝ) ≤ s * (n : ℝ) := by
      dsimp only [s]
      rw [div_mul_cancel₀ _ hn_pos.ne']
      exact_mod_cast hk2
    have h2 : 2 * K₂ ≤ (1 / 2 : ℝ) * s * (1 - c') * (1 - (β : ℝ)) ^ B * (n : ℝ) := by
      have hA : (1 / 2 : ℝ) * γ₀ ^ B ≤ (1 - c') * (1 - (β : ℝ)) ^ B :=
        mul_le_mul h1mc'_lo hpow_γ (Real.rpow_nonneg hγ₀.le B) h1mc'_nn
      have hB' : (1 / 2 : ℝ) * 2 * ((1 / 2 : ℝ) * γ₀ ^ B) ≤
          (1 / 2 : ℝ) * (s * (n : ℝ)) * ((1 - c') * (1 - (β : ℝ)) ^ B) :=
        mul_le_mul (by linarith only [hsn_n_ge2]) hA (by positivity)
          (mul_nonneg (by norm_num) (mul_nonneg hsn_pos.le hn_pos.le))
      have hK2_eq : 2 * K₂ = (1 / 2 : ℝ) * 2 * ((1 / 2 : ℝ) * γ₀ ^ B) := by
        dsimp only [K₂]; ring
      linarith only [hB', hK2_eq]
    exact h2.trans h1
  have herr_lt : (1 + c' / (c' - s)) * (n : ℝ) * expandRho a q β ^ r +
      (n : ℝ) * Real.exp (-(2 * c' * (k : ℝ) / 3)) < 2 * K₂ := by
    have h1 : (1 + c' / (c' - s)) * (n : ℝ) * expandRho a q β ^ r ≤
        (1 + 2 / δ₁) * (n : ℝ) * ((n : ℝ) ^ 2)⁻¹ := by
      have hA : (1 + c' / (c' - s)) * (n : ℝ) ≤ (1 + 2 / δ₁) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith only [hratio_le]) hn_pos.le
      exact mul_le_mul hA hrho_pow_le (pow_nonneg (expandRho_nonneg _ hq_pos.le _) r)
        (by positivity)
    have h2 : (n : ℝ) * Real.exp (-(2 * c' * (k : ℝ) / 3)) ≤ (n : ℝ) * ((n : ℝ) ^ 2)⁻¹ :=
      mul_le_mul_of_nonneg_left hexp_ck_le hn_pos.le
    have hsum : (1 + 2 / δ₁) * (n : ℝ) * ((n : ℝ) ^ 2)⁻¹ + (n : ℝ) * ((n : ℝ) ^ 2)⁻¹ =
        (2 + 2 / δ₁) / (n : ℝ) := by
      field_simp [hn_pos.ne']
      ring
    have hlt : (2 + 2 / δ₁) / (n : ℝ) < 2 * K₂ := by
      rw [div_lt_iff₀ hn_pos]
      have h3' := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * K₂)).mp hn_big
      linarith only [h3']
    linarith only [h1, h2, hsum, hlt]
  dsimp only [c', s, r] at hlead_ge herr_lt
  linarith only [hlarge_raw, hlead_ge, herr_lt]

private lemma chungLu_deterministic_smallBeta {n k : ℕ} {c a B α₁ δ₁ : ℝ}
    (G : SimpleGraph (Fin n))
    (hα₁ : 0 < α₁) (hδ₁ : 0 < δ₁) (hB_pos : 0 < B)
    (h3 : 3 ≤ n) (hc0 : 0 < c) (hc_half : c < 1 / 2)
    (hsl : α₁ * c ≤ (k : ℝ) / (n : ℝ)) (hcs : δ₁ * c ≤ c - (k : ℝ) / (n : ℝ))
    (hcn_big : max 6 (max (4 / δ₁) (2 / α₁)) ≤ c * (n : ℝ))
    (ha_big : 2 * B / δ₁ < a)
    (hG1 : HasEdgeExpansion (G.induce (chungLuCentral n c : Set (Fin n))) a 0)
    (hG2u : avgDeg G Finset.univ ≤ B) :
    1 ≤ k ∧ k ≤ (chungLuCentral n c).card ∧
      ∃ β₁ : unitInterval, (β₁ : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
        expectedInfectedRand G β₁ (chungLuCentral n c) k >
          expectedInfectedRand G β₁ Finset.univ k := by
  set s : ℝ := (k : ℝ) / (n : ℝ)
  set C : Finset (Fin n) := chungLuCentral n c
  set r : ℕ := C.card
  set c' : ℝ := (r : ℝ) / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have ha_pos : 0 < a := lt_of_lt_of_le (by positivity : (0 : ℝ) < 2 * B / δ₁) ha_big.le
  have hr_eq : r = Nat.floor (c * (n : ℝ)) :=
    card_chungLuCentral hc0.le (by linarith only [hc_half])
  have hcn_ge6 : 6 ≤ c * (n : ℝ) := le_trans (le_max_left _ _) hcn_big
  have hcn_geδ : 4 / δ₁ ≤ c * (n : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hcn_big
  have hcn_geα : 2 / α₁ ≤ c * (n : ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hcn_big
  have hr_hi : (r : ℝ) ≤ c * (n : ℝ) := by
    rw [hr_eq]; exact Nat.floor_le (mul_nonneg hc0.le hn_pos.le)
  have hr_lo : c * (n : ℝ) - 1 < (r : ℝ) := by
    rw [hr_eq]; exact Nat.sub_one_lt_floor (c * (n : ℝ))
  have hc'_le : c' ≤ c := (div_le_iff₀ hn_pos).mpr hr_hi
  have hinv_n_le_half : (1 : ℝ) / (n : ℝ) ≤ (1 / 2 : ℝ) * c := by
    rw [div_le_iff₀ hn_pos]; linarith only [hcn_ge6]
  have hinv_n_le_δ : (1 : ℝ) / (n : ℝ) ≤ (δ₁ / 2) * c := by
    rw [div_le_iff₀ hn_pos]
    have hmul : 4 ≤ δ₁ * (c * (n : ℝ)) := (div_le_iff₀' hδ₁).mp hcn_geδ
    linarith only [hmul]
  have hc'_gt : c - 1 / (n : ℝ) < c' := by
    have hdiv := div_lt_div_of_pos_right hr_lo hn_pos
    rw [sub_div, mul_div_cancel_right₀ _ hn_pos.ne'] at hdiv
    exact hdiv
  have hc'_pos : 0 < c' := by linarith only [hc'_gt, hinv_n_le_half, hc0]
  have hc's_lo : (δ₁ / 2) * c ≤ c' - s := by linarith only [hc'_gt, hinv_n_le_δ, hcs]
  have hc's_pos : 0 < c' - s := lt_of_lt_of_le (mul_pos (by positivity) hc0) hc's_lo
  have hk2 : 2 ≤ k := by
    have h2r : (2 : ℝ) ≤ (k : ℝ) := by
      have h1 : 2 ≤ α₁ * (c * (n : ℝ)) := (div_le_iff₀' hα₁).mp hcn_geα
      have h2 : α₁ * c * (n : ℝ) ≤ (k : ℝ) := (le_div_iff₀ hn_pos).mp hsl
      linarith only [h1, h2]
    exact_mod_cast h2r
  have hkC : k < r := by
    have hlt : (k : ℝ) < (r : ℝ) :=
      (div_lt_div_iff_of_pos_right hn_pos).mp (by linarith only [hc's_pos])
    exact_mod_cast hlt
  have hr3 : 3 ≤ r := by omega
  have havgC_ge : a ≤ avgDeg G C := by
    have hcard_coe : Fintype.card (C : Set (Fin n)) = r := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    have h2C : 2 ≤ Fintype.card (C : Set (Fin n)) := by omega
    have hqm : (0 : ℝ) * (Fintype.card (C : Set (Fin n)) : ℝ) <
        ((Fintype.card (C : Set (Fin n)) / 2 : ℕ) : ℝ) := by
      rw [zero_mul, hcard_coe]
      exact_mod_cast (by omega : 0 < r / 2)
    have hdeg_ind := avgDeg_ge_of_hasEdgeExpansion (G.induce (C : Set (Fin n))) hG1 h2C hqm
    rw [hcard_coe] at hdeg_ind
    have hr_ratio : (1 : ℝ) ≤ 2 * ((r : ℝ) - 1) / ((r : ℝ) + 1) := by
      have hr3r : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr3
      rw [one_le_div (by linarith only [hr3r])]
      linarith only [hr3r]
    have ha_le_ind : a ≤ avgDeg (G.induce (C : Set (Fin n))) Finset.univ := by
      have h1 : a * 1 ≤ a * (2 * ((r : ℝ) - 1) / ((r : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hr_ratio ha_pos.le
      have h2 : a * (2 * ((r : ℝ) - 1) / ((r : ℝ) + 1)) =
          2 * a * ((r : ℝ) - 1) / ((r : ℝ) + 1) := by ring
      linarith only [h1, h2, hdeg_ind]
    exact ha_le_ind.trans (avgDeg_induce_univ_le G C)
  have havg_strict :
      ((Fintype.card (Fin n) : ℝ) - (k : ℝ)) / ((Fintype.card (Fin n) : ℝ) - 1) *
          avgDeg G Finset.univ <
        ((C.card : ℝ) - (k : ℝ)) / ((C.card : ℝ) - 1) * avgDeg G C := by
    simp only [Fintype.card_fin]
    have hlhs : ((n : ℝ) - (k : ℝ)) / ((n : ℝ) - 1) * avgDeg G Finset.univ ≤ B := by
      have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
        have h3r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h3
        linarith only [h3r]
      have hfrac1 : ((n : ℝ) - (k : ℝ)) / ((n : ℝ) - 1) ≤ 1 := by
        rw [div_le_one hn1_pos]
        have h2k : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        linarith only [h2k]
      calc
        ((n : ℝ) - (k : ℝ)) / ((n : ℝ) - 1) * avgDeg G Finset.univ
            ≤ 1 * avgDeg G Finset.univ :=
          mul_le_mul_of_nonneg_right hfrac1 (avgDeg_nonneg G Finset.univ)
        _ = avgDeg G Finset.univ := one_mul _
        _ ≤ B := hG2u
    have hcoeff_C : δ₁ / 2 ≤ ((r : ℝ) - (k : ℝ)) / ((r : ℝ) - 1) := by
      have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
        have hr3r : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr3
        linarith only [hr3r]
      have hrk_pos : (0 : ℝ) < (r : ℝ) - (k : ℝ) := by
        have hkr : (k : ℝ) < (r : ℝ) := by exact_mod_cast hkC
        linarith only [hkr]
      have h1 : ((r : ℝ) - (k : ℝ)) / (r : ℝ) ≤ ((r : ℝ) - (k : ℝ)) / ((r : ℝ) - 1) :=
        div_le_div_of_nonneg_left hrk_pos.le hr1_pos (by linarith only [hr1_pos])
      have h2 : (c' - s) / c' = ((r : ℝ) - (k : ℝ)) / (r : ℝ) := by
        dsimp only [c', s]
        field_simp [hn_pos.ne']
      have h3' : δ₁ / 2 ≤ (c' - s) / c' := by
        calc
          δ₁ / 2 = ((δ₁ / 2) * c) / c := by field_simp [hc0.ne']
          _ ≤ (c' - s) / c' := div_le_div₀ hc's_pos.le hc's_lo hc'_pos hc'_le
      linarith only [h1, h2, h3']
    have hB_lt : B < (δ₁ / 2) * a := by
      have h1 := (div_lt_iff₀ hδ₁).mp ha_big
      linarith only [h1]
    have hrhs : (δ₁ / 2) * a ≤ ((r : ℝ) - (k : ℝ)) / ((r : ℝ) - 1) * avgDeg G C :=
      mul_le_mul hcoeff_C havgC_ge ha_pos.le (by linarith only [hδ₁, hcoeff_C])
    exact lt_of_le_of_lt hlhs (lt_of_lt_of_le hB_lt hrhs)
  obtain ⟨β₀, hβ₀_pos, hsmall⟩ := exists_expectedInfectedRand_gt_of_avgDeg_gt G hk2 hkC havg_strict
  let β₁ : unitInterval := ⟨min (β₀ / 2) (1 / 2),
    le_min (by positivity) (by norm_num),
    le_trans (min_le_right _ _) (by norm_num)⟩
  have hβ₁_mem : (β₁ : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_min (by positivity) (by norm_num),
      lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
  have hβ₁_lt : (β₁ : ℝ) ∈ Set.Ioo (0 : ℝ) β₀ :=
    ⟨hβ₁_mem.1, lt_of_le_of_lt (min_le_left _ _) (by linarith only [hβ₀_pos])⟩
  exact ⟨by omega, hkC.le, β₁, hβ₁_mem, hsmall β₁ hβ₁_lt⟩

end Helpers

/-! ### Corollary 4.3: asymptotic weak switchover on Chung–Lu random graphs -/

section ChungLuSwitchover

/-- Corollary 4.3 (`corollary:CL`): for a sequence of Chung-Lu random graphs sampled from
$\mathcal{CL}(\tau)$ with $\tau \in (2, 3)$, central region $C_n$ of size $\lfloor c_n n \rfloor$,
seed fraction $s_n = k_n / n$ satisfying $s_n = \Theta(c_n)$ and $c_n - s_n = \Theta(c_n)$,
percolation parameter $\beta_n \in (0, 1)$ with $1 - \beta_n = \Theta(1)$, and
$\sqrt{\log n / n} \ll s_n \ll (\beta_n / \log n)^{(\tau - 1)/(3 - \tau)}$, uniform seeding
strictly outperforms central seeding at $\beta_n$ and $G_n$ satisfies the weak switchover property
asymptotically almost surely. -/
theorem chungLu_switchover_aas {τ : ℝ} (hτ : τ ∈ Set.Ioo (2 : ℝ) 3)
    {c : ℕ → ℝ} {k : ℕ → ℕ} {β : ℕ → unitInterval}
    (hc_pos : ∀ᶠ n in Filter.atTop, 0 < c n)
    (hs_ge : ∃ α₁ : ℝ, 0 < α₁ ∧
      ∀ᶠ n in Filter.atTop, α₁ * c n ≤ (k n : ℝ) / (n : ℝ))
    (hcs_ge : ∃ δ₁ : ℝ, 0 < δ₁ ∧
      ∀ᶠ n in Filter.atTop, δ₁ * c n ≤ c n - (k n : ℝ) / (n : ℝ))
    (hβ_pos : ∀ᶠ n in Filter.atTop, 0 < (β n : ℝ))
    (hβ_gap : ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ᶠ n in Filter.atTop, γ₀ ≤ 1 - (β n : ℝ))
    (hs_lo : Filter.Tendsto
      (fun n : ℕ ↦ ((k n : ℝ) / (n : ℝ)) / Real.sqrt (Real.log (n : ℝ) / (n : ℝ)))
      Filter.atTop Filter.atTop)
    (hs_hi : Filter.Tendsto
      (fun n : ℕ ↦ ((k n : ℝ) / (n : ℝ)) /
        (((β n : ℝ) / Real.log (n : ℝ)) ^ ((τ - 1) / (3 - τ))))
      Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun n : ℕ ↦ (powerLawChungLuMeasure n τ).real
        {G : SimpleGraph (Fin n) |
          expectedInfectedRand G (β n) Finset.univ (k n) >
            expectedInfectedRand G (β n) (chungLuCentral n (c n)) (k n) ∧
          IsWeakSwitchover G (chungLuCentral n (c n)) (k n)})
      Filter.atTop (nhds 1) := by
  classical
  obtain ⟨α₁, hα₁, hs_lo_c⟩ := hs_ge
  obtain ⟨δ₁, hδ₁, hcs_lo_c⟩ := hcs_ge
  obtain ⟨γ₀, hγ₀, hβ_hi⟩ := hβ_gap
  set p : ℝ := (3 - τ) / (τ - 1)
  set e : ℝ := (τ - 1) / (3 - τ)
  set L : ℝ := (τ - 1) / (τ - 2)
  set s : ℕ → ℝ := fun n ↦ (k n : ℝ) / (n : ℝ)
  set a : ℕ → ℝ := fun n ↦ chungLuExpansionParam n τ (c n)
  have hτ1 : 1 < τ - 1 := by linarith [hτ.1]
  have hτ2 : 0 < τ - 2 := by linarith [hτ.1]
  have h3τ : 0 < 3 - τ := by linarith [hτ.2]
  have hp_pos : 0 < p := div_pos h3τ (by linarith)
  have he_pos : 0 < e := div_pos (by linarith) h3τ
  have hL_pos : 0 < L := div_pos (by linarith) hτ2
  have hep : e * p = 1 := by
    dsimp only [e, p]
    field_simp [h3τ.ne', show τ - 1 ≠ 0 by linarith]
  -- Step 1: deduce Lemma 4.2 and degree-concentration hypotheses on `c`.
  have hs_le_c : ∀ᶠ n : ℕ in Filter.atTop, s n ≤ c n := by
    filter_upwards [hc_pos, hcs_lo_c] with n hc0 hcs
    have : 0 < δ₁ * c n := mul_pos hδ₁ hc0
    linarith
  have hc_lo : Filter.Tendsto (fun n : ℕ ↦ c n * Real.sqrt (n : ℝ)) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hs_lo
    filter_upwards [hs_le_c, Filter.eventually_ge_atTop 3] with n hsc h3
    have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := one_le_log_of_three_le h3
    have hsqrt_log : (1 : ℝ) ≤ Real.sqrt (Real.log (n : ℝ)) := by
      simpa [Real.sqrt_one] using Real.sqrt_le_sqrt hlog1
    have hsn_nn : 0 ≤ s n := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hrew : s n / Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) =
        (s n * Real.sqrt (n : ℝ)) / Real.sqrt (Real.log (n : ℝ)) := by
      rw [Real.sqrt_div (by linarith), div_div_eq_mul_div]
    rw [hrew]
    calc
      (s n * Real.sqrt (n : ℝ)) / Real.sqrt (Real.log (n : ℝ))
          ≤ s n * Real.sqrt (n : ℝ) :=
        div_le_self (mul_nonneg hsn_nn (Real.sqrt_nonneg _)) hsqrt_log
      _ ≤ c n * Real.sqrt (n : ℝ) :=
        mul_le_mul_of_nonneg_right hsc (Real.sqrt_nonneg _)
  have hc_hi : Filter.Tendsto (fun n : ℕ ↦ c n * (Real.log (n : ℝ)) ^ e)
      Filter.atTop (nhds 0) := by
    have hrhs : Filter.Tendsto
        (fun n : ℕ ↦ (1 / α₁) * (s n / (((β n : ℝ) / Real.log (n : ℝ)) ^ e)))
        Filter.atTop (nhds 0) := by
      simpa [mul_zero] using hs_hi.const_mul (1 / α₁)
    refine squeeze_zero' ?_ ?_ hrhs
    · filter_upwards [hc_pos, Filter.eventually_ge_atTop 2] with n hc0 h2
      have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast h2)
      exact mul_nonneg hc0.le (Real.rpow_nonneg hlog.le e)
    · filter_upwards [hc_pos, hs_lo_c, hβ_pos, Filter.eventually_ge_atTop 2] with n hc0 hsl hβp h2
      have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast h2)
      have hβ1 : (β n : ℝ) ≤ 1 := unitInterval.le_one _
      have hfrac : (β n : ℝ) / Real.log (n : ℝ) ≤ 1 / Real.log (n : ℝ) :=
        div_le_div_of_nonneg_right hβ1 hlog.le
      have hpow_le : ((β n : ℝ) / Real.log (n : ℝ)) ^ e ≤ (1 / Real.log (n : ℝ)) ^ e :=
        Real.rpow_le_rpow (div_nonneg hβp.le hlog.le) hfrac he_pos.le
      have hpow_pos : 0 < ((β n : ℝ) / Real.log (n : ℝ)) ^ e :=
        Real.rpow_pos_of_pos (div_pos hβp hlog) e
      have hinv_eq : (Real.log (n : ℝ)) ^ e = ((1 / Real.log (n : ℝ)) ^ e)⁻¹ := by
        rw [one_div, Real.inv_rpow hlog.le, inv_inv]
      have h1 : c n * (Real.log (n : ℝ)) ^ e ≤ c n / (((β n : ℝ) / Real.log (n : ℝ)) ^ e) := by
        rw [hinv_eq, ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_left hc0.le hpow_pos hpow_le
      have h2' : c n ≤ (1 / α₁) * s n := by
        rw [one_div, inv_mul_eq_div, le_div_iff₀' hα₁]
        exact hsl
      calc
        c n * (Real.log (n : ℝ)) ^ e
            ≤ c n / (((β n : ℝ) / Real.log (n : ℝ)) ^ e) := h1
        _ ≤ ((1 / α₁) * s n) / (((β n : ℝ) / Real.log (n : ℝ)) ^ e) :=
          div_le_div_of_nonneg_right h2' hpow_pos.le
        _ = (1 / α₁) * (s n / (((β n : ℝ) / Real.log (n : ℝ)) ^ e)) := mul_div_assoc _ _ _
  have hc_zero : Filter.Tendsto c Filter.atTop (nhds 0) := by
    refine squeeze_zero' ?_ ?_ hc_hi
    · filter_upwards [hc_pos] with n hc0; exact hc0.le
    · filter_upwards [hc_pos, Filter.eventually_ge_atTop 3] with n hc0 h3
      have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := one_le_log_of_three_le h3
      have hpow1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ e := Real.one_le_rpow hlog1 he_pos.le
      calc
        c n = c n * 1 := (mul_one _).symm
        _ ≤ c n * (Real.log (n : ℝ)) ^ e := mul_le_mul_of_nonneg_left hpow1 hc0.le
  have hc_mem : ∀ᶠ n : ℕ in Filter.atTop, c n ∈ Set.Ioc (0 : ℝ) 1 := by
    filter_upwards [hc_pos, hc_zero.eventually (Iio_mem_nhds zero_lt_one)] with n hc0 hc1
    exact ⟨hc0, hc1.le⟩
  have hc_nonneg : ∀ᶠ n : ℕ in Filter.atTop, 0 ≤ c n := hc_pos.mono fun _ h ↦ h.le
  have hE₁ := chungLu_hasEdgeExpansion_aas hτ hc_mem hc_lo hc_hi
  obtain ⟨B, hB_pos, hE₂⟩ := chungLu_avgDeg_le_aas hτ hc_nonneg hc_zero
  -- Step 2: asymptotic deterministic bounds.
  have hcn_top : Filter.Tendsto (fun n : ℕ ↦ c n * (n : ℝ)) Filter.atTop Filter.atTop := by
    have hprod := hc_lo.atTop_mul_atTop₀
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    refine hprod.congr' (Filter.Eventually.of_forall fun n ↦ ?_)
    dsimp only [Function.comp_def]
    rw [mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg n)]
  have haβ_log_top : Filter.Tendsto
      (fun n : ℕ ↦ a n * (β n : ℝ) / Real.log (n : ℝ)) Filter.atTop Filter.atTop := by
    set u : ℕ → ℝ := fun n ↦ c n / (((β n : ℝ) / Real.log (n : ℝ)) ^ e)
    have hu_zero : Filter.Tendsto u Filter.atTop (nhds 0) := by
      have hrhs : Filter.Tendsto
          (fun n : ℕ ↦ (1 / α₁) * (s n / (((β n : ℝ) / Real.log (n : ℝ)) ^ e)))
          Filter.atTop (nhds 0) := by
        simpa [mul_zero] using hs_hi.const_mul (1 / α₁)
      refine squeeze_zero' ?_ ?_ hrhs
      · filter_upwards [hc_pos, hβ_pos, Filter.eventually_ge_atTop 2] with n hc0 hβp h2
        have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast h2)
        exact div_nonneg hc0.le (Real.rpow_nonneg (div_nonneg hβp.le hlog.le) e)
      · filter_upwards [hs_lo_c, hβ_pos, Filter.eventually_ge_atTop 2] with n hsl hβp h2
        have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast h2)
        have hpow_pos : 0 < ((β n : ℝ) / Real.log (n : ℝ)) ^ e :=
          Real.rpow_pos_of_pos (div_pos hβp hlog) e
        have h2' : c n ≤ (1 / α₁) * s n := by
          rw [one_div, inv_mul_eq_div, le_div_iff₀' hα₁]
          exact hsl
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right h2' hpow_pos.le
    have hup_zero : Filter.Tendsto (fun n : ℕ ↦ (u n) ^ p) Filter.atTop (nhds 0) := by
      simpa [Real.zero_rpow hp_pos.ne'] using hu_zero.rpow_const (Or.inr hp_pos.le)
    have hup_pos : ∀ᶠ n : ℕ in Filter.atTop, 0 < (u n) ^ p := by
      filter_upwards [hc_pos, hβ_pos, Filter.eventually_ge_atTop 2] with n hc0 hβp h2
      have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast h2)
      exact Real.rpow_pos_of_pos (div_pos hc0 (Real.rpow_pos_of_pos (div_pos hβp hlog) e)) p
    have hinv_up : Filter.Tendsto (fun n : ℕ ↦ ((u n) ^ p)⁻¹) Filter.atTop Filter.atTop :=
      Filter.Tendsto.inv_tendsto_nhdsGT_zero
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hup_zero hup_pos)
    have hcp_top : Filter.Tendsto
        (fun n : ℕ ↦ (c n) ^ (-p) * ((β n : ℝ) / Real.log (n : ℝ))) Filter.atTop Filter.atTop := by
      refine hinv_up.congr' ?_
      filter_upwards [hc_pos, hβ_pos, Filter.eventually_ge_atTop 2] with n hc0 hβp h2
      have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast h2)
      have hbl_pos : 0 < (β n : ℝ) / Real.log (n : ℝ) := div_pos hβp hlog
      dsimp only [u]
      rw [Real.div_rpow hc0.le (Real.rpow_nonneg hbl_pos.le e) p,
        ← Real.rpow_mul hbl_pos.le, hep, Real.rpow_one, inv_div, div_eq_mul_inv,
        ← Real.rpow_neg hc0.le, mul_comm]
    have hcoeff : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) / (4 * chungLuTotalWeight n τ))
        Filter.atTop (nhds ((4 * L)⁻¹)) := by
      have h1 : Filter.Tendsto (fun n : ℕ ↦ (4 * (chungLuTotalWeight n τ / (n : ℝ)))⁻¹)
          Filter.atTop (nhds ((4 * L)⁻¹)) :=
        ((tendsto_chungLuTotalWeight_div hτ).const_mul 4).inv₀ (by positivity)
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n h1n
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hn0]
    refine (Filter.Tendsto.pos_mul_atTop (by positivity) hcoeff hcp_top).congr' ?_
    refine Filter.Eventually.of_forall fun n ↦ ?_
    dsimp only [a]
    rw [chungLuExpansionParam_def]
    ring
  have ha_top : Filter.Tendsto a Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono' Filter.atTop ?_ haβ_log_top
    filter_upwards [hc_pos, hβ_pos, Filter.eventually_ge_atTop 3] with n hc0 hβp h3
    have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := one_le_log_of_three_le h3
    have hβ1 : (β n : ℝ) ≤ 1 := unitInterval.le_one _
    have hD_pos : 0 < chungLuTotalWeight n τ := chungLuTotalWeight_pos (by omega) τ
    have ha_nn : 0 ≤ a n := by
      dsimp only [a]
      rw [chungLuExpansionParam_def]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg hc0.le _)
    have hfrac : (β n : ℝ) / Real.log (n : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    calc
      a n * (β n : ℝ) / Real.log (n : ℝ)
          = a n * ((β n : ℝ) / Real.log (n : ℝ)) := mul_div_assoc _ _ _
      _ ≤ a n * 1 := mul_le_mul_of_nonneg_left hfrac ha_nn
      _ = a n := mul_one _
  have hs2n_log_top : Filter.Tendsto
      (fun n : ℕ ↦ (s n) ^ 2 * (n : ℝ) / Real.log (n : ℝ)) Filter.atTop Filter.atTop := by
    refine (hs_lo.atTop_mul_atTop₀ hs_lo).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with n h2
    have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast h2)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_mul_div_comm, ← sq, Real.mul_self_sqrt (div_nonneg hlog.le hn_pos.le),
      div_div_eq_mul_div]
  have hlog_top : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  let K₁ : ℝ := (α₁ / 2) * (δ₁ / 2) * (1 / 2) * γ₀ ^ B
  let K₂ : ℝ := (1 / 4 : ℝ) * γ₀ ^ B
  let K₃ : ℝ := min (Real.log 2 * K₁ / 2) (1 / 3 : ℝ)
  -- Combine events `E₁ n ∩ E₂ n` and prove inclusion into the target event eventually.
  let E₁ : ∀ n : ℕ, Set (SimpleGraph (Fin n)) := fun n ↦
    {G | HasEdgeExpansion (G.induce (chungLuCentral n (c n) : Set (Fin n))) (a n) 0}
  let E₂ : ∀ n : ℕ, Set (SimpleGraph (Fin n)) := fun n ↦
    {G | avgDeg G Finset.univ ≤ B ∧ avgDeg G (chungLuCentral n (c n))ᶜ ≤ B}
  let Target : ∀ n : ℕ, Set (SimpleGraph (Fin n)) := fun n ↦
    {G | expectedInfectedRand G (β n) Finset.univ (k n) >
          expectedInfectedRand G (β n) (chungLuCentral n (c n)) (k n) ∧
        IsWeakSwitchover G (chungLuCentral n (c n)) (k n)}
  have hcomb_lim : Filter.Tendsto
      (fun n : ℕ ↦
        (powerLawChungLuMeasure n τ).real (E₁ n) + (powerLawChungLuMeasure n τ).real (E₂ n) - 1)
      Filter.atTop (nhds 1) := by
    have hlim := (hE₁.add hE₂).sub (tendsto_const_nhds (x := (1 : ℝ)))
    simpa only [add_sub_cancel_right] using hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hcomb_lim tendsto_const_nhds ?_
    (Filter.Eventually.of_forall fun _ ↦ measureReal_le_one)
  have hsub_ev : ∀ᶠ n : ℕ in Filter.atTop, E₁ n ∩ E₂ n ⊆ Target n := by
    filter_upwards [
      hc_pos, hs_lo_c, hcs_lo_c, hβ_pos, hβ_hi,
      hc_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      hc_lo.eventually (Filter.eventually_ge_atTop (1 : ℝ)),
      hcn_top.eventually (Filter.eventually_ge_atTop (max 6 (max (4 / δ₁) (2 / α₁)))),
      haβ_log_top.eventually (Filter.eventually_ge_atTop (4 : ℝ)),
      ha_top.eventually (Filter.eventually_gt_atTop (2 * B / δ₁)),
      hs2n_log_top.eventually (Filter.eventually_ge_atTop (2 / K₃)),
      hlog_top.eventually (Filter.eventually_ge_atTop (max (Real.log (2 * Real.exp 1) / 2)
        (-(2 / 3 : ℝ) * Real.log K₁))),
      tendsto_natCast_atTop_atTop.eventually
        (Filter.eventually_gt_atTop ((2 + 2 / δ₁) / (2 * K₂))),
      Filter.eventually_ge_atTop 3
    ] with n hc0 hsl hcs hβp hβh hc_half hc_sqrt1 hcn_big haβ4 ha_big hs2n hlog_big hn_big h3
    rintro G ⟨hG1, hG2⟩
    have ha_pos : 0 < a n := lt_of_lt_of_le (by positivity : (0 : ℝ) < 2 * B / δ₁) ha_big.le
    have hβ_lt1 : (β n : ℝ) < 1 := by linarith only [hγ₀, hβh]
    have hlarge := chungLu_deterministic_largeBeta G hα₁ hδ₁ hγ₀ hB_pos h3 hc0 hc_half hsl hcs
      hβh hc_sqrt1 hcn_big haβ4 ha_pos hs2n hlog_big hn_big hG1 hG2.2
    obtain ⟨hk1, hkC, β₁, hβ₁_mem, hsmall⟩ := chungLu_deterministic_smallBeta G hα₁ hδ₁ hB_pos h3
      hc0 hc_half hsl hcs hcn_big ha_big hG1 hG2.1
    exact ⟨hlarge, (isWeakSwitchover_iff G (chungLuCentral n (c n)) (k n)).mpr
      ⟨hk1, hkC, β₁, β n, hβ₁_mem, ⟨hβp, hβ_lt1⟩, hsmall, hlarge⟩⟩
  filter_upwards [hsub_ev] with n hsub
  have hmeas1 : MeasurableSet (E₁ n) := measurableSet_simpleGraph _
  have hmeas2 : MeasurableSet (E₂ n) := measurableSet_simpleGraph _
  exact (probReal_inter_ge_add_sub_one (powerLawChungLuMeasure n τ) hmeas1 hmeas2).trans
    (measureReal_mono hsub (measure_ne_top _ _))

/-- Non-vacuity witness for `chungLu_switchover_aas`: the concrete parameter choice
$\tau = 5 / 2$, $\beta_n = 1 / 2$, $c_n = n^{-1/4}$, and $k_n = \lfloor c_n n / 2 \rfloor$
satisfies all hypotheses of Corollary 4.3 (`corollary:CL`), yielding asymptotic weak switchover
under $\mathcal{CL}(5 / 2)$. -/
theorem chungLu_switchover_aas_witness :
    let τ : ℝ := 5 / 2
    let c : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-(1 / 4 : ℝ))
    let k : ℕ → ℕ := fun n ↦ Nat.floor (c n * (n : ℝ) / 2)
    let β : ℕ → unitInterval := fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩
    Filter.Tendsto
      (fun n : ℕ ↦ (powerLawChungLuMeasure n τ).real
        {G : SimpleGraph (Fin n) |
          expectedInfectedRand G (β n) Finset.univ (k n) >
            expectedInfectedRand G (β n) (chungLuCentral n (c n)) (k n) ∧
          IsWeakSwitchover G (chungLuCentral n (c n)) (k n)})
      Filter.atTop (nhds 1) := by
  dsimp only
  set c : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-(1 / 4 : ℝ))
  set k : ℕ → ℕ := fun n ↦ Nat.floor (c n * (n : ℝ) / 2)
  set β : ℕ → unitInterval := fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩
  have hcn_eq : ∀ n : ℕ, 1 ≤ n → c n * (n : ℝ) = (n : ℝ) ^ (3 / 4 : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    dsimp only [c]
    rw [show (3 / 4 : ℝ) = -(1 / 4 : ℝ) + 1 by norm_num, Real.rpow_add hn_pos, Real.rpow_one]
  have hcn_top : Filter.Tendsto (fun n : ℕ ↦ c n * (n : ℝ)) Filter.atTop Filter.atTop := by
    refine ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp
      tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact (hcn_eq n hn).symm
  have hk_lo : ∀ᶠ n : ℕ in Filter.atTop, (1 / 4 : ℝ) * c n ≤ (k n : ℝ) / (n : ℝ) := by
    filter_upwards [hcn_top.eventually (Filter.eventually_ge_atTop (4 : ℝ)),
      Filter.eventually_ge_atTop 1] with n hcn4 hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hfl : c n * (n : ℝ) / 2 - 1 < (k n : ℝ) := Nat.sub_one_lt_floor _
    rw [le_div_iff₀ hn_pos]
    linarith
  have hk_hi : ∀ᶠ n : ℕ in Filter.atTop, (k n : ℝ) / (n : ℝ) ≤ (1 / 2 : ℝ) * c n := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hcn_nn : 0 ≤ c n * (n : ℝ) / 2 :=
      div_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) (Nat.cast_nonneg n))
        two_pos.le
    have hfl : (k n : ℝ) ≤ c n * (n : ℝ) / 2 := Nat.floor_le hcn_nn
    rw [div_le_iff₀ hn_pos]
    linarith
  have hlog_quarter : ∀ᶠ n : ℕ in Filter.atTop, Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
    have h0 : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ))
        Filter.atTop (nhds 0) :=
      ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero).comp
        tendsto_natCast_atTop_atTop
    filter_upwards [h0.eventually (Iio_mem_nhds zero_lt_one), Filter.eventually_ge_atTop 1] with
      n hn h1
    have hp : 0 < (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr h1) _
    exact (div_le_one hp).mp hn.le
  refine chungLu_switchover_aas (τ := 5 / 2) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
  · exact ⟨1 / 4, by norm_num, hk_lo⟩
  · refine ⟨1 / 2, by norm_num, ?_⟩
    filter_upwards [hk_hi] with n h; linarith
  · exact Filter.Eventually.of_forall fun _ ↦ by change (0 : ℝ) < 1 / 2; norm_num
  · exact ⟨1 / 2, by norm_num, Filter.Eventually.of_forall fun _ ↦ by
      change (1 / 2 : ℝ) ≤ 1 - 1 / 2; norm_num⟩
  · have hpow_top : Filter.Tendsto (fun n : ℕ ↦ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ))
        Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num)
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp tendsto_natCast_atTop_atTop)
    refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hpow_top
    filter_upwards [hk_lo, hlog_quarter, Filter.eventually_ge_atTop 2] with n hkl hlogq h2
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast h2)
    have hsqrt_log_le : Real.sqrt (Real.log (n : ℝ)) ≤ (n : ℝ) ^ (1 / 8 : ℝ) := by
      have hsq : Real.sqrt ((n : ℝ) ^ (1 / 4 : ℝ)) = (n : ℝ) ^ (1 / 8 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]
        norm_num
      rw [← hsq]
      exact Real.sqrt_le_sqrt hlogq
    have hsqrt_n : Real.sqrt (n : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow (n : ℝ)
    have hrew : ((k n : ℝ) / (n : ℝ)) / Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) =
        (((k n : ℝ) / (n : ℝ)) * (n : ℝ) ^ (1 / 2 : ℝ)) / Real.sqrt (Real.log (n : ℝ)) := by
      rw [Real.sqrt_div hlog_pos.le, div_div_eq_mul_div, hsqrt_n]
    have hnum_ge : (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) ≤
        ((k n : ℝ) / (n : ℝ)) * (n : ℝ) ^ (1 / 2 : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hkl (Real.rpow_nonneg hn_pos.le (1 / 2))
      have heq : (1 / 4 : ℝ) * c n * (n : ℝ) ^ (1 / 2 : ℝ) =
          (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
        dsimp only [c]
        rw [mul_assoc, ← Real.rpow_add hn_pos]
        norm_num
      linarith
    have hdiv_eq : (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) =
        ((1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) / (n : ℝ) ^ (1 / 8 : ℝ) := by
      rw [mul_div_assoc, ← Real.rpow_sub hn_pos]
      norm_num
    rw [hrew, hdiv_eq]
    calc
      ((1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) / (n : ℝ) ^ (1 / 8 : ℝ)
          ≤ ((1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) / Real.sqrt (Real.log (n : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hlog_pos) hsqrt_log_le
      _ ≤ (((k n : ℝ) / (n : ℝ)) * (n : ℝ) ^ (1 / 2 : ℝ)) / Real.sqrt (Real.log (n : ℝ)) :=
        div_le_div_of_nonneg_right hnum_ge (Real.sqrt_nonneg _)
  · have hlim12 : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) ^ (1 / 12 : ℝ))
        Filter.atTop (nhds 0) :=
      ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 12)).tendsto_div_nhds_zero).comp
        tendsto_natCast_atTop_atTop
    have hrhs : Filter.Tendsto
        (fun n : ℕ ↦ 4 * (Real.log (n : ℝ) / (n : ℝ) ^ (1 / 12 : ℝ)) ^ 3)
        Filter.atTop (nhds 0) := by
      simpa using (hlim12.pow 3).const_mul (4 : ℝ)
    refine squeeze_zero' ?_ ?_ hrhs
    · filter_upwards [Filter.eventually_ge_atTop 2] with n h2
      have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast h2)
      exact div_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (Real.rpow_nonneg (div_nonneg (by change (0 : ℝ) ≤ 1 / 2; norm_num) hlog.le) _)
    · filter_upwards [hk_hi, Filter.eventually_ge_atTop 2] with n hkh h2
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast h2)
      have hexp3 : ((5 / 2 : ℝ) - 1) / (3 - (5 / 2 : ℝ)) = 3 := by norm_num
      have hden : ((β n : ℝ) / Real.log (n : ℝ)) ^ (((5 / 2 : ℝ) - 1) / (3 - (5 / 2 : ℝ))) =
          (1 / 8 : ℝ) / (Real.log (n : ℝ)) ^ 3 := by
        rw [hexp3, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        change ((1 / 2 : ℝ) / Real.log (n : ℝ)) ^ 3 = (1 / 8 : ℝ) / (Real.log (n : ℝ)) ^ 3
        rw [div_pow]
        norm_num
      rw [hden, div_div_eq_mul_div]
      have hpow_n : ((n : ℝ) ^ (1 / 12 : ℝ)) ^ 3 = (n : ℝ) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 12 : ℝ)) 3, ← Real.rpow_mul hn_pos.le]
        norm_num
      have hcn_inv : c n = ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹ := by
        dsimp only [c]; exact Real.rpow_neg hn_pos.le (1 / 4)
      have hrhs_eq : 4 * (Real.log (n : ℝ) / (n : ℝ) ^ (1 / 12 : ℝ)) ^ 3 =
          ((1 / 2 : ℝ) * c n * (Real.log (n : ℝ)) ^ 3) / (1 / 8 : ℝ) := by
        rw [div_pow, hpow_n, hcn_inv]
        field_simp [Real.rpow_pos_of_pos hn_pos (1 / 4) |>.ne']
        ring
      rw [hrhs_eq]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hkh (pow_nonneg hlog.le 3)) (by norm_num)

end ChungLuSwitchover

end Papers.arxiv_2304_11971
