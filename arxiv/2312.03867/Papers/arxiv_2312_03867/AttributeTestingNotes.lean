module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Monteiro Paes, Ananda Theertha
   Suresh, Alex Beutel, Flavio P. Calmon, Ahmad Beirami, "Multi-Group Fairness Evaluation via
   Conditional Value-at-Risk Testing", arXiv:2312.03867 (v2), https://arxiv.org/abs/2312.03867,
   DOI: https://doi.org/10.1109/JSAIT.2024.3397741. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03867.AttributeTestingUpper

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Attribute-Specific Sampling Corollary 2 Counterexample (`arXiv:2312.03867v2`)

Machine-checked counterexample showing that Corollary 2 (`\label{cor:samplecomplexityalg_att}`,
`main.tex` / `theoretical.tex`) requires the `(1 - α)^2` factor in the upper cap
`max_g w_g ≤ c * ε^4 * (1 - α)^2`, even when `max_g w_g ≤ 1 - α` holds as in `v2`:
`erratum_cor2_missing_one_sub_alpha_sq`.
-/

public section

namespace Papers.arxiv_2312_03867

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Finset

section AttributeTestingNotes

private lemma sum_prod_boolPair {K : ℕ} (φ : Fin K → Bool × Bool → ℝ) :
    (∑ u : Fin K → Bool × Bool, ∏ g : Fin K, φ g (u g)) =
      ∏ g : Fin K, ∑ b : Bool × Bool, φ g b :=
  (Fintype.prod_sum φ).symm

private lemma sum_Z_pow_four_le (K : ℕ) :
    let dB : Bool × Bool → ℝ := fun b ↦ if b.1 = b.2 then 1 else -1
    ∑ u : Fin K → Bool × Bool, (∑ g : Fin K, dB (u g)) ^ 4 ≤
      (4 : ℝ) ^ K * (3 * (K : ℝ) ^ 2) := by
  classical
  intro dB
  let count : Fin K → (Fin 4 → Fin K) → ℕ := fun g f ↦ (Finset.univ.filter fun j ↦ f j = g).card
  have hpow : ∀ u : Fin K → Bool × Bool, (∑ g : Fin K, dB (u g)) ^ 4 =
      ∑ f : Fin 4 → Fin K, ∏ g : Fin K, dB (u g) ^ count g f := fun u ↦ by
    rw [Fintype.sum_pow]; refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := f)
      (fun _ _ ↦ Finset.mem_univ _) (fun j ↦ dB (u (f j)))]
    refine Finset.prod_congr rfl fun g _ ↦ ?_
    rw [Finset.prod_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2], Finset.prod_const]
  have hb_even (m : ℕ) : (∑ b : Bool × Bool, dB b ^ m) = if Even m then 4 else 0 := by
    by_cases hm : Even m
    · rw [ite_eq_left hm]; obtain ⟨k, rfl⟩ := hm
      have hd : ∀ b : Bool × Bool, dB b ^ (k + k) = 1 := fun b ↦ by
        rw [← two_mul, pow_mul]; rcases b with ⟨⟨⟩, ⟨⟩⟩ <;> simp [dB]
      simp [hd]
    · rw [ite_eq_right hm]; rw [Nat.not_even_iff_odd] at hm; obtain ⟨k, rfl⟩ := hm
      have hd : ∀ b : Bool × Bool, dB b ^ (2 * k + 1) = dB b := fun b ↦ by
        rw [pow_succ, pow_mul]; rcases b with ⟨⟨⟩, ⟨⟩⟩ <;> simp [dB]
      simp [hd, Fintype.sum_prod_type, dB]
  rw [Finset.sum_congr rfl fun u _ ↦ hpow u, Finset.sum_comm]
  have hsum_even (f : Fin 4 → Fin K) :
      (∑ u : Fin K → Bool × Bool, ∏ g : Fin K, dB (u g) ^ count g f) =
        ∏ g : Fin K, if Even (count g f) then (4 : ℝ) else 0 := by
    rw [sum_prod_boolPair (fun g b ↦ dB b ^ count g f)]; simp_rw [hb_even]
  rw [Finset.sum_congr rfl fun f _ ↦ hsum_even f]
  have hprod_ite (f : Fin 4 → Fin K) :
      (∏ g : Fin K, (if Even (count g f) then (4 : ℝ) else 0)) =
        if ∀ g : Fin K, Even (count g f) then (4 : ℝ) ^ K else 0 := by
    by_cases hf : ∀ g : Fin K, Even (count g f)
    · rw [ite_eq_left hf, Finset.prod_congr rfl fun g _ ↦ ite_eq_left (hf g)]; simp
    · rw [ite_eq_right hf]; obtain ⟨g₀, hg₀⟩ := not_forall.mp hf
      exact Finset.prod_eq_zero (Finset.mem_univ g₀) (ite_eq_right hg₀)
  simp_rw [hprod_ite]
  let E := Finset.univ.filter fun f : Fin 4 → Fin K ↦ ∀ g : Fin K, Even (count g f)
  have hE_eq : (∑ _f ∈ E, (4 : ℝ) ^ K) = (4 : ℝ) ^ K * (E.card : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hsum_E : (∑ f : Fin 4 → Fin K, if ∀ g : Fin K, Even (count g f) then (4 : ℝ) ^ K else 0) =
      ∑ _f ∈ E, (4 : ℝ) ^ K := by
    rw [Finset.sum_filter]
  rw [hsum_E, hE_eq]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  let S₁ := Finset.univ.filter fun f : Fin 4 → Fin K ↦ f 0 = f 1 ∧ f 2 = f 3
  let S₂ := Finset.univ.filter fun f : Fin 4 → Fin K ↦ f 0 = f 2 ∧ f 1 = f 3
  let S₃ := Finset.univ.filter fun f : Fin 4 → Fin K ↦ f 0 = f 3 ∧ f 1 = f 2
  have hsub : E ⊆ S₁ ∪ (S₂ ∪ S₃) := fun f hf ↦ by
    have hev := (Finset.mem_filter.mp hf).2
    have hge2 (g : Fin K) (hg : ∃ j, f j = g) : 2 ≤ count g f := by
      obtain ⟨j, rfl⟩ := hg
      have hpos : 0 < count (f j) f := Finset.card_pos.mpr
        ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩
      obtain ⟨r, hr⟩ := hev (f j); omega
    have hex0 : f 1 = f 0 ∨ f 2 = f 0 ∨ f 3 = f 0 := by
      have h2 := hge2 (f 0) ⟨0, rfl⟩
      by_contra hnot; push Not at hnot
      have hle : count (f 0) f ≤ 1 := (Finset.card_le_card fun j hj ↦ by
        fin_cases j
        · exact Finset.mem_singleton_self _
        · exact absurd (Finset.mem_filter.mp hj).2 hnot.1
        · exact absurd (Finset.mem_filter.mp hj).2 hnot.2.1
        · exact absurd (Finset.mem_filter.mp hj).2 hnot.2.2).trans_eq (Finset.card_singleton _)
      omega
    have heq_other {a b c d : Fin 4} (hab : {a, b, c, d} = (Finset.univ : Finset (Fin 4)))
        (hdisj : a ≠ b ∧ a ≠ c ∧ b ≠ c) (h01 : f a = f b) : f c = f d := by
      have h2 := hge2 (f c) ⟨c, rfl⟩
      by_contra hcd
      have hle : count (f c) f ≤ if f a = f c then 3 else 1 := by
        split_ifs with hac
        · exact (Finset.card_le_card fun j hj ↦ by
            have hj' : j ∈ ({a, b, c, d} : Finset (Fin 4)) := hab ▸ Finset.mem_univ j
            rcases Finset.mem_insert.mp hj' with rfl | hj'
            · exact Finset.mem_insert_self _ _
            · rcases Finset.mem_insert.mp hj' with rfl | hj'
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
              · rcases Finset.mem_insert.mp hj' with rfl | hj'
                · exact Finset.mem_insert_of_mem
                    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
                · rw [Finset.mem_singleton.mp hj'] at hj
                  exact absurd (Finset.mem_filter.mp hj).2 (Ne.symm hcd)) |>.trans
            (Finset.card_insert_le _ _ |>.trans (Nat.add_le_add_right
              (Finset.card_insert_le _ _ |>.trans (by simp)) 1))
        · exact (Finset.card_le_card fun j hj ↦ by
            have hj' : j ∈ ({a, b, c, d} : Finset (Fin 4)) := hab ▸ Finset.mem_univ j
            rcases Finset.mem_insert.mp hj' with rfl | hj'
            · exact absurd (Finset.mem_filter.mp hj).2 hac
            · rcases Finset.mem_insert.mp hj' with rfl | hj'
              · exact absurd ((Finset.mem_filter.mp hj).2 ▸ h01) hac
              · rcases Finset.mem_insert.mp hj' with rfl | hj'
                · exact Finset.mem_singleton_self _
                · rw [Finset.mem_singleton.mp hj'] at hj
                  exact absurd (Finset.mem_filter.mp hj).2 (Ne.symm hcd)) |>.trans_eq
            (Finset.card_singleton _)
      split_ifs at hle with hac
      · have hne : f a ≠ f d := fun had ↦ hcd (hac.symm.trans had)
        have h3_le : 3 ≤ count (f a) f := by
          have hcard3 : ({a, b, c} : Finset (Fin 4)).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hdisj.1, hdisj.2.1]),
              Finset.card_pair hdisj.2.2]
          refine hcard3 ▸ Finset.card_le_card fun j hj ↦
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases Finset.mem_insert.mp hj with rfl | hj
          · rfl
          · rcases Finset.mem_insert.mp hj with rfl | hj
            · exact h01.symm
            · rw [Finset.mem_singleton.mp hj]; exact hac.symm
        have h4 : 4 ≤ count (f a) f := by obtain ⟨r, hr⟩ := hev (f a); omega
        have hc_le : count (f a) f ≤ 3 := (Finset.card_le_card fun j hj ↦ by
          have hj' : j ∈ ({a, b, c, d} : Finset (Fin 4)) := hab ▸ Finset.mem_univ j
          rcases Finset.mem_insert.mp hj' with rfl | hj'
          · exact Finset.mem_insert_self _ _
          · rcases Finset.mem_insert.mp hj' with rfl | hj'
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
            · rcases Finset.mem_insert.mp hj' with rfl | hj'
              · exact Finset.mem_insert_of_mem
                  (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
              · rw [Finset.mem_singleton.mp hj'] at hj
                exact absurd (Finset.mem_filter.mp hj).2 hne.symm) |>.trans
          (Finset.card_insert_le _ _ |>.trans (Nat.add_le_add_right
            (Finset.card_insert_le _ _ |>.trans (by simp)) 1))
        omega
      · omega
    rcases hex0 with h | h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.symm,
        heq_other (by decide) (by decide) h.symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, h.symm, heq_other (by decide) (by decide) h.symm⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, h.symm, heq_other (by decide) (by decide) h.symm⟩))
  have hcard_S1 : S₁.card ≤ K ^ 2 := by
    have hinj : Set.InjOn (fun f : Fin 4 → Fin K ↦ (f 0, f 2)) S₁ := by
      intro f hf f' hf' heq; have p1 := (Finset.mem_filter.mp hf).2; have p2 :=
        (Finset.mem_filter.mp hf').2; funext j; fin_cases j <;> simp_all
    exact (Finset.card_le_card_of_injOn (fun f ↦ (f 0, f 2)) (fun _ _ ↦ Finset.mem_univ _)
      hinj).trans_eq (by simp [sq])
  have hcard_S2 : S₂.card ≤ K ^ 2 := by
    have hinj : Set.InjOn (fun f : Fin 4 → Fin K ↦ (f 0, f 1)) S₂ := by
      intro f hf f' hf' heq; have p1 := (Finset.mem_filter.mp hf).2; have p2 :=
        (Finset.mem_filter.mp hf').2; funext j; fin_cases j <;> simp_all
    exact (Finset.card_le_card_of_injOn (fun f ↦ (f 0, f 1)) (fun _ _ ↦ Finset.mem_univ _)
      hinj).trans_eq (by simp [sq])
  have hcard_S3 : S₃.card ≤ K ^ 2 := by
    have hinj : Set.InjOn (fun f : Fin 4 → Fin K ↦ (f 0, f 1)) S₃ := by
      intro f hf f' hf' heq; have p1 := (Finset.mem_filter.mp hf).2; have p2 :=
        (Finset.mem_filter.mp hf').2; funext j; fin_cases j <;> simp_all
    exact (Finset.card_le_card_of_injOn (fun f ↦ (f 0, f 1)) (fun _ _ ↦ Finset.mem_univ _)
      hinj).trans_eq (by simp [sq])
  exact_mod_cast (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add hcard_S1
      ((Finset.card_union_le _ _).trans (Nat.add_le_add hcard_S2 hcard_S3))) |>.trans_eq
        (by ring))

/-- **Counterexample 3 (`cor:samplecomplexityalg_att`, missing `(1 - α)^2` factor in
`max_g w_g` cap)**: if only `max_g w_g ≤ c * ε^4` is assumed without `(1 - α)^2`, then for every
`c > 0` and every budget constant `C > 0`, choosing
`K := max 2000000 (max ⌈16 / c⌉₊ ⌈1 / (8 * C)⌉₊)`,
uniform weights `w g = 1 / K`, `α := 1 - 1 / K` (so `w g ≤ 1 - α` AND `w g ≤ c * ε^4` both hold!),
`ε := 1 / 2`, and `n := ⌈C / ((1 - α)^2 * ε^4)⌉₊ ≥ 2 * K`, there exist `P₀ ∈ nullRegion` and
`P₁ ∈ altRegion ε` with positive group marginals such that Algorithm 1 with actual
`Q := attrCountPMF n w hw` suffers `(e₀ + e₁) / 2 > 1 / 100`. -/
theorem erratum_cor2_missing_one_sub_alpha_sq {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    let K : ℕ := max 2000000 (max ⌈16 / c⌉₊ ⌈1 / (8 * C)⌉₊)
    let w : Fin K → ℝ := fun _ ↦ 1 / (K : ℝ)
    let hw : IsProbDist w := isProbDist_unifFin (by dsimp [K]; positivity)
    let α : ℝ := 1 - 1 / (K : ℝ)
    let ε : ℝ := 1 / 2
    let n : ℕ := ⌈C / ((1 - α) ^ 2 * ε ^ 4)⌉₊
    let L : Fin K × Bool → ℝ := fun z ↦ if z.2 then 1 else 0
    let Q : Fin K → PMF ℕ := attrCountPMF n w hw
    let p₁ : Fin K → ℝ := fun g ↦ 1 - (Q g 0).toReal
    let p₂ : Fin K → ℝ := fun g ↦ 1 - (Q g 0).toReal - (Q g 1).toReal
    ∃ P₀ P₁ : PMF (Fin K × Bool),
      ∃ (hg₀ : ∀ g, 0 < groupMarginal P₀ Prod.fst g)
        (hg₁ : ∀ g, 0 < groupMarginal P₁ Prod.fst g),
      2 * K ≤ n ∧ (∀ g, w g ≤ c * ε ^ 4) ∧ (∀ g, w g ≤ 1 - α) ∧
      cvarFairness α w P₀ Prod.fst L = 0 ∧ ε ≤ cvarFairness α w P₁ Prod.fst L ∧
      let e₀ := ∑' ω : MultiGroupSample (Fin K) (Fin K × Bool),
        if cvarThresholdDecision α ε w p₁ p₂ L ω = true
        then (multiGroupSamplePMF Q (fun g ↦ condGroupPMF P₀ Prod.fst g (hg₀ g)) ω).toReal else 0
      let e₁ := ∑' ω : MultiGroupSample (Fin K) (Fin K × Bool),
        if cvarThresholdDecision α ε w p₁ p₂ L ω = false
        then (multiGroupSamplePMF Q (fun g ↦ condGroupPMF P₁ Prod.fst g (hg₁ g)) ω).toReal else 0
      (1 / 100 : ℝ) < (e₀ + e₁) / 2 := by
  intro K w hw α ε n L Q p₁ p₂
  have hK_ge_big : 2000000 ≤ K := le_max_left _ _
  have hK_pos : 0 < K := lt_of_lt_of_le (by norm_num) hK_ge_big
  have hK_real : (2000000 : ℝ) ≤ (K : ℝ) := mod_cast hK_ge_big
  have hK0 : (0 : ℝ) < (K : ℝ) := by positivity
  have hw_small : ∀ g : Fin K, w g ≤ c * ε ^ 4 := fun g ↦ by
    have hKc : 16 / c ≤ (K : ℝ) := (Nat.le_ceil _).trans
      (mod_cast (le_max_left _ _).trans (le_max_right _ _))
    have hmul : 16 ≤ c * (K : ℝ) := (div_le_iff₀ hc).mp hKc |>.trans_eq (mul_comm _ _)
    dsimp [w, ε]; rw [div_le_iff₀ hK0]; nlinarith
  have hw_le : ∀ g : Fin K, w g ≤ 1 - α := fun g ↦ by dsimp [w, α]; linarith
  have hn_ge : 2 * K ≤ n := by
    have hKC : 1 / (8 * C) ≤ (K : ℝ) := (Nat.le_ceil _).trans
      (mod_cast (le_max_right _ _).trans (le_max_right _ _))
    have hmul : 1 ≤ 8 * C * (K : ℝ) := (div_le_iff₀ (by positivity : 0 < 8 * C)).mp hKC |>.trans_eq
      (by ring)
    have h1 : (2 * K : ℝ) ≤ C / ((1 - α) ^ 2 * ε ^ 4) := by
      dsimp [α, ε]; rw [show (1 - (1 - 1 / (K : ℝ))) ^ 2 * (1 / 2 : ℝ) ^ 4 =
        1 / (16 * (K : ℝ) ^ 2) by ring, div_div_eq_mul_div, div_one]
      nlinarith
    exact Nat.cast_le.mp
      ((by exact_mod_cast h1 : ((2 * K : ℕ) : ℝ) ≤ C / ((1 - α) ^ 2 * ε ^ 4)).trans
        (Nat.le_ceil _))
  have hα_lt : α < 1 := by dsimp [α]; linarith [show (0 : ℝ) < 1 / (K : ℝ) by positivity]
  let P₀ : PMF (Fin K × Bool) := unifAuditPMF K hK_pos
  let f₁ : Fin K × Bool → ℝ := fun z ↦
    if z.1.1 = 0 then (if z.2 then (K : ℝ)⁻¹ else 0)
    else if z.1.1 = 1 then (if z.2 then 0 else (K : ℝ)⁻¹)
    else (2 * (K : ℝ))⁻¹
  have hf₁_nn (z : Fin K × Bool) : 0 ≤ f₁ z := by dsimp [f₁]; split_ifs <;> positivity
  have hf₁_sum : ∑ z : Fin K × Bool, f₁ z = 1 := by
    rw [Fintype.sum_prod_type]
    have hpt (g : Fin K) : f₁ (g, true) + f₁ (g, false) = (K : ℝ)⁻¹ := by
      dsimp [f₁]; split_ifs <;> simp; ring
    simp [hpt, hK0.ne']
  let P₁ : PMF (Fin K × Bool) := PMF.ofFintype (fun z ↦ ENNReal.ofReal (f₁ z)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun z _ ↦ hf₁_nn z, hf₁_sum, ENNReal.ofReal_one])
  have hg₀ (g : Fin K) : 0 < groupMarginal P₀ Prod.fst g := by
    rw [groupMarginal_unifAuditPMF]; positivity
  have hm₁ (g : Fin K) : groupMarginal P₁ Prod.fst g = (K : ℝ)⁻¹ := by
    rw [groupMarginal_apply, Fintype.sum_prod_type,
      Finset.sum_eq_single g (fun g' _ hg' ↦ by simp [hg']) (by simp)]
    simp only [↓reduceIte, Fintype.sum_bool, P₁, PMF.ofFintype_apply,
      ENNReal.toReal_ofReal (hf₁_nn _)]
    dsimp [f₁]; split_ifs <;> simp; ring
  have hg₁ (g : Fin K) : 0 < groupMarginal P₁ Prod.fst g := by rw [hm₁ g]; positivity
  have hP₀_cvar : cvarFairness α w P₀ Prod.fst L = 0 := cvarFairness_unifAuditPMF hK_pos hα_lt
  have hP₁_cvar : ε ≤ cvarFairness α w P₁ Prod.fst L := by
    have hE (g : Fin K) : condGroupQoS P₁ Prod.fst L g =
        if g.1 = 0 then 1 else if g.1 = 1 then 0 else 1 / 2 := by
      rw [condGroupQoS_eq_sum_condGroupPMF (hg₁ g), Fintype.sum_prod_type,
        Finset.sum_eq_single g (fun g' _ hg' ↦ by simp [condGroupPMF_apply, hg']) (by simp)]
      simp only [condGroupPMF_apply, ↓reduceIte, Fintype.sum_bool, P₁, PMF.ofFintype_apply,
        ENNReal.toReal_ofReal (hf₁_nn _), L, mul_one, hm₁ g]
      dsimp [f₁]; split_ifs <;> field_simp [hK0.ne'] <;> ring
    have havg : avgQualityOfService P₁ Prod.fst L w = 1 / 2 := by
      let g0 : Fin K := ⟨0, hK_pos⟩; let g1 : Fin K := ⟨1, by omega⟩
      have h01 : g0 ≠ g1 := fun h ↦ by simpa [g0, g1] using congrArg Fin.val h
      rw [avgQualityOfService_def]; simp_rw [hE]
      have hsum_ite :
          (∑ g : Fin K, w g * if g.1 = 0 then (1 : ℝ) else if g.1 = 1 then 0 else 1 / 2) =
          w g0 * 1 + w g1 * 0 + ∑ g ∈ (Finset.univ.erase g0).erase g1, w g * (1 / 2) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ g0),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ g1⟩)]
        simp only [↓reduceIte, g0, g1, Nat.one_ne_zero]
        have htail : ∑ g ∈ (Finset.univ.erase g0).erase g1,
            w g * (if g.1 = 0 then (1 : ℝ) else if g.1 = 1 then (0 : ℝ) else 1 / 2) =
            ∑ g ∈ (Finset.univ.erase g0).erase g1, w g * (1 / 2) :=
          Finset.sum_congr rfl fun g hg ↦ by
            have hn1 : g ≠ g1 := Finset.ne_of_mem_erase hg
            have hn0 : g ≠ g0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hg)
            rw [ite_eq_right (fun h ↦ hn0 (Fin.ext h)), ite_eq_right (fun h ↦ hn1 (Fin.ext h))]
        rw [htail]; ring
      rw [hsum_ite, show (∑ g ∈ (Finset.univ.erase g0).erase g1, w g * (1 / 2)) =
          ((K : ℝ) - 2) / (2 * (K : ℝ)) by
        rw [Finset.sum_congr rfl fun g _ ↦ show w g * (1 / 2) = (2 * (K : ℝ))⁻¹ by dsimp [w]; ring,
          Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h01.symm,
            Finset.mem_univ g1⟩), Finset.card_erase_of_mem (Finset.mem_univ g0), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, show K - 1 - 1 = K - 2 by omega,
          Nat.cast_sub (by omega : 2 ≤ K)]
        dsimp [w]; ring]
      dsimp [w]; field_simp [hK0.ne']; ring
    let g0 : Fin K := ⟨0, hK_pos⟩
    have hg0_mem : {g0} ∈ cvarFeasibleSubsets w α := by
      rw [mem_cvarFeasibleSubsets_iff, Finset.sum_singleton]; exact hw_le g0
    rw [cvarFairness_eq_of_lt_one hα_lt]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun S : Finset (Fin K) ↦
      ∑ g ∈ S, w g * groupFairnessGap P₁ Prod.fst L w g) hg0_mem)
      (inv_nonneg.mpr (by dsimp [α]; positivity)))
    rw [Finset.sum_singleton, groupFairnessGap_def, hE g0, havg]
    dsimp [w, α, ε, g0]; norm_num; field_simp [hK0.ne']; norm_num
  refine ⟨P₀, P₁, hg₀, hg₁, hn_ge, hw_small, hw_le, hP₀_cvar, hP₁_cvar, ?_⟩
  intro e₀ e₁
  have hQ_pure (g : Fin K) : Q g = PMF.pure 2 := attrCountPMF_eq_pure_two hK_pos hn_ge g
  have hp (g : Fin K) : p₁ g = 1 ∧ p₂ g = 1 := by simp [p₁, p₂, hQ_pure g]
  let P_cond : Fin K → PMF (Fin K × Bool) := fun g ↦ condGroupPMF P₀ Prod.fst g (hg₀ g)
  let Φ : (Fin K → Bool × Bool) → MultiGroupSample (Fin K) (Fin K × Bool) := fun u g ↦
    ⟨2, fun i ↦ (g, if i = 0 then (u g).1 else (u g).2)⟩
  have hΦ_inj : Function.Injective Φ := fun u₁ u₂ h ↦ funext fun g ↦ by
    have hg := congrFun h g
    have hz := eq_of_heq (Sigma.mk.inj_iff.mp hg).2
    have h0 := congrArg Prod.snd (congrFun hz 0)
    have h1 := congrArg Prod.snd (congrFun hz 1)
    simp only [↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one] at h0 h1
    exact Prod.ext h0 h1
  have hΦ_prob (u : Fin K → Bool × Bool) :
      (multiGroupSamplePMF Q P_cond (Φ u)).toReal = (1 / 4 : ℝ) ^ K := by
    rw [multiGroupSamplePMF_toReal_apply]
    have hpt (g : Fin K) : (groupSamplePMF (Q g) (P_cond g) (Φ u g)).toReal = 1 / 4 := by
      rw [groupSamplePMF_toReal_apply, hQ_pure g, PMF.pure_apply, ite_eq_left rfl,
        ENNReal.toReal_one, one_mul, iidProductPMF_toReal_apply, Fin.prod_univ_two]
      dsimp [Φ, P_cond, P₀]; rw [condGroupPMF_unifAuditPMF_toReal _,
        condGroupPMF_unifAuditPMF_toReal _]; simp; norm_num
    simp [hpt]
  have hΦ_outside (ω : MultiGroupSample (Fin K) (Fin K × Bool))
      (hω : ω ∉ Finset.univ.image Φ) :
      (multiGroupSamplePMF Q P_cond ω).toReal = 0 := by
    by_contra hne0
    rw [multiGroupSamplePMF_toReal_apply] at hne0
    have hm2 (g : Fin K) : (ω g).1 = 2 := by
      by_contra hne2; apply hne0; refine Finset.prod_eq_zero (Finset.mem_univ g) ?_
      rw [groupSamplePMF_toReal_apply, hQ_pure g, PMF.pure_apply, ite_eq_right hne2,
        ENNReal.toReal_zero, zero_mul]
    have hfst (g : Fin K) (i : Fin (ω g).1) : ((ω g).2 i).1 = g := by
      by_contra hne_g; apply hne0; refine Finset.prod_eq_zero (Finset.mem_univ g) ?_
      rw [groupSamplePMF_toReal_apply, iidProductPMF_toReal_apply]
      have h0 : (∏ j : Fin (ω g).1, (P_cond g ((ω g).2 j)).toReal) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i)
          (by dsimp [P_cond, P₀]; rw [condGroupPMF_unifAuditPMF_toReal _, ite_eq_right hne_g])
      rw [h0, mul_zero]
    let u : Fin K → Bool × Bool := fun g ↦
      (((ω g).2 ⟨0, by rw [hm2 g]; omega⟩).2, ((ω g).2 ⟨1, by rw [hm2 g]; omega⟩).2)
    apply hω; refine Finset.mem_image.mpr ⟨u, Finset.mem_univ u, funext fun g ↦ ?_⟩
    have hj : 2 = (ω g).1 := (hm2 g).symm
    have heq_fn : ∀ (k : ℕ) (hk : 2 = k) (f : Fin k → Fin K × Bool),
        (∀ i : Fin k,
          (g, if (i.cast hk.symm : Fin 2) = 0 then (u g).1 else (u g).2) = f i) →
        HEq (fun a : Fin 2 ↦ (g, if a = 0 then (u g).1 else (u g).2)) f := by
      rintro k rfl f hf; exact heq_of_eq (funext fun i ↦ hf i)
    refine Sigma.ext hj (heq_fn (ω g).1 hj (ω g).2 fun i ↦ ?_)
    rcases Nat.eq_zero_or_pos i.1 with h0 | h1
    · have hi0 : (i.cast hj.symm : Fin 2) = 0 := Fin.ext h0
      rw [ite_eq_left hi0]; dsimp [u]
      exact (Prod.ext (hfst g i).symm (congrArg (fun j ↦ ((ω g).2 j).2)
        (Fin.ext (by simp [h0]))))
    · have hi1 : i.1 = 1 := by omega
      have hne0 : (i.cast hj.symm : Fin 2) ≠ 0 := Fin.ext_iff.not.mpr (by simp [hi1])
      rw [ite_eq_right hne0]; dsimp [u]
      exact (Prod.ext (hfst g i).symm (congrArg (fun j ↦ ((ω g).2 j).2)
        (Fin.ext (by simp [hi1]))))
  have he₀_eq : e₀ = (1 / 4 : ℝ) ^ K * ((Finset.univ.filter fun u : Fin K → Bool × Bool ↦
      cvarThresholdDecision α ε w p₁ p₂ L (Φ u) = true).card : ℝ) := by
    dsimp [e₀]
    rw [tsum_eq_sum (s := Finset.univ.image Φ) fun ω hω ↦ by
        rw [hΦ_outside ω hω, ite_self],
      Finset.sum_image (fun u₁ _ u₂ _ h ↦ hΦ_inj h),
      Finset.sum_congr rfl fun u _ ↦ show
        (if cvarThresholdDecision α ε w p₁ p₂ L (Φ u) = true
          then (multiGroupSamplePMF Q P_cond (Φ u)).toReal else 0) =
        (1 / 4 : ℝ) ^ K * (if cvarThresholdDecision α ε w p₁ p₂ L (Φ u) = true then 1 else 0) by
        split_ifs <;> [rw [hΦ_prob u, mul_one]; rw [mul_zero]],
      ← Finset.mul_sum, Finset.sum_boole]
  let dB : Bool × Bool → ℝ := fun b ↦ if b.1 = b.2 then 1 else -1
  let etaB : Bool × Bool → ℝ := fun b ↦
    (if b.1 then (1 / 2 : ℝ) else 0) + (if b.2 then (1 / 2 : ℝ) else 0) - 1 / 2
  let Z : (Fin K → Bool × Bool) → ℝ := fun u ↦ ∑ g : Fin K, dB (u g)
  let H : (Fin K → Bool × Bool) → ℝ := fun u ↦ ∑ g : Fin K, etaB (u g)
  have hest_eq (u : Fin K → Bool × Bool) :
      cvarTestEstimator w p₁ p₂ L (fun g ↦ (Φ u g).1) (fun g ↦ (Φ u g).2) =
        1 / (4 * (K : ℝ)) * Z u - ((1 / (K : ℝ)) * H u) ^ 2 := by
    rw [cvarTestEstimator_def, secondOrderSumEst_def, firstOrderSumEst_def]
    simp_rw [fun g ↦ (hp g).1, fun g ↦ (hp g).2, div_one]
    have h1g (g : Fin K) : firstOrderGroupEst L 2 (Φ u g).2 = 1 / 2 + etaB (u g) := by
      rw [firstOrderGroupEst_eq_div L (by omega), Fin.sum_univ_two]
      dsimp [Φ, L, etaB]; rcases u g with ⟨⟨⟩, ⟨⟩⟩ <;> simp; norm_num
    have h2g (g : Fin K) : secondOrderGroupEst L 2 (Φ u g).2 =
        1 / 2 + etaB (u g) + dB (u g) / 4 - 1 / 4 := by
      rw [secondOrderGroupEst_eq_div L (by omega), Fin.sum_univ_two]
      dsimp [Φ, L, etaB, dB]; rcases u g with ⟨⟨⟩, ⟨⟩⟩ <;> simp <;> norm_num
    have hsum1 : (∑ g : Fin K, w g * firstOrderGroupEst L 2 (Φ u g).2) =
        1 / 2 + (1 / (K : ℝ)) * H u := by
      simp_rw [h1g, mul_add, Finset.sum_add_distrib]
      rw [show (∑ g : Fin K, w g * (1 / 2 : ℝ)) = 1 / 2 by
        dsimp [w]; simp [hK0.ne'], ← Finset.mul_sum]
    have hsum2 : (∑ g : Fin K, w g * secondOrderGroupEst L 2 (Φ u g).2) =
        1 / 4 + (1 / (K : ℝ)) * H u + 1 / (4 * (K : ℝ)) * Z u := by
      simp_rw [h2g, show ∀ g : Fin K, w g * (1 / 2 + etaB (u g) + dB (u g) / 4 - 1 / 4) =
          w g * (1 / 4) + (1 / (K : ℝ)) * etaB (u g) + 1 / (4 * (K : ℝ)) * dB (u g) from fun g ↦ by
        dsimp [w]; ring, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [show (∑ _g : Fin K, w _g * (1 / 4 : ℝ)) = 1 / 4 by dsimp [w]; simp [hK0.ne']]
    rw [hsum1, hsum2]; ring
  have hdec_of (u : Fin K → Bool × Bool) (hZ : 65 ≤ Z u) (hH : |H u| ≤ 4 * Real.sqrt K) :
      cvarThresholdDecision α ε w p₁ p₂ L (Φ u) = true := by
    rw [cvarThresholdDecision_apply, decide_eq_true_eq, hest_eq u]
    have hH_sq : ((1 / (K : ℝ)) * H u) ^ 2 ≤ 16 / (K : ℝ) := by
      have hs := pow_le_pow_left₀ (abs_nonneg _) hH 2
      rw [sq_abs, mul_pow, Real.sq_sqrt hK0.le] at hs
      calc ((1 / (K : ℝ)) * H u) ^ 2 = H u ^ 2 / (K : ℝ) ^ 2 := by ring
        _ ≤ (4 ^ 2 * (K : ℝ)) / (K : ℝ) ^ 2 := div_le_div_of_nonneg_right hs (sq_nonneg _)
        _ = 16 / (K : ℝ) := by field_simp [hK0.ne']; norm_num
    have hZ_lo : 65 / (4 * (K : ℝ)) ≤ 1 / (4 * (K : ℝ)) * Z u := by
      rw [show 65 / (4 * (K : ℝ)) = 1 / (4 * (K : ℝ)) * 65 by ring]
      exact mul_le_mul_of_nonneg_left hZ (by positivity)
    have hthr : (1 - α) * ε ^ 2 / 2 = 1 / (8 * (K : ℝ)) := by dsimp [α, ε]; ring
    rw [hthr]; have hdiff : 1 / (8 * (K : ℝ)) ≤ 65 / (4 * (K : ℝ)) - 16 / (K : ℝ) := by
      rw [show 65 / (4 * (K : ℝ)) - 16 / (K : ℝ) = 1 / (4 * (K : ℝ)) by ring]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    linarith
  have hd_sum : ∑ b : Bool × Bool, dB b = 0 := by simp [Fintype.sum_prod_type, dB]
  have hd_sq : ∑ b : Bool × Bool, dB b ^ 2 = 4 := by simp [dB]
  have heta_sum : ∑ b : Bool × Bool, etaB b = 0 := by
    simp [Fintype.sum_prod_type, etaB]; norm_num
  have heta_sq : ∑ b : Bool × Bool, etaB b ^ 2 = 1 / 2 := by
    simp [Fintype.sum_prod_type, etaB]; norm_num
  have hsum_Z : ∑ u : Fin K → Bool × Bool, Z u = 0 := by
    simp_rw [Z]; rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun g _ ↦ ?_
    have := sum_prod_boolPair (fun g' b ↦ if g' = g then dB b else 1)
    have hprod_eq (u : Fin K → Bool × Bool) :
        dB (u g) = ∏ g' : Fin K, if g' = g then dB (u g') else 1 := by
      simp [Finset.prod_ite_eq']
    rw [Finset.sum_congr rfl fun u _ ↦ hprod_eq u, this]
    exact Finset.prod_eq_zero (Finset.mem_univ g) (by simp [hd_sum])
  have hsum_Z_sq : ∑ u : Fin K → Bool × Bool, Z u ^ 2 = (4 : ℝ) ^ K * (K : ℝ) := by
    have hpair (g₁ g₂ : Fin K) : (∑ u : Fin K → Bool × Bool, dB (u g₁) * dB (u g₂)) =
        if g₁ = g₂ then (4 : ℝ) ^ K else 0 := by
      by_cases hg : g₁ = g₂
      · subst hg; rw [ite_eq_left rfl]
        have := sum_prod_boolPair (fun g b ↦ if g = g₁ then dB b ^ 2 else 1)
        have hprod_eq (u : Fin K → Bool × Bool) :
            dB (u g₁) * dB (u g₁) = ∏ g : Fin K, if g = g₁ then dB (u g) ^ 2 else 1 := by
          simp [Finset.prod_ite_eq', sq]
        rw [Finset.sum_congr rfl fun u _ ↦ hprod_eq u, this,
          ← Finset.prod_erase_mul _ _ (Finset.mem_univ g₁)]
        simp only [↓reduceIte, hd_sq]
        have hconst : (∏ g ∈ Finset.univ.erase g₁,
            ∑ b : Bool × Bool, if g = g₁ then dB b ^ 2 else 1) = (4 : ℝ) ^ (K - 1) := by
          rw [Finset.prod_congr rfl fun g hg ↦ show
                (∑ b : Bool × Bool, if g = g₁ then dB b ^ 2 else 1) = (4 : ℝ) by
                simp [Finset.ne_of_mem_erase hg],
            Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ g₁), Finset.card_univ,
            Fintype.card_fin]
        rw [hconst, ← pow_succ]; congr 1; omega
      · rw [ite_eq_right hg]
        have := sum_prod_boolPair (fun g b ↦ if g = g₁ ∨ g = g₂ then dB b else 1)
        have hprod_eq (u : Fin K → Bool × Bool) : dB (u g₁) * dB (u g₂) =
            ∏ g : Fin K, if g = g₁ ∨ g = g₂ then dB (u g) else 1 := by
          rw [← Finset.prod_subset (Finset.subset_univ {g₁, g₂})
              fun g _ h ↦ ite_eq_right fun hg' ↦ h (by simp [hg']),
            Finset.prod_pair hg, ite_eq_left (Or.inl rfl), ite_eq_left (Or.inr rfl)]
        rw [Finset.sum_congr rfl fun u _ ↦ hprod_eq u, this]
        exact Finset.prod_eq_zero (Finset.mem_univ g₁) (by simp [hd_sum])
    simp_rw [Z, sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun g₁ _ ↦ Finset.sum_comm]
    rw [Finset.sum_congr rfl fun g₁ _ ↦ Finset.sum_congr rfl fun g₂ _ ↦ hpair g₁ g₂]
    simp [mul_comm]
  have hsum_H_sq : ∑ u : Fin K → Bool × Bool, H u ^ 2 = (4 : ℝ) ^ K * ((K : ℝ) / 8) := by
    have hpair (g₁ g₂ : Fin K) : (∑ u : Fin K → Bool × Bool, etaB (u g₁) * etaB (u g₂)) =
        if g₁ = g₂ then (4 : ℝ) ^ K / 8 else 0 := by
      by_cases hg : g₁ = g₂
      · subst hg; rw [ite_eq_left rfl]
        have := sum_prod_boolPair (fun g b ↦ if g = g₁ then etaB b ^ 2 else 1)
        have hprod_eq (u : Fin K → Bool × Bool) :
            etaB (u g₁) * etaB (u g₁) = ∏ g : Fin K, if g = g₁ then etaB (u g) ^ 2 else 1 := by
          simp [Finset.prod_ite_eq', sq]
        rw [Finset.sum_congr rfl fun u _ ↦ hprod_eq u, this,
          ← Finset.prod_erase_mul _ _ (Finset.mem_univ g₁)]
        simp only [↓reduceIte, heta_sq]
        have hconst : (∏ g ∈ Finset.univ.erase g₁,
            ∑ b : Bool × Bool, if g = g₁ then etaB b ^ 2 else 1) = (4 : ℝ) ^ (K - 1) := by
          rw [Finset.prod_congr rfl fun g hg ↦ show
                (∑ b : Bool × Bool, if g = g₁ then etaB b ^ 2 else 1) = (4 : ℝ) by
                simp [Finset.ne_of_mem_erase hg],
            Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ g₁), Finset.card_univ,
            Fintype.card_fin]
        have h4pow : (4 : ℝ) ^ K = (4 : ℝ) ^ (K - 1) * 4 := by rw [← pow_succ]; congr 1; omega
        rw [hconst, h4pow]; ring
      · rw [ite_eq_right hg]
        have := sum_prod_boolPair (fun g b ↦ if g = g₁ ∨ g = g₂ then etaB b else 1)
        have hprod_eq (u : Fin K → Bool × Bool) : etaB (u g₁) * etaB (u g₂) =
            ∏ g : Fin K, if g = g₁ ∨ g = g₂ then etaB (u g) else 1 := by
          rw [← Finset.prod_subset (Finset.subset_univ {g₁, g₂})
              fun g _ h ↦ ite_eq_right fun hg' ↦ h (by simp [hg']),
            Finset.prod_pair hg, ite_eq_left (Or.inl rfl), ite_eq_left (Or.inr rfl)]
        rw [Finset.sum_congr rfl fun u _ ↦ hprod_eq u, this]
        exact Finset.prod_eq_zero (Finset.mem_univ g₁) (by simp [heta_sum])
    simp_rw [H, sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun g₁ _ ↦ Finset.sum_comm]
    rw [Finset.sum_congr rfl fun g₁ _ ↦ Finset.sum_congr rfl fun g₂ _ ↦ hpair g₁ g₂]
    simp; ring
  have hsum_Z4 : ∑ u : Fin K → Bool × Bool, Z u ^ 4 ≤ (4 : ℝ) ^ K * (3 * (K : ℝ) ^ 2) :=
    sum_Z_pow_four_le K
  let E_good := Finset.univ.filter fun u : Fin K → Bool × Bool ↦ 65 ≤ Z u
  let E_bad := Finset.univ.filter fun u : Fin K → Bool × Bool ↦ 4 * Real.sqrt K < |H u|
  let E_dec := Finset.univ.filter fun u : Fin K → Bool × Bool ↦
    cvarThresholdDecision α ε w p₁ p₂ L (Φ u) = true
  have hbad_le : (E_bad.card : ℝ) ≤ (4 : ℝ) ^ K / 128 := by
    have h1 : (E_bad.card : ℝ) * (16 * (K : ℝ)) ≤ ∑ u ∈ E_bad, H u ^ 2 := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun u hu ↦ ?_
      have hlt := (Finset.mem_filter.mp hu).2
      have hsq := pow_le_pow_left₀ (by positivity) hlt.le 2
      rw [sq_abs, mul_pow, Real.sq_sqrt hK0.le] at hsq
      linarith
    have h2 : ∑ u ∈ E_bad, H u ^ 2 ≤ (4 : ℝ) ^ K * ((K : ℝ) / 8) :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ ↦ sq_nonneg _).trans_eq hsum_H_sq
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 128)]
    have : (E_bad.card : ℝ) * (16 * (K : ℝ)) * 8 ≤ (4 : ℝ) ^ K * (K : ℝ) := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hK0.le (Nat.cast_nonneg E_bad.card)]
  have hS1_ge : (4 : ℝ) ^ K * Real.sqrt ((K : ℝ) / 3) ≤ ∑ u : Fin K → Bool × Bool, |Z u| := by
    have hcs1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin K → Bool × Bool))
      (fun u ↦ Real.sqrt |Z u|) (fun u ↦ |Z u| * Real.sqrt |Z u|)
    have hlhs1 : ∑ u : Fin K → Bool × Bool, Real.sqrt |Z u| * (|Z u| * Real.sqrt |Z u|) =
        (4 : ℝ) ^ K * (K : ℝ) := by
      rw [Finset.sum_congr rfl fun u _ ↦ show Real.sqrt |Z u| * (|Z u| * Real.sqrt |Z u|) =
          Z u ^ 2 by rw [mul_left_comm, Real.mul_self_sqrt (abs_nonneg _), ← sq, sq_abs],
        hsum_Z_sq]
    have hrhs1b : ∑ u : Fin K → Bool × Bool, (|Z u| * Real.sqrt |Z u|) ^ 2 =
        ∑ u : Fin K → Bool × Bool, |Z u| ^ 3 := Finset.sum_congr rfl fun u _ ↦ by
      rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]; ring
    have hrhs1a : ∑ u : Fin K → Bool × Bool, (Real.sqrt |Z u|) ^ 2 =
        ∑ u : Fin K → Bool × Bool, |Z u| := Finset.sum_congr rfl fun u _ ↦
      Real.sq_sqrt (abs_nonneg _)
    rw [hlhs1, hrhs1a, hrhs1b] at hcs1
    have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin K → Bool × Bool))
      (fun u ↦ |Z u|) (fun u ↦ Z u ^ 2)
    rw [Finset.sum_congr rfl fun u _ ↦ show |Z u| * Z u ^ 2 = |Z u| ^ 3 by
        rw [← sq_abs (Z u)]; ring,
      Finset.sum_congr rfl fun u _ ↦ show |Z u| ^ 2 = Z u ^ 2 from sq_abs _,
      Finset.sum_congr rfl fun u _ ↦ show (Z u ^ 2) ^ 2 = Z u ^ 4 by ring,
      hsum_Z_sq] at hcs2
    have hpow4 : ((4 : ℝ) ^ K * (K : ℝ)) ^ 4 ≤
        (∑ u : Fin K → Bool × Bool, |Z u|) ^ 2 * ((4 : ℝ) ^ K * (K : ℝ) *
          ((4 : ℝ) ^ K * (3 * (K : ℝ) ^ 2))) := by
      calc ((4 : ℝ) ^ K * (K : ℝ)) ^ 4
          = (((4 : ℝ) ^ K * (K : ℝ)) ^ 2) ^ 2 := by ring
        _ ≤ ((∑ u, |Z u|) * (∑ u, |Z u| ^ 3)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hcs1 2
        _ = (∑ u, |Z u|) ^ 2 * (∑ u, |Z u| ^ 3) ^ 2 := mul_pow _ _ _
        _ ≤ (∑ u, |Z u|) ^ 2 * ((4 : ℝ) ^ K * (K : ℝ) * ∑ u, Z u ^ 4) :=
            mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
        _ ≤ (∑ u, |Z u|) ^ 2 * ((4 : ℝ) ^ K * (K : ℝ) * ((4 : ℝ) ^ K * (3 * (K : ℝ) ^ 2))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_Z4 (by positivity))
              (sq_nonneg _)
    have hdiv : (4 : ℝ) ^ (2 * K) * ((K : ℝ) / 3) ≤ (∑ u : Fin K → Bool × Bool, |Z u|) ^ 2 := by
      have hpos_den : 0 < (4 : ℝ) ^ K * (K : ℝ) * (3 * (K : ℝ) ^ 2) := by positivity
      have hmul : ((4 : ℝ) ^ (2 * K) * ((K : ℝ) / 3)) * ((4 : ℝ) ^ K * (K : ℝ) *
          ((4 : ℝ) ^ K * (3 * (K : ℝ) ^ 2))) ≤
          (∑ u : Fin K → Bool × Bool, |Z u|) ^ 2 * ((4 : ℝ) ^ K * (K : ℝ) *
            ((4 : ℝ) ^ K * (3 * (K : ℝ) ^ 2))) := by
        calc _ = ((4 : ℝ) ^ K * (K : ℝ)) ^ 4 := by
              rw [show (4 : ℝ) ^ (2 * K) = ((4 : ℝ) ^ K) ^ 2 by rw [← pow_mul, mul_comm]]; ring
          _ ≤ _ := hpow4
      exact le_of_mul_le_mul_right hmul (by positivity)
    calc (4 : ℝ) ^ K * Real.sqrt ((K : ℝ) / 3)
        = Real.sqrt ((4 : ℝ) ^ (2 * K) * ((K : ℝ) / 3)) := by
          rw [Real.sqrt_mul (by positivity), show (4 : ℝ) ^ (2 * K) = ((4 : ℝ) ^ K) ^ 2 by
            rw [← pow_mul, mul_comm], Real.sqrt_sq (by positivity)]
      _ ≤ Real.sqrt ((∑ u, |Z u|) ^ 2) := Real.sqrt_le_sqrt hdiv
      _ = ∑ u, |Z u| := Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  let Zp : (Fin K → Bool × Bool) → ℝ := fun u ↦ max (Z u) 0
  have hZp_sum : (4 : ℝ) ^ K * (Real.sqrt K / 4) ≤ ∑ u : Fin K → Bool × Bool, Zp u := by
    have h2Zp : ∑ u : Fin K → Bool × Bool, |Z u| = 2 * ∑ u, Zp u := by
      rw [Finset.sum_congr rfl fun u _ ↦ show |Z u| = 2 * Zp u - Z u by
        dsimp [Zp]; rcases le_total 0 (Z u) with h | h <;> simp [abs_of_nonneg, abs_of_nonpos, h];
          ring,
        Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_Z, sub_zero]
    have hrt3 : Real.sqrt K / 4 ≤ Real.sqrt ((K : ℝ) / 3) / 2 := by
      have hsq : (Real.sqrt K / 4) ^ 2 ≤ (Real.sqrt ((K : ℝ) / 3) / 2) ^ 2 := by
        rw [div_pow, div_pow, Real.sq_sqrt hK0.le, Real.sq_sqrt (by positivity)]; nlinarith
      exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq
    linarith [mul_le_mul_of_nonneg_left hrt3 (by positivity : 0 ≤ (4 : ℝ) ^ K)]
  have hgood_ge : (4 : ℝ) ^ K / 25 ≤ (E_good.card : ℝ) := by
    have hrt_K : (1300 : ℝ) ≤ Real.sqrt K := by
      have : (1300 : ℝ) ^ 2 ≤ (K : ℝ) := by linarith
      simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1300)] using Real.sqrt_le_sqrt this
    have hsub_ge : Real.sqrt K / 5 ≤ Real.sqrt K / 4 - 65 := by linarith
    have hcard_univ : (Finset.univ : Finset (Fin K → Bool × Bool)).card = 4 ^ K := by
      simp [Fintype.card_bool]
    have hZp_le : ∑ u : Fin K → Bool × Bool, (Zp u - 65) ≤ ∑ u ∈ E_good, Zp u := by
      rw [show (∑ u ∈ E_good, Zp u) = ∑ u : Fin K → Bool × Bool,
        if u ∈ E_good then Zp u else 0 by rw [Finset.sum_ite_mem, Finset.univ_inter]]
      refine Finset.sum_le_sum fun u _ ↦ ?_
      simp only [E_good, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hu : 65 ≤ Z u
      · simp [hu]
      · simp only [hu, ↓reduceIte]
        have : Zp u ≤ 65 := max_le (not_le.mp hu).le (by norm_num)
        linarith
    have hsum_ge : (4 : ℝ) ^ K * (Real.sqrt K / 5) ≤ ∑ u ∈ E_good, Zp u := by
      calc (4 : ℝ) ^ K * (Real.sqrt K / 5) ≤ (4 : ℝ) ^ K * (Real.sqrt K / 4 - 65) :=
            mul_le_mul_of_nonneg_left hsub_ge (by positivity)
        _ = (4 : ℝ) ^ K * (Real.sqrt K / 4) - (4 : ℝ) ^ K * 65 := by ring
        _ ≤ (∑ u, Zp u) - (Finset.univ.card : ℝ) * 65 := by
            rw [hcard_univ]; push_cast; linarith
        _ = ∑ u, (Zp u - 65) := by rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ u ∈ E_good, Zp u := hZp_le
    have hcs_good := Finset.sum_mul_sq_le_sq_mul_sq E_good (fun _ ↦ (1 : ℝ)) Zp
    simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, one_mul] at hcs_good
    have hZp_sq : ∑ u ∈ E_good, Zp u ^ 2 ≤ (4 : ℝ) ^ K * (K : ℝ) :=
      (Finset.sum_le_sum fun u _ ↦ show Zp u ^ 2 ≤ Z u ^ 2 by
        dsimp [Zp]; rcases le_total 0 (Z u) with h | h
        · rw [max_eq_left h]
        · rw [max_eq_right h, zero_pow two_ne_zero]; exact sq_nonneg _).trans
        ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ ↦ sq_nonneg _).trans_eq hsum_Z_sq)
    have hsq_g : ((4 : ℝ) ^ K * (Real.sqrt K / 5)) ^ 2 ≤
        (E_good.card : ℝ) * ((4 : ℝ) ^ K * (K : ℝ)) := by
      calc _ ≤ (∑ u ∈ E_good, Zp u) ^ 2 := pow_le_pow_left₀ (by positivity) hsum_ge 2
        _ ≤ (E_good.card : ℝ) * ∑ u ∈ E_good, Zp u ^ 2 := hcs_good
        _ ≤ (E_good.card : ℝ) * ((4 : ℝ) ^ K * (K : ℝ)) :=
            mul_le_mul_of_nonneg_left hZp_sq (Nat.cast_nonneg _)
    rw [mul_pow, div_pow, Real.sq_sqrt hK0.le] at hsq_g
    have hK4_pos : (0 : ℝ) < (4 : ℝ) ^ K * (K : ℝ) := by positivity
    have hmul : ((4 : ℝ) ^ K / 25) * ((4 : ℝ) ^ K * (K : ℝ)) ≤
        (E_good.card : ℝ) * ((4 : ℝ) ^ K * (K : ℝ)) := by
      calc _ = ((4 : ℝ) ^ K) ^ 2 * ((K : ℝ) / 5 ^ 2) := by ring
        _ ≤ _ := hsq_g
    exact le_of_mul_le_mul_right hmul hK4_pos
  have hsub_dec : E_good ⊆ E_dec ∪ E_bad := fun u hu ↦ by
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases hH : 4 * Real.sqrt K < |H u|
    · exact Or.inr ⟨Finset.mem_univ _, hH⟩
    · exact Or.inl ⟨Finset.mem_univ _, hdec_of u (Finset.mem_filter.mp hu).2 (not_lt.mp hH)⟩
  have hdec_card : (E_good.card : ℝ) - (E_bad.card : ℝ) ≤ (E_dec.card : ℝ) := by
    have hnat : E_good.card ≤ E_dec.card + E_bad.card :=
      (Finset.card_le_card hsub_dec).trans (Finset.card_union_le _ _)
    have : (E_good.card : ℝ) ≤ (E_dec.card : ℝ) + (E_bad.card : ℝ) := mod_cast hnat
    linarith
  have he₀_gt : (1 / 50 : ℝ) < e₀ := by
    rw [he₀_eq]
    have h1 : (4 : ℝ) ^ K * (1 / 25 - 1 / 128 : ℝ) ≤ (E_dec.card : ℝ) := by linarith
    have h2 : (1 / 25 - 1 / 128 : ℝ) ≤ (1 / 4 : ℝ) ^ K * (E_dec.card : ℝ) := by
      calc (1 / 25 - 1 / 128 : ℝ) = (1 / 4 : ℝ) ^ K * ((4 : ℝ) ^ K * (1 / 25 - 1 / 128 : ℝ)) := by
            rw [← mul_assoc, ← mul_pow, show (1 / 4 : ℝ) * 4 = 1 by norm_num, one_pow, one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  have he₁_nn : 0 ≤ e₁ := tsum_nonneg fun _ ↦ by
    split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
  linarith

end AttributeTestingNotes

end Papers.arxiv_2312_03867
