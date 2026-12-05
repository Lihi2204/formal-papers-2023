module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rotem Oshman and Tal Roth, "The Communication
   Complexity of Set Intersection Under Product Distributions", lipics-icalp-2023-95, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2023.95. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_icalp_2023_95.LowerBoundsCore
import CslibFrontier.Probability.Conditioning
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.Divergence.Pi
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.ProductConditioning
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Section 5 Low-KL Leaf Analysis (Theorem 3, Branch B)

Proves the low-KL leaf impossibility lemma (`branchB_leaf_prob_lt`) used in the proof of
**Theorem 3** in Section 5 of Oshman and Roth (ICALP 2023, DOI `10.4230/LIPIcs.ICALP.2023.95`):
when `m * p / k^2 ≥ 4 * ln 2 / 10^(-7)` and `1 ≤ m * p^k < 3 / 2`, any player-product leaf
distribution `pi Q` whose `Y`-marginal KL divergence from `hardDist m k p` is below
`(10^(-7) / 5) * (m * p / k^2)` cannot achieve weak-output accuracy `≥ 86 / 100`.
-/

public section

namespace Papers.lipics_icalp_2023_95

open Cslib.Probability Cslib.Probability.PMF
open scoped unitInterval

/-! ### Auxiliary elementary inequalities and protocol-leaf helpers -/

private theorem one_sub_sum_le_prod_one_sub {ι : Type*}
    (S : Finset ι) {q : ι → ℝ} (hq : ∀ i ∈ S, 0 ≤ q i ∧ q i ≤ 1) :
    1 - ∑ i ∈ S, q i ≤ ∏ i ∈ S, (1 - q i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hqa := hq a (Finset.mem_insert_self a s)
    have hqs : ∀ i ∈ s, 0 ≤ q i ∧ q i ≤ 1 := fun i hi ↦ hq i (Finset.mem_insert_of_mem hi)
    have hih := ih hqs
    have hsum_nn : 0 ≤ ∑ i ∈ s, q i := Finset.sum_nonneg fun i hi ↦ (hqs i hi).1
    have hmul : (1 - q a) * (1 - ∑ i ∈ s, q i) ≤ (1 - q a) * ∏ i ∈ s, (1 - q i) :=
      mul_le_mul_of_nonneg_left hih (sub_nonneg.mpr hqa.2)
    have hexpand : (1 - q a) * (1 - ∑ i ∈ s, q i) =
        1 - (q a + ∑ i ∈ s, q i) + q a * ∑ i ∈ s, q i := by ring
    have hprod_nn : 0 ≤ q a * ∑ i ∈ s, q i := mul_nonneg hqa.1 hsum_nn
    linarith

private theorem exp_neg_nineteen_twentieths_lt :
    Real.exp (-(19 / 20 : ℝ)) < 45 / 100 := by
  have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 19 / 20 by norm_num) 3
  have hval : (∑ i ∈ Finset.range 3, (19 / 20 : ℝ) ^ i / (i.factorial : ℝ)) = 1921 / 800 := by
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  rw [hval] at hsum
  rw [Real.exp_neg]
  calc
    (Real.exp (19 / 20 : ℝ))⁻¹ ≤ (1921 / 800 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) hsum
    _ < 45 / 100 := by norm_num

private theorem klDivNats_pi_eq_sum {k : ℕ} {α : Type*} [Fintype α]
    {P Q : Fin k → PMF α} (h : ∀ ℓ, (P ℓ).support ⊆ (Q ℓ).support) :
    klDivNats (pi P) (pi Q) = ∑ ℓ : Fin k, klDivNats (P ℓ) (Q ℓ) := by
  simp_rw [klDivNats_eq]
  exact sum_mul_log_div_pi h

/-- Pushforward event probability under `PMF.map` equals preimage probability. -/
theorem toOuterMeasure_map_apply_toReal {α β : Type*} [Finite α] [Finite β]
    (p : PMF α) (f : α → β) (E : Set β) :
    ((p.map f).toOuterMeasure E).toReal = (p.toOuterMeasure (f ⁻¹' E)).toReal := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype β := Fintype.ofFinite β
  rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal]
  have hsum := sum_map_mul p f (fun b ↦ if b ∈ E then (1 : ℝ) else 0)
  simp only [mul_ite, mul_one, mul_zero] at hsum
  calc
    (∑ b : β, @ite ℝ (b ∈ E) (Classical.propDecidable _) ((p.map f) b).toReal 0)
        = ∑ b : β, if b ∈ E then ((p.map f) b).toReal else 0 :=
          Finset.sum_congr rfl fun b _ ↦ by by_cases h : b ∈ E <;> simp [h]
    _ = ∑ a : α, if f a ∈ E then (p a).toReal else 0 := hsum
    _ = ∑ a : α, @ite ℝ (a ∈ f ⁻¹' E) (Classical.propDecidable _) (p a).toReal 0 :=
          Finset.sum_congr rfl fun a _ ↦ by
            by_cases h : f a ∈ E
            · have hm : a ∈ f ⁻¹' E := h; simp [h, hm]
            · have hm : a ∉ f ⁻¹' E := h; simp [h, hm]


/-! ### Branch B: Prefix-chain-rule bound on the zero-intersection probability -/

/-- Under a product distribution `pi Q_Y` on `Input m k` whose KL divergence from `hardDist m k p`
is smaller than `10^(-7) * (m * p / k^2)`, the probability that `S_i = 0` on all `i ∈ G` (where
`|G| ≥ 0.999 * m` and `m * p^k ≥ 1`) is strictly less than `45 / 100`. -/
private theorem branchB_zero_intersection_lt {m k : ℕ} {p : I}
    (hk : 2 ≤ k) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hmpk : 1 ≤ (m : ℝ) * (p : ℝ) ^ k)
    (G : Finset (Fin m)) (hG_card : (999 / 1000 : ℝ) * (m : ℝ) ≤ (G.card : ℝ))
    (Q_Y : Fin k → PMF (Fin m → Bool))
    (hkl : klDivNats (pi Q_Y) (pi fun _ : Fin k ↦ pi fun _ : Fin m ↦ coin p) <
      (1 / 10000000 : ℝ) * ((m : ℝ) * (p : ℝ) / (k : ℝ) ^ 2)) :
    ((pi Q_Y).toOuterMeasure {y : Input m k | ∀ i ∈ G, intersectionBit y i = false}).toReal <
      45 / 100 := by
  classical
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hcoin_supp : ∀ b : Bool, b ∈ (coin p).support := fun b ↦ by
    rw [PMF.mem_support_iff]
    intro hz
    have htr : (coin p b).toReal = 0 := by simp [hz]
    rw [coin_apply_toReal] at htr
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true] at htr <;> linarith
  have hpi_supp : ∀ ℓ : Fin k, (Q_Y ℓ).support ⊆ (pi fun _ : Fin m ↦ coin p).support := by
    intro ℓ x _
    rw [mem_support_pi_iff]
    intro i; exact hcoin_supp (x i)
  have hkl_sum :
      (∑ ℓ : Fin k, klDivNats (Q_Y ℓ) (pi fun _ : Fin m ↦ coin p)) <
        (1 / 10000000 : ℝ) * ((m : ℝ) * (p : ℝ) / (k : ℝ) ^ 2) := by
    rwa [← klDivNats_pi_eq_sum hpi_supp]
  -- Suppose for contradiction that `Pr[W m] ≥ 45 / 100`.
  by_contra hge
  push Not at hge
  let W (t : ℕ) : Set (Input m k) :=
    {y | ∀ r : Fin m, r ∈ G → r.val < t → intersectionBit y r = false}
  have hWm_eq : W m = {y : Input m k | ∀ i ∈ G, intersectionBit y i = false} := by
    ext y; simp [W]
  have hW_anti : ∀ t ≤ m, W m ⊆ W t := fun t ht y hy r hrG hrt ↦ hy r hrG (lt_of_lt_of_le hrt ht)
  have hW_ge : ∀ t ≤ m, (45 / 100 : ℝ) ≤ ((pi Q_Y).toOuterMeasure (W t)).toReal := by
    intro t ht
    rw [← hWm_eq] at hge
    exact hge.trans (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
      ((pi Q_Y).toOuterMeasure.mono (hW_anti t ht)))
  have hW_pos : ∀ t ≤ m, 0 < ((pi Q_Y).toOuterMeasure (W t)).toReal := fun t ht ↦
    lt_of_lt_of_le (by norm_num) (hW_ge t ht)
  let succRate (i : Fin m) : ℝ :=
    ((pi Q_Y).toOuterMeasure (W i.val ∩ {y | intersectionBit y i = true})).toReal /
      ((pi Q_Y).toOuterMeasure (W i.val)).toReal
  have hsucc_nn : ∀ i : Fin m, 0 ≤ succRate i := fun i ↦
    div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hsucc_le1 : ∀ i : Fin m, succRate i ≤ 1 := fun i ↦ by
    rw [div_le_one (hW_pos i.val i.isLt.le)]
    exact ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
      ((pi Q_Y).toOuterMeasure.mono Set.inter_subset_left)
  -- Telescoping product: `Pr[W t] = ∏_{i ∈ G, i < t} (1 - succRate i)`.
  have htele : ∀ (t : ℕ) (ht : t ≤ m),
      ((pi Q_Y).toOuterMeasure (W t)).toReal =
        ∏ i ∈ G.filter (fun i : Fin m ↦ i.val < t), (1 - succRate i) := by
    intro t ht
    induction t with
    | zero =>
      have hW0 : W 0 = Set.univ := by ext y; simp [W]
      have hempty : G.filter (fun i : Fin m ↦ i.val < 0) = ∅ := by ext i; simp
      rw [hW0, hempty, Finset.prod_empty, toOuterMeasure_apply_toReal]
      simpa using sum_toReal (pi Q_Y)
    | succ t ih =>
      have ht_lt : t < m := ht
      let iT : Fin m := ⟨t, ht_lt⟩
      by_cases hiG : iT ∈ G
      · have hfilt :
            G.filter (fun i : Fin m ↦ i.val < t + 1) =
              insert iT (G.filter (fun i : Fin m ↦ i.val < t)) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_insert, Fin.ext_iff, iT]
          constructor
          · rintro ⟨hi, hlt⟩
            by_cases heq : i.val = t
            · exact Or.inl heq
            · exact Or.inr ⟨hi, by omega⟩
          · rintro (heq | ⟨hi, hlt⟩)
            · refine ⟨?_, by omega⟩
              have : i = iT := Fin.ext heq
              rwa [this]
            · exact ⟨hi, by omega⟩
        have hnotmem : iT ∉ G.filter (fun i : Fin m ↦ i.val < t) := by simp [iT]
        have hW_add :
            ((pi Q_Y).toOuterMeasure (W (t + 1))).toReal +
                ((pi Q_Y).toOuterMeasure (W t ∩ {y | intersectionBit y iT = true})).toReal =
              ((pi Q_Y).toOuterMeasure (W t)).toReal := by
          rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          have hstep_iff : y ∈ W (t + 1) ↔ y ∈ W t ∧ intersectionBit y iT = false := by
            simp only [W, Set.mem_ofPred_eq]
            constructor
            · intro h
              exact ⟨fun r hrG hrt ↦ h r hrG (by omega), h iT hiG (by simp [iT])⟩
            · rintro ⟨h1, h2⟩ r hrG hrt
              by_cases hr : r.val = t
              · have : r = iT := Fin.ext hr; rwa [this]
              · exact h1 r hrG (by omega)
          by_cases hWt : y ∈ W t
          · cases hbit : intersectionBit y iT
            · have hmem1 : y ∈ W (t + 1) := hstep_iff.mpr ⟨hWt, hbit⟩
              have hnot2 : y ∉ W t ∩ {y | intersectionBit y iT = true} := by simp [hbit]
              simp [hWt, hmem1, hnot2]
            · have hnot1 : y ∉ W (t + 1) := fun h ↦ by
                have := (hstep_iff.mp h).2; rw [hbit] at this; exact Bool.noConfusion this
              have hmem2 : y ∈ W t ∩ {y | intersectionBit y iT = true} := ⟨hWt, hbit⟩
              simp [hWt, hnot1, hmem2]
          · have hnot1 : y ∉ W (t + 1) := fun h ↦ hWt (hstep_iff.mp h).1
            have hnot2 : y ∉ W t ∩ {y | intersectionBit y iT = true} := fun h ↦ hWt h.1
            simp [hWt, hnot1, hnot2]
        have hstep_mul :
            ((pi Q_Y).toOuterMeasure (W (t + 1))).toReal =
              ((pi Q_Y).toOuterMeasure (W t)).toReal * (1 - succRate iT) := by
          have hpos := (hW_pos t ht_lt.le).ne'
          simp only [succRate, iT]
          field_simp [hpos]
          linarith
        rw [hstep_mul, ih ht_lt.le, hfilt, Finset.prod_insert hnotmem, mul_comm]
      · have hfilt :
            G.filter (fun i : Fin m ↦ i.val < t + 1) =
              G.filter (fun i : Fin m ↦ i.val < t) := by
          ext i
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hi, hlt⟩
            refine ⟨hi, ?_⟩
            by_contra hge'
            have heq : i = iT := Fin.ext (by simp only [iT]; omega)
            exact hiG (heq ▸ hi)
          · rintro ⟨hi, hlt⟩; exact ⟨hi, by omega⟩
        have hWeq : W (t + 1) = W t := by
          ext y
          simp only [W, Set.mem_ofPred_eq]
          constructor
          · intro h r hrG hrt; exact h r hrG (by omega)
          · intro h r hrG hrt
            by_cases heq : r.val = t
            · exact absurd (Fin.ext (show r.val = iT.val from heq) ▸ hrG) hiG
            · exact h r hrG (by omega)
        rw [hWeq, hfilt, ih ht_lt.le]
  have hWm_prod :
      ((pi Q_Y).toOuterMeasure (W m)).toReal = ∏ i ∈ G, (1 - succRate i) := by
    have hfilt : G.filter (fun i : Fin m ↦ i.val < m) = G := by ext i; simp
    simpa [hfilt] using htele m le_rfl
  -- Prefix KL analysis at every coordinate `i ∈ G`.
  let α : ℝ := 1 / (100 * (k : ℝ))
  have hα0 : 0 < α := by positivity
  have hα1 : α < 1 / 2 := by
    simp only [α]
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have h1mα_pow : (99 / 100 : ℝ) ≤ (1 - α) ^ k := by
    have h := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -α) k
    have hka : (k : ℝ) * α = 1 / 100 := by simp only [α]; field_simp [hk_pos.ne']
    have h1 : 1 + (k : ℝ) * (-α) = 99 / 100 := by linarith
    have h2 : 1 + (-α) = 1 - α := by ring
    rw [h1, h2] at h
    exact h
  -- For each `i : Fin m`, define prefix joint distributions and bad-prefix mass `bMass i`.
  let joint (i : Fin m) (ℓ : Fin k) : PMF ((Fin i.val → Bool) × Bool) :=
    (Q_Y ℓ).map fun x ↦ (prefixVec i.castSucc x, x i)
  let prefDist (i : Fin m) (ℓ : Fin k) : PMF (Fin i.val → Bool) :=
    (Q_Y ℓ).map (prefixVec i.castSucc)
  have hjoint_fst : ∀ i ℓ, (joint i ℓ).map Prod.fst = prefDist i ℓ := fun i ℓ ↦ by
    simp [joint, prefDist, PMF.map_comp, Function.comp_def]
  let qCond (i : Fin m) (ℓ : Fin k) (v : Fin i.val → Bool) : ℝ :=
    (conditionalSnd (joint i ℓ) v true).toReal
  let WPref (i : Fin m) : Set (Fin k → Fin i.val → Bool) :=
    {u | ∀ r : Fin m, r ∈ G → (hr : r.val < i.val) → ∃ ℓ : Fin k, u ℓ ⟨r.val, hr⟩ = false}
  let DStep (i : Fin m) (u : Fin k → Fin i.val → Bool) : ℝ :=
    ∑ ℓ : Fin k, binaryKL (qCond i ℓ (u ℓ)) (p : ℝ)
  let Bad (i : Fin m) : Set (Fin k → Fin i.val → Bool) :=
    {u | u ∈ WPref i ∧ (p : ℝ) * α ^ 2 / 4 ≤ DStep i u}
  let bMass (i : Fin m) : ℝ := ((pi (prefDist i)).toOuterMeasure (Bad i)).toReal
  have hbMass_nn : ∀ i, 0 ≤ bMass i := fun _ ↦ ENNReal.toReal_nonneg
  -- Relate `W i.val` and `W i.val ∩ {S_i = true}` to `pi (prefDist i)` and `qCond`.
  have hW_eq_pref : ∀ i : Fin m,
      ((pi Q_Y).toOuterMeasure (W i.val)).toReal =
        ((pi (prefDist i)).toOuterMeasure (WPref i)).toReal := by
    intro i
    have hmap : (pi Q_Y).map (fun y ℓ ↦ prefixVec i.castSucc (y ℓ)) = pi (prefDist i) :=
      (pi_map Q_Y (fun _ ↦ prefixVec i.castSucc)).symm
    have hpre : W i.val = (fun y ℓ ↦ prefixVec i.castSucc (y ℓ)) ⁻¹' WPref i := by
      ext y
      simp only [W, WPref, Set.mem_preimage, Set.mem_ofPred_eq]
      constructor
      · intro h r hrG hri
        have hfalse := h r hrG hri
        rw [intersectionBit_eq_false_iff] at hfalse
        obtain ⟨ℓ, hℓ⟩ := hfalse
        exact ⟨ℓ, by simpa [prefixVec_apply] using hℓ⟩
      · intro h r hrG hri
        rw [intersectionBit_eq_false_iff]
        obtain ⟨ℓ, hℓ⟩ := h r hrG hri
        exact ⟨ℓ, by simpa [prefixVec_apply] using hℓ⟩
    rw [hpre, ← hmap]
    exact (toOuterMeasure_map_apply_toReal (pi Q_Y) (fun y ℓ ↦ prefixVec i.castSucc (y ℓ))
      (WPref i)).symm
  have hS_inter_eq : ∀ i : Fin m,
      ((pi Q_Y).toOuterMeasure (W i.val ∩ {y | intersectionBit y i = true})).toReal =
        ∑ u : Fin k → Fin i.val → Bool,
          if u ∈ WPref i then
            (pi (prefDist i) u).toReal * ∏ ℓ : Fin k, qCond i ℓ (u ℓ)
          else 0 := by
    intro i
    let F_i : Input m k → (Fin k → Fin i.val → Bool) × (Fin k → Bool) :=
      fun y ↦ (fun ℓ ↦ prefixVec i.castSucc (y ℓ), fun ℓ ↦ y ℓ i)
    have hmap_Fi :
        (pi Q_Y).map F_i =
          (pi (prefDist i)).bind fun u ↦
            (pi fun ℓ ↦ conditionalSnd (joint i ℓ) (u ℓ)).map (u, ·) := by
      have h1 : (pi Q_Y).map F_i =
          (pi (joint i)).map (fun outcome ↦ (fun ℓ ↦ (outcome ℓ).1, fun ℓ ↦ (outcome ℓ).2)) := by
        rw [show pi (joint i) = (pi Q_Y).map (fun y ℓ ↦ (prefixVec i.castSucc (y ℓ), y ℓ i)) from
          pi_map Q_Y (fun _ x ↦ (prefixVec i.castSucc x, x i)), PMF.map_comp]
        rfl
      rw [h1, pi_joint_eq_bind_conditionalSnd (joint i)]
      congr 1
      · congr 1; funext ℓ; exact hjoint_fst i ℓ
    let E_pair : Set ((Fin k → Fin i.val → Bool) × (Fin k → Bool)) :=
      {z | z.1 ∈ WPref i ∧ z.2 = fun _ ↦ true}
    have hpre : W i.val ∩ {y | intersectionBit y i = true} = F_i ⁻¹' E_pair := by
      ext y
      simp only [W, WPref, E_pair, F_i, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun r hrG hri ↦ ?_, funext fun ℓ ↦ (intersectionBit_eq_true_iff y i).mp h2 ℓ⟩
        obtain ⟨ℓ, hℓ⟩ := (intersectionBit_eq_false_iff y r).mp (h1 r hrG hri)
        exact ⟨ℓ, by simpa [prefixVec_apply] using hℓ⟩
      · rintro ⟨h1, h2⟩
        refine ⟨fun r hrG hri ↦ ?_, (intersectionBit_eq_true_iff y i).mpr fun ℓ ↦ congrFun h2 ℓ⟩
        obtain ⟨ℓ, hℓ⟩ := h1 r hrG hri
        exact (intersectionBit_eq_false_iff y r).mpr ⟨ℓ, by simpa [prefixVec_apply] using hℓ⟩
    have hmeas_eq :
        ((pi Q_Y).toOuterMeasure (F_i ⁻¹' E_pair)).toReal =
          (((pi Q_Y).map F_i).toOuterMeasure E_pair).toReal :=
      (toOuterMeasure_map_apply_toReal (pi Q_Y) F_i E_pair).symm
    rw [hpre, hmeas_eq, hmap_Fi, toOuterMeasure_apply_toReal]
    have hpair_apply : ∀ u : Fin k → Fin i.val → Bool,
        (((pi (prefDist i)).bind fun u' ↦
            (pi fun ℓ ↦ conditionalSnd (joint i ℓ) (u' ℓ)).map (u', ·))
            (u, fun _ ↦ true)).toReal =
          (pi (prefDist i) u).toReal * ∏ ℓ : Fin k, qCond i ℓ (u ℓ) := by
      intro u
      rw [PMF.bind_apply, tsum_eq_single u]
      · rw [PMF.map_apply, tsum_eq_single (fun _ : Fin k ↦ true)]
        · simp [pi_apply, ENNReal.toReal_mul, ENNReal.toReal_prod, qCond]
        · intro v hv
          have : (u, fun _ : Fin k ↦ true) ≠ (u, v) := fun h ↦ hv (congrArg Prod.snd h).symm
          simp [this]
      · intro u' hu'
        have hz : ((pi fun ℓ ↦ conditionalSnd (joint i ℓ) (u' ℓ)).map (u', ·))
            (u, fun _ ↦ true) = 0 := by
          rw [PMF.map_apply, tsum_eq_zero_iff]
          intro v
          have : (u, fun _ : Fin k ↦ true) ≠ (u', v) := fun h ↦ hu' (congrArg Prod.fst h).symm
          simp [this]
        simp [hz]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_eq_single (fun _ : Fin k ↦ true)]
    · by_cases hu : u ∈ WPref i
      · have hmem : (u, fun _ : Fin k ↦ true) ∈ E_pair := ⟨hu, rfl⟩
        simp only [hmem, hu, ↓reduceIte]
        exact hpair_apply u
      · have hnot : (u, fun _ : Fin k ↦ true) ∉ E_pair := fun h ↦ hu h.1
        simp only [hnot, hu, ↓reduceIte]
    · intro v _ hv
      have hnot : (u, v) ∉ E_pair := fun h ↦ hv h.2
      simp [hnot]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Lower bound `succRate i` in terms of `bMass i`.
  have hsucc_ge : ∀ i : Fin m,
      (1 - bMass i / (45 / 100)) * ((99 / 100) * (p : ℝ) ^ k) ≤ succRate i := by
    intro i
    have hgood_prod : ∀ u : Fin k → Fin i.val → Bool,
        u ∈ WPref i → u ∉ Bad i →
          (99 / 100 : ℝ) * (p : ℝ) ^ k ≤ ∏ ℓ : Fin k, qCond i ℓ (u ℓ) := by
      intro u huW huNotBad
      have hD_lt : DStep i u < (p : ℝ) * α ^ 2 / 4 := by
        by_contra hge'
        push Not at hge'
        exact huNotBad ⟨huW, hge'⟩
      have hfactor : ∀ ℓ : Fin k, (1 - α) * (p : ℝ) ≤ qCond i ℓ (u ℓ) := by
        intro ℓ
        have hqIcc : qCond i ℓ (u ℓ) ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one
            (by simpa only [ENNReal.ofReal_one] using PMF.coe_le_one _ _)⟩
        have hterm_le : binaryKL (qCond i ℓ (u ℓ)) (p : ℝ) ≤ DStep i u := by
          refine Finset.single_le_sum (f := fun ℓ' ↦ binaryKL (qCond i ℓ' (u ℓ')) (p : ℝ))
            (fun ℓ' _ ↦ ?_) (Finset.mem_univ ℓ)
          exact binaryKL_nonneg
            ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one
              (by simpa only [ENNReal.ofReal_one] using PMF.coe_le_one _ _)⟩
            ⟨hp0.le, hp1.le⟩
        exact (mem_Ioo_of_binaryKL_lt hp0 hp1 hqIcc hα0 hα1 (lt_of_le_of_lt hterm_le hD_lt)).1.le
      calc
        (99 / 100 : ℝ) * (p : ℝ) ^ k
            ≤ (1 - α) ^ k * (p : ℝ) ^ k :=
              mul_le_mul_of_nonneg_right h1mα_pow (pow_nonneg hp0.le k)
        _ = ((1 - α) * (p : ℝ)) ^ k := (mul_pow _ _ k).symm
        _ = ∏ _ℓ : Fin k, ((1 - α) * (p : ℝ)) := by simp
        _ ≤ ∏ ℓ : Fin k, qCond i ℓ (u ℓ) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ mul_nonneg (by linarith) hp0.le)
                (fun ℓ _ ↦ hfactor ℓ)
    have hnum_ge :
        (((pi Q_Y).toOuterMeasure (W i.val)).toReal - bMass i) * ((99 / 100) * (p : ℝ) ^ k) ≤
          ((pi Q_Y).toOuterMeasure (W i.val ∩ {y | intersectionBit y i = true})).toReal := by
      rw [hW_eq_pref i, hS_inter_eq i]
      have hdiff_sum :
          ((pi (prefDist i)).toOuterMeasure (WPref i)).toReal - bMass i =
            ∑ u : Fin k → Fin i.val → Bool,
              if u ∈ WPref i ∧ u ∉ Bad i then (pi (prefDist i) u).toReal else 0 := by
        simp only [bMass]
        rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        by_cases huW : u ∈ WPref i
        · by_cases huB : u ∈ Bad i
          · simp [huW, huB]
          · simp [huW, huB]
        · have huB : u ∉ Bad i := fun h ↦ huW h.1
          simp [huW, huB]
      rw [hdiff_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun u _ ↦ ?_
      by_cases huW : u ∈ WPref i
      · by_cases huB : u ∈ Bad i
        · simp only [huW, huB, not_true_eq_false, and_false, ↓reduceIte, zero_mul]
          exact mul_nonneg ENNReal.toReal_nonneg
            (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
        · simp only [huW, huB, not_false_eq_true, and_self, ↓reduceIte]
          exact mul_le_mul_of_nonneg_left (hgood_prod u huW huB) ENNReal.toReal_nonneg
      · simp [huW]
    have hWpos := hW_pos i.val i.isLt.le
    have hWge := hW_ge i.val i.isLt.le
    have hdiv1 :
        (1 - bMass i / ((pi Q_Y).toOuterMeasure (W i.val)).toReal) * ((99 / 100) * (p : ℝ) ^ k) ≤
          succRate i := by
      simp only [succRate]
      rw [le_div_iff₀ hWpos]
      have hEq :
          (1 - bMass i / ((pi Q_Y).toOuterMeasure (W i.val)).toReal) * ((99 / 100) * (p : ℝ) ^ k) *
              ((pi Q_Y).toOuterMeasure (W i.val)).toReal =
            (((pi Q_Y).toOuterMeasure (W i.val)).toReal -
              bMass i) * ((99 / 100) * (p : ℝ) ^ k) := by
        field_simp [hWpos.ne']
      rw [hEq]
      exact hnum_ge
    have hdiv2 :
        bMass i / ((pi Q_Y).toOuterMeasure (W i.val)).toReal ≤ bMass i / (45 / 100) :=
      div_le_div_of_nonneg_left (hbMass_nn i) (by norm_num) hWge
    have hstep :
        (1 - bMass i / (45 / 100)) * ((99 / 100) * (p : ℝ) ^ k) ≤
          (1 - bMass i / ((pi Q_Y).toOuterMeasure (W i.val)).toReal) *
            ((99 / 100) * (p : ℝ) ^ k) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by norm_num) (pow_nonneg hp0.le k))
    exact hstep.trans hdiv1
  -- Markov + finite-prefix KL chain rule on `∑ i ∈ G, bMass i`.
  have hbMass_markov : ∀ i : Fin m,
      bMass i * ((p : ℝ) * α ^ 2 / 4) ≤
        ∑ ℓ : Fin k, ∑ v : Fin i.val → Bool,
          (prefDist i ℓ v).toReal * klDivNats (conditionalSnd (joint i ℓ) v) (coin p) := by
    intro i
    have h1 :
        bMass i * ((p : ℝ) * α ^ 2 / 4) ≤
          ∑ u : Fin k → Fin i.val → Bool, (pi (prefDist i) u).toReal * DStep i u := by
      simp only [bMass]
      rw [toOuterMeasure_apply_toReal, Finset.sum_mul]
      refine Finset.sum_le_sum fun u _ ↦ ?_
      by_cases huB : u ∈ Bad i
      · rw [ite_eq_left huB]
        exact mul_le_mul_of_nonneg_left huB.2 ENNReal.toReal_nonneg
      · rw [ite_eq_right huB, zero_mul]
        refine mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun ℓ _ ↦ binaryKL_nonneg ?_ ?_)
        · exact ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one
            (by simpa only [ENNReal.ofReal_one] using PMF.coe_le_one _ _)⟩
        · exact ⟨hp0.le, hp1.le⟩
    have h2 :
        (∑ u : Fin k → Fin i.val → Bool, (pi (prefDist i) u).toReal * DStep i u) =
          ∑ ℓ : Fin k, ∑ v : Fin i.val → Bool,
            (prefDist i ℓ v).toReal * klDivNats (conditionalSnd (joint i ℓ) v) (coin p) := by
      have hs := sum_pi_mul_sum (prefDist i) (fun ℓ v ↦ binaryKL (qCond i ℓ v) (p : ℝ))
      refine hs.trans (Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_)
      rw [klDivNats_bool_eq_binaryKL _ hp0 hp1]
    exact h1.trans h2.le
  have hbMass_sum_lt : ∑ i ∈ G, bMass i < (4 / 1000 : ℝ) * (m : ℝ) := by
    have hsum_step :
        (∑ i ∈ G, bMass i) * ((p : ℝ) * α ^ 2 / 4) ≤
          ∑ ℓ : Fin k, klDivNats (Q_Y ℓ) (pi fun _ : Fin m ↦ coin p) := by
      rw [Finset.sum_mul]
      calc
        ∑ i ∈ G, bMass i * ((p : ℝ) * α ^ 2 / 4)
            ≤ ∑ i : Fin m, bMass i * ((p : ℝ) * α ^ 2 / 4) :=
              Finset.sum_le_univ_sum_of_nonneg fun i ↦ mul_nonneg (hbMass_nn i) (by positivity)
        _ ≤ ∑ i : Fin m, ∑ ℓ : Fin k, ∑ v : Fin i.val → Bool,
              (prefDist i ℓ v).toReal * klDivNats (conditionalSnd (joint i ℓ) v) (coin p) :=
              Finset.sum_le_sum fun i _ ↦ hbMass_markov i
        _ = ∑ ℓ : Fin k, ∑ i : Fin m, ∑ v : Fin i.val → Bool,
              (prefDist i ℓ v).toReal * klDivNats (conditionalSnd (joint i ℓ) v) (coin p) :=
              Finset.sum_comm
        _ = ∑ ℓ : Fin k, klDivNats (Q_Y ℓ) (pi fun _ : Fin m ↦ coin p) := by
              refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
              exact (klDivNats_pi_chain_rule (Q_Y ℓ) (fun _ : Fin m ↦ coin p) (hpi_supp ℓ)).symm
    have hstrict := lt_of_le_of_lt hsum_step hkl_sum
    have hfac_eq : (p : ℝ) * α ^ 2 / 4 = (p : ℝ) / (40000 * (k : ℝ) ^ 2) := by
      simp only [α]; field_simp [hk_pos.ne']; ring
    rw [hfac_eq] at hstrict
    have hpos_f : 0 < (p : ℝ) / (k : ℝ) ^ 2 := by positivity
    have hmul_eq :
        ((∑ i ∈ G, bMass i) / 40000) * ((p : ℝ) / (k : ℝ) ^ 2) <
          ((1 / 10000000 : ℝ) * (m : ℝ)) * ((p : ℝ) / (k : ℝ) ^ 2) := by
      have hL : (∑ i ∈ G, bMass i) * ((p : ℝ) / (40000 * (k : ℝ) ^ 2)) =
          ((∑ i ∈ G, bMass i) / 40000) * ((p : ℝ) / (k : ℝ) ^ 2) := by ring
      have hR : (1 / 10000000 : ℝ) * ((m : ℝ) * (p : ℝ) / (k : ℝ) ^ 2) =
          ((1 / 10000000 : ℝ) * (m : ℝ)) * ((p : ℝ) / (k : ℝ) ^ 2) := by ring
      linarith
    have hcancel := lt_of_mul_lt_mul_right hmul_eq hpos_f.le
    linarith
  -- Sum `succRate i` over `i ∈ G` and derive `Pr[W m] < 45 / 100`, contradicting `hge`.
  have hsum_succ : (19 / 20 : ℝ) ≤ ∑ i ∈ G, succRate i := by
    have h1 :
        ∑ i ∈ G, (1 - bMass i / (45 / 100)) * ((99 / 100) * (p : ℝ) ^ k) ≤
          ∑ i ∈ G, succRate i :=
      Finset.sum_le_sum fun i _ ↦ hsucc_ge i
    have h2 :
        ∑ i ∈ G, (1 - bMass i / (45 / 100)) * ((99 / 100) * (p : ℝ) ^ k) =
          ((G.card : ℝ) - (∑ i ∈ G, bMass i) / (45 / 100)) * ((99 / 100) * (p : ℝ) ^ k) := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
        ← Finset.sum_div]
    have h3 : (989 / 1000 : ℝ) * (m : ℝ) ≤ (G.card : ℝ) - (∑ i ∈ G, bMass i) / (45 / 100) := by
      linarith [hG_card, hbMass_sum_lt]
    have h4 :
        (989 / 1000 : ℝ) * (m : ℝ) * ((99 / 100) * (p : ℝ) ^ k) ≤
          ((G.card : ℝ) - (∑ i ∈ G, bMass i) / (45 / 100)) * ((99 / 100) * (p : ℝ) ^ k) :=
      mul_le_mul_of_nonneg_right h3 (mul_nonneg (by norm_num) (pow_nonneg hp0.le k))
    have h5 : (19 / 20 : ℝ) ≤ (989 / 1000 : ℝ) * (m : ℝ) * ((99 / 100) * (p : ℝ) ^ k) := by
      have hEq : (989 / 1000 : ℝ) * (m : ℝ) * ((99 / 100) * (p : ℝ) ^ k) =
          (97911 / 100000 : ℝ) * ((m : ℝ) * (p : ℝ) ^ k) := by ring
      linarith [hmpk]
    linarith
  have hWm_lt : ((pi Q_Y).toOuterMeasure (W m)).toReal < 45 / 100 := by
    rw [hWm_prod]
    calc
      ∏ i ∈ G, (1 - succRate i)
          ≤ ∏ i ∈ G, Real.exp (-(succRate i)) :=
            Finset.prod_le_prod₀ (fun i _ ↦ sub_nonneg.mpr (hsucc_le1 i))
              (fun i _ ↦ by
                simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(succRate i)))
      _ = Real.exp (∑ i ∈ G, -(succRate i)) := (Real.exp_sum G _).symm
      _ = Real.exp (-(∑ i ∈ G, succRate i)) := by rw [Finset.sum_neg_distrib]
      _ ≤ Real.exp (-(19 / 20 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      _ < 45 / 100 := exp_neg_nineteen_twentieths_lt
  rw [← hWm_eq] at hge
  linarith

/-! ### Branch B: Full low-KL leaf impossibility lemma -/

/-- **Branch B core lemma**: when `m * p / k^2 ≥ 4 * ln 2 / 10^(-7)`, `1 ≤ m * p^k < 3/2`, and a
player-product leaf distribution `pi Q` has `Y`-marginal KL divergence
`D_nats(pi Q_Y || hardDist m k p) < (10^(-7) / 5) * (m * p / k^2)`, any local weak-output strategy
`(decider, g)` has success probability strictly below `86 / 100`. -/
theorem branchB_leaf_prob_lt {m k : ℕ} {R : Type*} [Finite R] {p : I}
    (hk : 2 ≤ k) (hp0 : 0 < (p : ℝ))
    (hmpk1 : 1 ≤ (m : ℝ) * (p : ℝ) ^ k) (hmpk2 : (m : ℝ) * (p : ℝ) ^ k < 3 / 2)
    (hT0 : 4 * Real.log 2 / (1 / 10000000 : ℝ) ≤ (m : ℝ) * (p : ℝ) / (k : ℝ) ^ 2)
    (Q : Fin k → PMF ((Fin m → Bool) × R))
    (hkl : klDivNats (pi fun ℓ ↦ (Q ℓ).map Prod.fst)
        (pi fun _ : Fin k ↦ pi fun _ : Fin m ↦ coin p) <
      ((1 / 10000000 : ℝ) / 5) * ((m : ℝ) * (p : ℝ) / (k : ℝ) ^ 2))
    (decider : Fin m → Fin k) (g : Fin m → (Fin m → Bool) × R → Bool) :
    ((pi Q).toOuterMeasure (weakBlockEvent decider g)).toReal < 86 / 100 := by
  classical
  let _ : Fintype R := Fintype.ofFinite R
  let α_type := (Fin m → Bool) × R
  let Q_Y : Fin k → PMF (Fin m → Bool) := fun ℓ ↦ (Q ℓ).map Prod.fst
  let μ_m : Fin k → PMF (Fin m → Bool) := fun _ ↦ pi (fun _ : Fin m ↦ coin p)
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hp1_le : (p : ℝ) ≤ 1 := p.2.2
  -- Show `m > 10^6`, hence `p^k < 1/5` and `p < 1` and `p^(k-1) < 45/100`.
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hm_large : (100000 : ℝ) < (m : ℝ) := by
    have h1 : (20000000 : ℝ) < 4 * Real.log 2 / (1 / 10000000 : ℝ) := by linarith
    have h2 : (m : ℝ) * (p : ℝ) / (k : ℝ) ^ 2 ≤ (m : ℝ) / 4 := by
      have hnum : (m : ℝ) * (p : ℝ) ≤ (m : ℝ) := mul_le_of_le_one_right (Nat.cast_nonneg m) hp1_le
      have hden : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
      calc
        (m : ℝ) * (p : ℝ) / (k : ℝ) ^ 2 ≤ (m : ℝ) / (k : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ (m : ℝ) / 4 := div_le_div_of_nonneg_left (Nat.cast_nonneg m) (by norm_num) hden
    linarith
  have hpk_lt : (p : ℝ) ^ k < 1 / 5 := by
    have hm_pos : (0 : ℝ) < m := by linarith
    have h1 : (p : ℝ) ^ k < (3 / 2) / (m : ℝ) := (lt_div_iff₀ hm_pos).mpr (by linarith)
    have h2 : (3 / 2) / (m : ℝ) < 1 / 5 := by
      rw [div_lt_div_iff₀ hm_pos (by norm_num)]; linarith
    linarith
  have hp1 : (p : ℝ) < 1 := by
    by_contra hge
    push Not at hge
    have hp_eq : (p : ℝ) = 1 := le_antisymm hp1_le hge
    rw [hp_eq, one_pow] at hpk_lt
    norm_num at hpk_lt
  have hpk1_lt : (p : ℝ) ^ (k - 1) < 45 / 100 := by
    have hsq : ((p : ℝ) ^ (k - 1)) ^ 2 ≤ (p : ℝ) ^ k := by
      rw [← pow_mul]
      exact pow_le_pow_of_le_one hp0.le hp1.le (by omega)
    have hnn : 0 ≤ (p : ℝ) ^ (k - 1) := pow_nonneg hp0.le _
    nlinarith
  have hcoin_supp : ∀ b : Bool, b ∈ (coin p).support := fun b ↦ by
    rw [PMF.mem_support_iff]
    intro hz
    have htr : (coin p b).toReal = 0 := by simp [hz]
    rw [coin_apply_toReal] at htr
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true] at htr <;> linarith
  have hpi_supp : ∀ (P : Fin k → PMF (Fin m → Bool)) (ℓ : Fin k),
      (P ℓ).support ⊆ (μ_m ℓ).support := fun P ℓ x _ ↦ by
    rw [mem_support_pi_iff]
    intro i; exact hcoin_supp (x i)
  -- Step 1: Bound the sum of coordinate binary KLs via `sum_sum_mul_log_div_map_le`.
  let marg (ℓ : Fin k) (i : Fin m) : ℝ := ((Q_Y ℓ).map (fun x ↦ x i) true).toReal
  have hmarg_kl_sum :
      (∑ i : Fin m, ∑ ℓ : Fin k, binaryKL (marg ℓ i) (p : ℝ)) <
        ((1 / 10000000 : ℝ) / 5) * ((m : ℝ) * (p : ℝ) / (k : ℝ) ^ 2) := by
    have hper_player : ∀ ℓ : Fin k,
        (∑ i : Fin m, binaryKL (marg ℓ i) (p : ℝ)) ≤ klDivNats (Q_Y ℓ) (μ_m ℓ) := by
      intro ℓ
      have hsub := sum_sum_mul_log_div_map_le (Q_Y ℓ) (fun _ : Fin m ↦ coin p) (hpi_supp Q_Y ℓ)
      have hEq :
          (∑ i : Fin m, binaryKL (marg ℓ i) (p : ℝ)) =
            ∑ i : Fin m, ∑ a : Bool,
              (((Q_Y ℓ).map fun u ↦ u i) a).toReal *
                Real.log ((((Q_Y ℓ).map fun u ↦ u i) a).toReal / (coin p a).toReal) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← klDivNats_eq, klDivNats_bool_eq_binaryKL ((Q_Y ℓ).map fun u ↦ u i) hp0 hp1]
      rw [hEq, klDivNats_eq]
      exact hsub
    calc
      ∑ i : Fin m, ∑ ℓ : Fin k, binaryKL (marg ℓ i) (p : ℝ)
          = ∑ ℓ : Fin k, ∑ i : Fin m, binaryKL (marg ℓ i) (p : ℝ) := Finset.sum_comm
      _ ≤ ∑ ℓ : Fin k, klDivNats (Q_Y ℓ) (μ_m ℓ) :=
            Finset.sum_le_sum fun ℓ _ ↦ hper_player ℓ
      _ = klDivNats (pi Q_Y) (pi μ_m) := (klDivNats_pi_eq_sum (hpi_supp Q_Y)).symm
      _ < ((1 / 10000000 : ℝ) / 5) * ((m : ℝ) * (p : ℝ) / (k : ℝ) ^ 2) := hkl
  -- Step 2: Define the good-coordinate set `G` with `|G| ≥ 0.999 * m`.
  let α : ℝ := 1 / (100 * (k : ℝ))
  have hα0 : 0 < α := by positivity
  have hα1 : α < 1 / 2 := by
    simp only [α]
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    linarith
  let G : Finset (Fin m) :=
    Finset.univ.filter fun i ↦ (∑ ℓ : Fin k, binaryKL (marg ℓ i) (p : ℝ)) < (p : ℝ) * α ^ 2 / 4
  have hG_card : (999 / 1000 : ℝ) * (m : ℝ) ≤ (G.card : ℝ) := by
    have hmarkov :
        ((Finset.univ \ G).card : ℝ) * ((p : ℝ) * α ^ 2 / 4) ≤
          ∑ i : Fin m, ∑ ℓ : Fin k, binaryKL (marg ℓ i) (p : ℝ) := by
      calc
        ((Finset.univ \ G).card : ℝ) * ((p : ℝ) * α ^ 2 / 4)
            = ∑ _i ∈ Finset.univ \ G, ((p : ℝ) * α ^ 2 / 4) := by simp
        _ ≤ ∑ i ∈ Finset.univ \ G, ∑ ℓ : Fin k, binaryKL (marg ℓ i) (p : ℝ) :=
              Finset.sum_le_sum fun i hi ↦ by
                have hnotG : i ∉ G := (Finset.mem_sdiff.mp hi).2
                by_contra hlt
                push Not at hlt
                exact hnotG (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
        _ ≤ ∑ i : Fin m, ∑ ℓ : Fin k, binaryKL (marg ℓ i) (p : ℝ) :=
              Finset.sum_le_univ_sum_of_nonneg fun i ↦
                Finset.sum_nonneg fun ℓ _ ↦ binaryKL_nonneg
                  ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one
                    (by simpa only [ENNReal.ofReal_one] using PMF.coe_le_one _ _)⟩
                  ⟨hp0.le, hp1.le⟩
    have hstrict := lt_of_le_of_lt hmarkov hmarg_kl_sum
    have hfac_eq : (p : ℝ) * α ^ 2 / 4 = (p : ℝ) / (40000 * (k : ℝ) ^ 2) := by
      simp only [α]; field_simp [hk_pos.ne']; ring
    rw [hfac_eq] at hstrict
    have hpos_f : 0 < (p : ℝ) / (k : ℝ) ^ 2 := by positivity
    have hmul_eq :
        (((Finset.univ \ G).card : ℝ) / 40000) * ((p : ℝ) / (k : ℝ) ^ 2) <
          (((1 / 10000000 : ℝ) / 5) * (m : ℝ)) * ((p : ℝ) / (k : ℝ) ^ 2) := by
      have hL : ((Finset.univ \ G).card : ℝ) * ((p : ℝ) / (40000 * (k : ℝ) ^ 2)) =
          (((Finset.univ \ G).card : ℝ) / 40000) * ((p : ℝ) / (k : ℝ) ^ 2) := by ring
      have hR : ((1 / 10000000 : ℝ) / 5) * ((m : ℝ) * (p : ℝ) / (k : ℝ) ^ 2) =
          (((1 / 10000000 : ℝ) / 5) * (m : ℝ)) * ((p : ℝ) / (k : ℝ) ^ 2) := by ring
      linarith
    have hbad_lt : ((Finset.univ \ G).card : ℝ) < (1 / 1000 : ℝ) * (m : ℝ) := by
      have hc := lt_of_mul_lt_mul_right hmul_eq hpos_f.le
      linarith
    have hadd_nat : (Finset.univ \ G).card + G.card = m := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ G)
      simpa using this
    have hadd_real : ((Finset.univ \ G).card : ℝ) + (G.card : ℝ) = (m : ℝ) := by
      exact_mod_cast hadd_nat
    linarith
  -- Step 3: For every `i ∈ G` and `j`, `∏_{ℓ ≠ j} marg ℓ i ≤ 46 / 100`.
  have hprod_G : ∀ (j : Fin k), ∀ i ∈ G,
      (∏ ℓ ∈ Finset.univ.erase j, (((Q ℓ).map Prod.fst).map (fun x ↦ x i) true).toReal) ≤
        46 / 100 := by
    intro j i hiG
    have hi_sum : ∑ ℓ : Fin k, binaryKL (marg ℓ i) (p : ℝ) < (p : ℝ) * α ^ 2 / 4 :=
      (Finset.mem_filter.mp hiG).2
    have hmarg_lt : ∀ ℓ : Fin k, marg ℓ i ≤ (1 + α) * (p : ℝ) := by
      intro ℓ
      have hqIcc : marg ℓ i ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one
          (by simpa only [ENNReal.ofReal_one] using PMF.coe_le_one _ _)⟩
      have hterm_le : binaryKL (marg ℓ i) (p : ℝ) ≤ ∑ ℓ' : Fin k, binaryKL (marg ℓ' i) (p : ℝ) :=
        Finset.single_le_sum (f := fun ℓ' ↦ binaryKL (marg ℓ' i) (p : ℝ))
          (fun ℓ' _ ↦ binaryKL_nonneg
            ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one
              (by simpa only [ENNReal.ofReal_one] using PMF.coe_le_one _ _)⟩
            ⟨hp0.le, hp1.le⟩) (Finset.mem_univ ℓ)
      exact (mem_Ioo_of_binaryKL_lt hp0 hp1 hqIcc hα0 hα1 (lt_of_le_of_lt hterm_le hi_sum)).2.le
    have hexp_100 : (1 + α) ^ (k - 1) ≤ Real.exp (1 / 100 : ℝ) := by
      calc
        (1 + α) ^ (k - 1)
            ≤ (Real.exp α) ^ (k - 1) :=
              pow_le_pow_left₀ (by linarith) (by simpa [add_comm] using Real.add_one_le_exp α) _
        _ = Real.exp (((k - 1 : ℕ) : ℝ) * α) := (Real.exp_nat_mul α (k - 1)).symm
        _ ≤ Real.exp (1 / 100 : ℝ) := by
              refine Real.exp_le_exp.mpr ?_
              have hle : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
              have hka : (k : ℝ) * α = 1 / 100 := by simp only [α]; field_simp [hk_pos.ne']
              have h1 := mul_le_mul_of_nonneg_right hle hα0.le
              linarith
    have hexp_bound : Real.exp (1 / 100 : ℝ) ≤ 102 / 100 := by
      have h := Real.exp_bound (show |(1 / 100 : ℝ)| ≤ 1 by norm_num) (show 0 < 2 by norm_num)
      rw [Finset.sum_range_succ, Finset.sum_range_one] at h
      have habs := abs_le.mp h
      norm_num [Nat.factorial] at habs
      linarith
    calc
      ∏ ℓ ∈ Finset.univ.erase j, (((Q ℓ).map Prod.fst).map (fun x ↦ x i) true).toReal
          ≤ ∏ _ℓ ∈ Finset.univ.erase j, ((1 + α) * (p : ℝ)) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ ENNReal.toReal_nonneg) (fun ℓ _ ↦ hmarg_lt ℓ)
      _ = ((1 + α) * (p : ℝ)) ^ (k - 1) := by
            simp [Finset.card_erase_of_mem (Finset.mem_univ j)]
      _ = (1 + α) ^ (k - 1) * (p : ℝ) ^ (k - 1) := mul_pow _ _ _
      _ ≤ (102 / 100 : ℝ) * (45 / 100 : ℝ) :=
            mul_le_mul (hexp_100.trans hexp_bound) hpk1_lt.le (pow_nonneg hp0.le _) (by norm_num)
      _ ≤ 46 / 100 := by norm_num
  -- Step 4: Case split on `∑ j, q_j ≥ 1 / 2` vs `< 1 / 2`.
  let F (j : Fin k) : Set α_type := {z | ∃ i ∈ G, decider i = j ∧ g i z = true}
  let q (j : Fin k) : ℝ := ((Q j).toOuterMeasure (F j)).toReal
  by_cases hsum_ge : (1 / 2 : ℝ) ≤ ∑ j : Fin k, q j
  · exact weakBlockEvent_lt_of_sum_flag_ge_half Q decider g G (46 / 100) le_rfl hprod_G hsum_ge
  · push Not at hsum_ge
    -- Subcase 2b: `∑ q_j < 1/2`. Condition `pi Q` on rectangle `A0 = {Z | ∀ j, Z j ∉ F j}`.
    let A0 : Set (Fin k → α_type) := {Z | ∀ j : Fin k, Z j ∉ F j}
    have hq_bounds : ∀ j : Fin k, 0 ≤ q j ∧ q j ≤ 1 := fun j ↦ by
      refine ⟨ENNReal.toReal_nonneg, ?_⟩
      rw [show q j = ((Q j).toOuterMeasure (F j)).toReal from rfl, toOuterMeasure_apply_toReal,
        ← sum_toReal (Q j)]
      refine Finset.sum_le_sum fun z _ ↦ ?_
      split_ifs
      · exact le_rfl
      · exact ENNReal.toReal_nonneg
    have hA0_prob : ((pi Q).toOuterMeasure A0).toReal = ∏ j : Fin k, (1 - q j) := by
      rw [toOuterMeasure_apply_toReal]
      have hfac : ∀ j : Fin k,
          (∑ z : α_type, if z ∉ F j then (Q j z).toReal else 0) = 1 - q j := by
        intro j
        have hsum1 : ∑ z : α_type, (Q j z).toReal = 1 := sum_toReal (Q j)
        have hcompl :
            (∑ z : α_type, if z ∉ F j then (Q j z).toReal else 0) +
                (∑ z : α_type, if z ∈ F j then (Q j z).toReal else 0) = 1 := by
          rw [← Finset.sum_add_distrib, ← hsum1]
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          by_cases hz : z ∈ F j <;> simp [hz]
        have hq_eq : q j = ∑ z : α_type, if z ∈ F j then (Q j z).toReal else 0 := by
          refine (toOuterMeasure_apply_toReal (Q j) (F j)).trans ?_
          exact Finset.sum_congr rfl fun z _ ↦ by split_ifs <;> rfl
        linarith
      have hprod_eq :
          (∑ Z : Fin k → α_type, if Z ∈ A0 then ((pi Q) Z).toReal else 0) =
            ∏ j : Fin k, ∑ z : α_type, if z ∉ F j then (Q j z).toReal else 0 := by
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun Z _ ↦ ?_
        by_cases hZ : Z ∈ A0
        · rw [ite_eq_left hZ, pi_apply, ENNReal.toReal_prod]
          symm; exact Finset.prod_congr rfl fun j _ ↦ ite_eq_left (hZ j)
        · rw [ite_eq_right hZ]
          have hnot : ¬ ∀ j : Fin k, Z j ∉ F j := hZ
          push Not at hnot
          obtain ⟨j₀, hj₀⟩ := hnot
          symm; exact Finset.prod_eq_zero (Finset.mem_univ j₀) (ite_eq_right (not_not.mpr hj₀))
      have hcongr_A0 :
          (∑ a : Fin k → α_type,
              @ite ℝ (a ∈ A0) (Classical.propDecidable _) ((pi Q) a).toReal 0) =
            ∑ Z : Fin k → α_type, if Z ∈ A0 then ((pi Q) Z).toReal else 0 :=
        Finset.sum_congr rfl fun Z _ ↦ by by_cases hZ : Z ∈ A0 <;> simp [hZ]
      rw [hcongr_A0, hprod_eq]
      exact Finset.prod_congr rfl fun j _ ↦ hfac j
    let lam : ℝ := ((pi Q).toOuterMeasure A0).toReal
    have hlam_gt_half : (1 / 2 : ℝ) < lam := by
      have h1 := one_sub_sum_le_prod_one_sub Finset.univ (fun j _ ↦ hq_bounds j)
      change 1 / 2 < ((pi Q).toOuterMeasure A0).toReal
      rw [hA0_prob]
      linarith
    have hlam_le1 : lam ≤ 1 := by
      simp only [lam, hA0_prob]
      calc
        ∏ j : Fin k, (1 - q j) ≤ ∏ _j : Fin k, (1 : ℝ) :=
          Finset.prod_le_prod₀ (fun j _ ↦ sub_nonneg.mpr (hq_bounds j).2)
            (fun j _ ↦ by linarith [(hq_bounds j).1])
        _ = 1 := by simp
    have hA0_nonempty : ∀ j : Fin k, ∃ z ∈ (F j)ᶜ, z ∈ (Q j).support := by
      intro j
      by_contra hnone
      push Not at hnone
      have hq1 : q j = 1 := by
        rw [show q j = ((Q j).toOuterMeasure (F j)).toReal from rfl, toOuterMeasure_apply_toReal,
          ← sum_toReal (Q j)]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        by_cases hz : z ∈ F j
        · simp [hz]
        · have hz0 : (Q j) z = 0 := (PMF.apply_eq_zero_iff _ _).mpr (hnone z hz)
          simp [hz, hz0]
      have h0 : ∏ j' : Fin k, (1 - q j') = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by linarith)
      have hlam0 : lam = 0 := by simp only [lam, hA0_prob, h0]
      linarith
    have hA0_supp : ∃ Z ∈ A0, Z ∈ (pi Q).support :=
      ⟨fun j ↦ (hA0_nonempty j).choose,
        fun j ↦ (hA0_nonempty j).choose_spec.1,
        (mem_support_pi_iff Q _).mpr fun j ↦ (hA0_nonempty j).choose_spec.2⟩
    -- Apply `filter_pi_rectangle` to keep product structure over players!
    let Qtilde : Fin k → PMF α_type := fun j ↦ (Q j).filter (F j)ᶜ (hA0_nonempty j)
    have hfilt_eq : pi Qtilde = (pi Q).filter A0 hA0_supp :=
      (filter_pi_rectangle Q (fun j ↦ (F j)ᶜ) hA0_supp).symm
    let Qtilde_Y : Fin k → PMF (Fin m → Bool) := fun j ↦ (Qtilde j).map Prod.fst
    have hkl_tilde : klDivNats (pi Qtilde_Y) (pi μ_m) <
        (1 / 10000000 : ℝ) * ((m : ℝ) * (p : ℝ) / (k : ℝ) ^ 2) := by
      -- Convex decomposition of `pi Q_Y` using `A0` and `A0ᶜ`.
      have hlog2_le : Real.log 2 ≤
        ((1 / 10000000 : ℝ) / 4) * ((m : ℝ) * (p : ℝ) / (k : ℝ) ^ 2) := by
        have hpos : (0 : ℝ) < 1 / 10000000 := by norm_num
        rw [div_le_iff₀ hpos] at hT0
        linarith
      by_cases hlam1 : lam = 1
      · -- If `lam = 1`, `pi Qtilde = pi Q`, so `pi Qtilde_Y = pi Q_Y`.
        have hQeq : pi Qtilde = pi Q := by
          rw [hfilt_eq]
          ext Z
          rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
            filter_apply_toReal]
          by_cases hZ : Z ∈ A0
          · rw [ite_eq_left hZ, show ((pi Q).toOuterMeasure A0).toReal = lam from rfl, hlam1,
              div_one]
          · rw [ite_eq_right hZ]
            have h0 : ((pi Q) Z).toReal = 0 := by
              have hsum_all :
                  (∑ Z' : Fin k → α_type, if Z' ∈ A0 then ((pi Q) Z').toReal else 0) =
                    ∑ Z' : Fin k → α_type, ((pi Q) Z').toReal := by
                have h1 : lam = ∑ Z' : Fin k → α_type,
                    if Z' ∈ A0 then ((pi Q) Z').toReal else 0 := by
                  refine (toOuterMeasure_apply_toReal (pi Q) A0).trans ?_
                  exact Finset.sum_congr rfl fun Z' _ ↦ by by_cases hZ' : Z' ∈ A0 <;> simp [hZ']
                rw [← h1, hlam1, sum_toReal (pi Q)]
              have hdiff0 :
                  (∑ Z' : Fin k → α_type, if Z' ∉ A0 then ((pi Q) Z').toReal else 0) = 0 := by
                have hsplit :
                    (∑ Z' : Fin k → α_type, if Z' ∈ A0 then ((pi Q) Z').toReal else 0) +
                        (∑ Z' : Fin k → α_type, if Z' ∉ A0 then ((pi Q) Z').toReal else 0) =
                      ∑ Z' : Fin k → α_type, ((pi Q) Z').toReal := by
                  rw [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun Z' _ ↦ ?_
                  by_cases hZ' : Z' ∈ A0 <;> simp [hZ']
                linarith
              have hterm := Finset.sum_eq_zero_iff_of_nonneg (fun Z' _ ↦ by
                split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]) |>.mp hdiff0 Z
                (Finset.mem_univ Z)
              simpa [hZ] using hterm
            exact h0.symm
        have hYeq : pi Qtilde_Y = pi Q_Y := by
          have h1 : (pi Qtilde).map (fun Z ℓ ↦ (Z ℓ).1) = pi Qtilde_Y :=
            (pi_map Qtilde (fun _ ↦ Prod.fst)).symm
          have h2 : (pi Q).map (fun Z ℓ ↦ (Z ℓ).1) = pi Q_Y :=
            (pi_map Q (fun _ ↦ Prod.fst)).symm
          rw [← h1, ← h2, hQeq]
        rw [hYeq]
        have hpos_mpk : 0 < (m : ℝ) * (p : ℝ) / (k : ℝ) ^ 2 := by positivity
        linarith [hkl]
      · -- `lam < 1`, so `A0ᶜ` has positive mass `1 - lam`; apply `mul_klDivNats_le_of_convex`.
        have hA0c_supp : ∃ Z ∈ A0ᶜ, Z ∈ (pi Q).support := by
          by_contra hnone
          push Not at hnone
          apply hlam1
          have h1 : lam = ∑ Z : Fin k → α_type, if Z ∈ A0 then ((pi Q) Z).toReal else 0 := by
            refine (toOuterMeasure_apply_toReal (pi Q) A0).trans ?_
            exact Finset.sum_congr rfl fun Z _ ↦ by by_cases hZ : Z ∈ A0 <;> simp [hZ]
          rw [h1, ← sum_toReal (pi Q)]
          refine Finset.sum_congr rfl fun Z _ ↦ ?_
          by_cases hZ : Z ∈ A0
          · simp [hZ]
          · have hz0 : (pi Q) Z = 0 := (PMF.apply_eq_zero_iff _ _).mpr (hnone Z hZ)
            simp [hZ, hz0]
        let P2 : PMF (Input m k) := ((pi Q).filter A0ᶜ hA0c_supp).map (fun Z ℓ ↦ (Z ℓ).1)
        have hA0c_prob : ((pi Q).toOuterMeasure A0ᶜ).toReal = 1 - lam := by
          have h1 : lam = ∑ Z : Fin k → α_type, if Z ∈ A0 then ((pi Q) Z).toReal else 0 := by
            refine (toOuterMeasure_apply_toReal (pi Q) A0).trans ?_
            exact Finset.sum_congr rfl fun Z _ ↦ by by_cases hZ : Z ∈ A0 <;> simp [hZ]
          have h2 : ((pi Q).toOuterMeasure A0ᶜ).toReal =
              ∑ Z : Fin k → α_type, if Z ∉ A0 then ((pi Q) Z).toReal else 0 := by
            refine (toOuterMeasure_apply_toReal (pi Q) A0ᶜ).trans ?_
            exact Finset.sum_congr rfl fun Z _ ↦ by by_cases hZ : Z ∈ A0 <;> simp [hZ]
          have hsplit :
              (∑ Z : Fin k → α_type, if Z ∈ A0 then ((pi Q) Z).toReal else 0) +
                  (∑ Z : Fin k → α_type, if Z ∉ A0 then ((pi Q) Z).toReal else 0) = 1 := by
            rw [← Finset.sum_add_distrib, ← sum_toReal (pi Q)]
            refine Finset.sum_congr rfl fun Z _ ↦ ?_
            by_cases hZ : Z ∈ A0 <;> simp [hZ]
          linarith
        have h1lam_pos : 0 < 1 - lam := lt_of_le_of_ne (sub_nonneg.mpr hlam_le1)
          (fun h ↦ hlam1 (by linarith))
        have hconv : ∀ y : Input m k,
            ((pi Q_Y) y).toReal = lam * ((pi Qtilde_Y) y).toReal + (1 - lam) * (P2 y).toReal := by
          intro y
          have hY1 : (pi Q).map (fun Z ℓ ↦ (Z ℓ).1) = pi Q_Y :=
            (pi_map Q (fun _ ↦ Prod.fst)).symm
          have hY2 : ((pi Q).filter A0 hA0_supp).map (fun Z ℓ ↦ (Z ℓ).1) = pi Qtilde_Y := by
            rw [← hfilt_eq]; exact (pi_map Qtilde (fun _ ↦ Prod.fst)).symm
          have hmap_toReal : ∀ (P : PMF (Fin k → α_type)),
              ((P.map fun Z ℓ ↦ (Z ℓ).1) y).toReal =
                ∑ Z : Fin k → α_type, if y = (fun ℓ ↦ (Z ℓ).1) then (P Z).toReal else 0 := by
            intro P
            rw [PMF.map_apply, tsum_fintype,
              ENNReal.toReal_sum (fun _ _ ↦ by split_ifs <;> simp [PMF.apply_ne_top])]
            refine Finset.sum_congr rfl fun Z _ ↦ ?_
            by_cases hyZ : y = (fun ℓ ↦ (Z ℓ).1) <;> simp [hyZ]
          rw [← hY1, ← hY2, hmap_toReal, hmap_toReal, show P2 = _ from rfl, hmap_toReal]
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun Z _ ↦ ?_
          by_cases hyZ : y = (fun ℓ ↦ (Z ℓ).1)
          · simp only [hyZ, ↓reduceIte, filter_apply_toReal, hA0c_prob]
            by_cases hZ : Z ∈ A0
            · have hZc : Z ∉ A0ᶜ := not_not.mpr hZ
              rw [ite_eq_left hZ, ite_eq_right hZc,
                show ((pi Q).toOuterMeasure A0).toReal = lam from rfl, mul_zero, add_zero]
              exact (mul_div_cancel₀ _ (by linarith : lam ≠ 0)).symm
            · have hZc : Z ∈ A0ᶜ := hZ
              rw [ite_eq_right hZ, ite_eq_left hZc, mul_zero, zero_add]
              exact (mul_div_cancel₀ _ h1lam_pos.ne').symm
          · simp [hyZ]
        have hsupp_QY : (pi Q_Y).support ⊆ (pi μ_m).support :=
          (support_pi_subset_iff).mpr (hpi_supp Q_Y)
        have hcm := mul_klDivNats_le_of_convex (by linarith : 0 < lam) hlam_le1 hsupp_QY hconv
        have hkl_nn : 0 ≤ klDivNats (pi Qtilde_Y) (pi μ_m) :=
          klDivNats_nonneg ((support_pi_subset_iff).mpr (hpi_supp Qtilde_Y))
        have hhalf_mul :
            (1 / 2 : ℝ) * klDivNats (pi Qtilde_Y) (pi μ_m) ≤
              lam * klDivNats (pi Qtilde_Y) (pi μ_m) :=
          mul_le_mul_of_nonneg_right hlam_gt_half.le hkl_nn
        have hpos_mpk : 0 < (m : ℝ) * (p : ℝ) / (k : ℝ) ^ 2 := by positivity
        linarith [hhalf_mul, hcm, hkl, hlog2_le]
    -- Apply `branchB_zero_intersection_lt` to `Qtilde_Y`.
    have hzero_lt := branchB_zero_intersection_lt hk hp0 hp1 hmpk1 G hG_card Qtilde_Y hkl_tilde
    -- Transfer `Pr_{pi Qtilde_Y}[∀ i ∈ G, S_i = 0] < 45/100` to `Pr_{pi Q}[A0 ∧ ∀ i ∈ G, S_i = 0]`.
    have hA0_zero_lt :
        ((pi Q).toOuterMeasure
            (A0 ∩ {Z | ∀ i ∈ G, intersectionBit (fun ℓ ↦ (Z ℓ).1) i = false})).toReal <
          45 / 100 := by
      have hY_eq :
          ((pi Qtilde_Y).toOuterMeasure
              {y : Input m k | ∀ i ∈ G, intersectionBit y i = false}).toReal =
            (((pi Q).filter A0 hA0_supp).toOuterMeasure
              {Z | ∀ i ∈ G, intersectionBit (fun ℓ ↦ (Z ℓ).1) i = false}).toReal := by
        have hmap : ((pi Q).filter A0 hA0_supp).map (fun Z ℓ ↦ (Z ℓ).1) = pi Qtilde_Y := by
          rw [← hfilt_eq]; exact (pi_map Qtilde (fun _ ↦ Prod.fst)).symm
        rw [← hmap]
        exact toOuterMeasure_map_apply_toReal ((pi Q).filter A0 hA0_supp) (fun Z ℓ ↦ (Z ℓ).1)
          {y : Input m k | ∀ i ∈ G, intersectionBit y i = false}
      have hcond_eq :
          ((pi Q).toOuterMeasure
              (A0 ∩ {Z | ∀ i ∈ G, intersectionBit (fun ℓ ↦ (Z ℓ).1) i = false})).toReal =
            lam * (((pi Q).filter A0 hA0_supp).toOuterMeasure
              {Z | ∀ i ∈ G, intersectionBit (fun ℓ ↦ (Z ℓ).1) i = false}).toReal := by
        rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal, Finset.mul_sum]
        refine Finset.sum_congr rfl fun Z _ ↦ ?_
        by_cases hZ0 : Z ∈ A0
        · by_cases hZ1 : ∀ i ∈ G, intersectionBit (fun ℓ ↦ (Z ℓ).1) i = false
          · have hm1 : Z ∈ A0 ∩ {Z | ∀ i ∈ G, intersectionBit (fun ℓ ↦ (Z ℓ).1) i = false} :=
              ⟨hZ0, hZ1⟩
            have hm2 : Z ∈ {Z : Fin k → α_type |
                ∀ i ∈ G, intersectionBit (fun ℓ ↦ (Z ℓ).1) i = false} := hZ1
            rw [ite_eq_left hm1, ite_eq_left hm2, filter_apply_toReal, ite_eq_left hZ0,
              show ((pi Q).toOuterMeasure A0).toReal = lam from rfl,
              mul_div_cancel₀ _ (by linarith : lam ≠ 0)]
          · have hm1 : Z ∉ A0 ∩ {Z | ∀ i ∈ G, intersectionBit (fun ℓ ↦ (Z ℓ).1) i = false} :=
              fun h ↦ hZ1 h.2
            have hm2 : Z ∉ {Z : Fin k → α_type |
                ∀ i ∈ G, intersectionBit (fun ℓ ↦ (Z ℓ).1) i = false} := hZ1
            rw [ite_eq_right hm1, ite_eq_right hm2, mul_zero]
        · have hm1 : Z ∉ A0 ∩ {Z | ∀ i ∈ G, intersectionBit (fun ℓ ↦ (Z ℓ).1) i = false} :=
            fun h ↦ hZ0 h.1
          rw [ite_eq_right hm1, filter_apply_toReal, ite_eq_right hZ0, ite_self, mul_zero]
      rw [hcond_eq, ← hY_eq]
      calc
        lam * ((pi Qtilde_Y).toOuterMeasure
            {y : Input m k | ∀ i ∈ G, intersectionBit y i = false}).toReal
            ≤ 1 * ((pi Qtilde_Y).toOuterMeasure
                {y : Input m k | ∀ i ∈ G, intersectionBit y i = false}).toReal :=
              mul_le_mul_of_nonneg_right hlam_le1 ENNReal.toReal_nonneg
        _ < 45 / 100 := by linarith
    -- Union bound: `weakBlockEvent ⊆ (A0 ∩ {∀ i ∈ G, S_i = 0}) ∪ ⋃ j, (weakBlockEvent ∩ {Z j ∈ F
    -- j})`.
    let _ : MeasurableSpace (Fin k → α_type) := ⊤
    have _ : MeasurableSingletonClass (Fin k → α_type) := ⟨fun _ ↦ trivial⟩
    have hcov :
        weakBlockEvent decider g ⊆
          (A0 ∩ {Z | ∀ i ∈ G, intersectionBit (fun ℓ ↦ (Z ℓ).1) i = false}) ∪
            ⋃ j ∈ (Finset.univ : Finset (Fin k)),
              (weakBlockEvent decider g ∩ {Z | Z j ∈ F j}) := by
      intro Z hZ
      by_cases hA : Z ∈ A0
      · left
        refine ⟨hA, fun i hiG ↦ ?_⟩
        have hnot := hA (decider i)
        have hgf : g i (Z (decider i)) = false := by
          by_contra ht
          exact hnot ⟨i, hiG, rfl, Bool.eq_true_of_not_eq_false ht⟩
        rw [← hZ i, hgf]
      · right
        have hnot : ¬ ∀ j : Fin k, Z j ∉ F j := hA
        push Not at hnot
        obtain ⟨j, hj⟩ := hnot
        exact Set.mem_biUnion (Finset.mem_univ j) ⟨hZ, hj⟩
    have hmu :
        (pi Q).toMeasure (weakBlockEvent decider g) ≤
          (pi Q).toMeasure
            ((A0 ∩ {Z | ∀ i ∈ G, intersectionBit (fun ℓ ↦ (Z ℓ).1) i = false}) ∪
              ⋃ j ∈ (Finset.univ : Finset (Fin k)),
                (weakBlockEvent decider g ∩ {Z | Z j ∈ F j})) :=
      MeasureTheory.measure_mono hcov
    have hmu2 := hmu.trans (MeasureTheory.measure_union_le _ _)
    have hbi := MeasureTheory.measure_biUnion_finset_le (μ := (pi Q).toMeasure)
      (Finset.univ : Finset (Fin k))
      (fun j ↦ weakBlockEvent decider g ∩ {Z | Z j ∈ F j})
    have htot := hmu2.trans (add_le_add le_rfl hbi)
    have hreal :
        ((pi Q).toOuterMeasure (weakBlockEvent decider g)).toReal ≤
          ((pi Q).toOuterMeasure
              (A0 ∩ {Z | ∀ i ∈ G, intersectionBit (fun ℓ ↦ (Z ℓ).1) i = false})).toReal +
            ∑ j : Fin k,
              ((pi Q).toOuterMeasure (weakBlockEvent decider g ∩ {Z | Z j ∈ F j})).toReal := by
      have hne1 : (pi Q).toMeasure
          (A0 ∩ {Z | ∀ i ∈ G, intersectionBit (fun ℓ ↦ (Z ℓ).1) i = false}) ≠ ⊤ :=
        MeasureTheory.measure_ne_top _ _
      have hne2 : (∑ j : Fin k,
          (pi Q).toMeasure (weakBlockEvent decider g ∩ {Z | Z j ∈ F j})) ≠ ⊤ :=
        (ENNReal.sum_lt_top.mpr fun j _ ↦ MeasureTheory.measure_lt_top _ _).ne
      have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hne1, hne2⟩) htot
      rw [ENNReal.toReal_add hne1 hne2,
        ENNReal.toReal_sum (fun j _ ↦ MeasureTheory.measure_ne_top _ _)] at h1
      simpa only [PMF.toMeasure_apply_eq_toOuterMeasure_apply _
        (Set.to_countable _).measurableSet] using h1
    have hflag_sum :
        (∑ j : Fin k,
            ((pi Q).toOuterMeasure (weakBlockEvent decider g ∩ {Z | Z j ∈ F j})).toReal) ≤
          (46 / 100 : ℝ) * ∑ j : Fin k, q j := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦
        prob_weakBlockEvent_inter_flag_le Q decider g G (46 / 100) j (hprod_G j)
    linarith [hreal, hA0_zero_lt, hflag_sum, hsum_ge]

end Papers.lipics_icalp_2023_95
