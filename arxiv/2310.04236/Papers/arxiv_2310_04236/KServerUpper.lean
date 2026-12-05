module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Aram Berendsohn, László Kozma,
   Michal Opler, "Optimization with pattern-avoiding input", arXiv:2310.04236 (v1),
   https://arxiv.org/abs/2310.04236. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04236.KServerDefs
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Upper Bounds for Offline $k$-Server on Pattern-Avoiding Inputs

Formalization of Section 3.2 (Theorem 2 / Theorem `p:k-server-tww`) and Section 6.1 (general
pattern-avoiding upper bound via balanced unit-square griddings) of Berendsohn, Kozma, and
Opler (`arXiv:2310.04236v1`), under standard Lean axioms.

## Main declarations

- `kServerTwwCoeff`: recurrence `b_0 = 1`, `b_{t+1} = 120 * b_t + 4` governing the inductive
  schedule cost bound in Section 6.1.
- `exists_kServerSchedule_pow_of_avoidsPattern`: inductive existence of a `(d ^ t)`-server
  schedule of cost at most `b_t * d ^ t * n ^ (1 / (t + 1))` for `π`-avoiding sequences in
  general position (`d = ⌈5 c_π⌉`).
- `kServerOpt_le_of_avoidsPattern_pow` and `kServerOpt_le_of_avoidsPattern` (**Theorem 2** /
  **Theorem `p:k-server-tww`**):
  `OPT_k(X) ≤ k ^ (1 + log 124 / log d) * n ^ (1 / (⌊log_d k⌋ + 1))`.
-/

@[expose] public section

namespace Papers.arxiv_2310_04236

/-! ### 1. Recurrence Coefficients and Jensen Concavity Bounds (Section 6.1) -/

/-- Recurrence coefficient `b_t` defined by `b_0 = 1` and `b_{t+1} = 120 * b_t + 4`. -/
def kServerTwwCoeff : ℕ → ℝ
  | 0 => 1
  | t + 1 => 120 * kServerTwwCoeff t + 4

@[simp]
theorem kServerTwwCoeff_zero : kServerTwwCoeff 0 = 1 := rfl

@[simp]
theorem kServerTwwCoeff_succ (t : ℕ) :
    kServerTwwCoeff (t + 1) = 120 * kServerTwwCoeff t + 4 := rfl

theorem one_le_kServerTwwCoeff (t : ℕ) : 1 ≤ kServerTwwCoeff t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih => simp only [kServerTwwCoeff_succ]; linarith

theorem kServerTwwCoeff_le_pow (t : ℕ) : kServerTwwCoeff t ≤ 2 * (120 : ℝ) ^ t := by
  have hexact : ∀ u : ℕ, 119 * kServerTwwCoeff u + 4 = 123 * (120 : ℝ) ^ u := by
    intro u
    induction u with
    | zero => simp [kServerTwwCoeff_zero]; norm_num
    | succ u ih =>
      rw [kServerTwwCoeff_succ, pow_succ]
      linarith
  have hpow : (0 : ℝ) ≤ (120 : ℝ) ^ t := by positivity
  linarith [hexact t]

private theorem sum_rpow_le_of_card_le {ι : Type*} (S : Finset ι)
    (w : ι → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i) {N : ℕ} (hN_card : S.card ≤ N) (hN_pos : 1 ≤ N)
    {n : ℝ} (hn : 0 ≤ n) (hsum : ∑ i ∈ S, w i ≤ n) (t : ℕ) :
    ∑ i ∈ S, (w i) ^ ((1 : ℝ) / ((t + 1 : ℕ) : ℝ)) ≤
      (N : ℝ) ^ ((t : ℝ) / ((t + 1 : ℕ) : ℝ)) * n ^ ((1 : ℝ) / ((t + 1 : ℕ) : ℝ)) := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.sum_empty]; positivity
  · set M : ℕ := S.card
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
    have hN_real : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
    have hMN : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_card
    set p : ℝ := (1 : ℝ) / ((t + 1 : ℕ) : ℝ)
    have ht1_pos : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := by positivity
    have hp0 : 0 ≤ p := by positivity
    have hp1 : p ≤ 1 := by rw [div_le_one ht1_pos]; exact_mod_cast Nat.le_add_left 1 t
    have hconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ p) :=
      Real.concaveOn_rpow hp0 hp1
    have hw_sum1 : ∑ _i ∈ S, ((1 : ℝ) / (M : ℝ)) = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_one_div_cancel (ne_of_gt hM_pos)
    have hjensen := hconc.le_map_sum (t := S) (w := fun _ ↦ (1 : ℝ) / (M : ℝ)) (p := w)
      (fun _ _ ↦ by positivity) hw_sum1 (fun i hi ↦ hw i hi)
    have hmul_sum : (∑ i ∈ S, ((1 : ℝ) / (M : ℝ)) • w i) = (∑ i ∈ S, w i) / (M : ℝ) := by
      simp only [smul_eq_mul]; rw [← Finset.mul_sum, one_div_mul_eq_div]
    have hmul_rpow :
        (∑ i ∈ S, ((1 : ℝ) / (M : ℝ)) • (w i) ^ p) = (∑ i ∈ S, (w i) ^ p) / (M : ℝ) := by
      simp only [smul_eq_mul]; rw [← Finset.mul_sum, one_div_mul_eq_div]
    rw [hmul_sum, hmul_rpow] at hjensen
    have havg_le : ((∑ i ∈ S, w i) / (M : ℝ)) ^ p ≤ (n / (M : ℝ)) ^ p :=
      Real.rpow_le_rpow (div_nonneg (Finset.sum_nonneg hw) (le_of_lt hM_pos))
        (div_le_div_of_nonneg_right hsum (le_of_lt hM_pos)) hp0
    have hstep1 : ∑ i ∈ S, (w i) ^ p ≤ (M : ℝ) * (n / (M : ℝ)) ^ p :=
      (div_le_iff₀' hM_pos).mp (le_trans hjensen havg_le)
    have hdivM : (M : ℝ) / (M : ℝ) ^ p = (M : ℝ) ^ ((t : ℝ) / ((t + 1 : ℕ) : ℝ)) := by
      nth_rw 1 [← Real.rpow_one (M : ℝ)]
      rw [← Real.rpow_sub hM_pos]
      congr 1; dsimp only [p]; push_cast; field_simp [ne_of_gt ht1_pos]; ring
    have hrewrite : (M : ℝ) * (n / (M : ℝ)) ^ p =
        (M : ℝ) ^ ((t : ℝ) / ((t + 1 : ℕ) : ℝ)) * n ^ p := by
      rw [Real.div_rpow hn (le_of_lt hM_pos), ← mul_div_assoc, mul_comm (M : ℝ) (n ^ p),
        mul_div_assoc, mul_comm (n ^ p), hdivM]
    have hM_le_N : (M : ℝ) ^ ((t : ℝ) / ((t + 1 : ℕ) : ℝ)) ≤
        (N : ℝ) ^ ((t : ℝ) / ((t + 1 : ℕ) : ℝ)) :=
      Real.rpow_le_rpow (le_of_lt hM_pos) hMN (by positivity)
    calc ∑ i ∈ S, (w i) ^ p
      _ ≤ (M : ℝ) ^ ((t : ℝ) / ((t + 1 : ℕ) : ℝ)) * n ^ p := by rwa [hrewrite] at hstep1
      _ ≤ (N : ℝ) ^ ((t : ℝ) / ((t + 1 : ℕ) : ℝ)) * n ^ p :=
          mul_le_mul_of_nonneg_right hM_le_N (Real.rpow_nonneg hn _)

private theorem nonExtraTall_algebra {t d N : ℕ} (hd : 1 ≤ d) {b m n : ℝ}
    (hb : 0 ≤ b) (hm : 0 < m) (hn : 0 < n)
    (hm_def : m = n ^ ((1 : ℝ) / ((t + 2 : ℕ) : ℝ)))
    (hN_bound : (N : ℝ) ≤ 3 * (d : ℝ) * m) :
    ((40 : ℝ) / m) * (b * ((d ^ t : ℕ) : ℝ) *
      ((N : ℝ) ^ ((t : ℝ) / ((t + 1 : ℕ) : ℝ)) * n ^ ((1 : ℝ) / ((t + 1 : ℕ) : ℝ)))) ≤
      120 * b * ((d ^ (t + 1) : ℕ) : ℝ) * m := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have ht1_pos : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := by positivity
  have ht2_pos : (0 : ℝ) < ((t + 2 : ℕ) : ℝ) := by positivity
  have hexp_le1 : (t : ℝ) / ((t + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one ht1_pos]; push_cast; linarith
  have hN_pow : (N : ℝ) ^ ((t : ℝ) / ((t + 1 : ℕ) : ℝ)) ≤
      (3 * (d : ℝ) * m) ^ ((t : ℝ) / ((t + 1 : ℕ) : ℝ)) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hN_bound (by positivity)
  have hsplit : (3 * (d : ℝ) * m) ^ ((t : ℝ) / ((t + 1 : ℕ) : ℝ)) =
      (3 : ℝ) ^ ((t : ℝ) / ((t + 1 : ℕ) : ℝ)) *
      (d : ℝ) ^ ((t : ℝ) / ((t + 1 : ℕ) : ℝ)) * m ^ ((t : ℝ) / ((t + 1 : ℕ) : ℝ)) := by
    rw [Real.mul_rpow (by positivity) (le_of_lt hm),
      Real.mul_rpow (by norm_num) (le_of_lt hd_pos)]
  have h3_le : (3 : ℝ) ^ ((t : ℝ) / ((t + 1 : ℕ) : ℝ)) ≤ 3 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hexp_le1
  have hd_le : (d : ℝ) ^ ((t : ℝ) / ((t + 1 : ℕ) : ℝ)) ≤ (d : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hd_ge1 hexp_le1
  have hn_eq : n = m ^ ((t + 2 : ℕ) : ℝ) := by
    rw [hm_def, ← Real.rpow_mul (le_of_lt hn), one_div_mul_cancel (ne_of_gt ht2_pos),
      Real.rpow_one]
  have hm_comb :
      ((1 : ℝ) / m) * (m ^ ((t : ℝ) / ((t + 1 : ℕ) : ℝ)) *
        n ^ ((1 : ℝ) / ((t + 1 : ℕ) : ℝ))) = m := by
    rw [hn_eq, ← Real.rpow_mul (le_of_lt hm), one_div, ← Real.rpow_neg_one m,
      ← Real.rpow_add hm, ← Real.rpow_add hm]
    have hexp_eq :
        -(1 : ℝ) + ((t : ℝ) / ((t + 1 : ℕ) : ℝ) +
          ((t + 2 : ℕ) : ℝ) * (((t + 1 : ℕ) : ℝ))⁻¹) = 1 := by
      push_cast; field_simp [ne_of_gt ht1_pos]; ring
    rw [one_div, hexp_eq, Real.rpow_one]
  have h3d_le :
      (N : ℝ) ^ ((t : ℝ) / ((t + 1 : ℕ) : ℝ)) ≤
        3 * (d : ℝ) * m ^ ((t : ℝ) / ((t + 1 : ℕ) : ℝ)) := by
    rw [hsplit] at hN_pow
    have hmul3d : (3 : ℝ) ^ ((t : ℝ) / ((t + 1 : ℕ) : ℝ)) *
        (d : ℝ) ^ ((t : ℝ) / ((t + 1 : ℕ) : ℝ)) ≤ 3 * (d : ℝ) :=
      mul_le_mul h3_le hd_le (Real.rpow_nonneg (le_of_lt hd_pos) _) (by norm_num)
    exact le_trans hN_pow (mul_le_mul_of_nonneg_right hmul3d (Real.rpow_nonneg (le_of_lt hm) _))
  calc ((40 : ℝ) / m) * (b * ((d ^ t : ℕ) : ℝ) *
        ((N : ℝ) ^ ((t : ℝ) / ((t + 1 : ℕ) : ℝ)) * n ^ ((1 : ℝ) / ((t + 1 : ℕ) : ℝ))))
    _ ≤ ((40 : ℝ) / m) * (b * ((d ^ t : ℕ) : ℝ) *
          ((3 * (d : ℝ) * m ^ ((t : ℝ) / ((t + 1 : ℕ) : ℝ))) *
            n ^ ((1 : ℝ) / ((t + 1 : ℕ) : ℝ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right h3d_le (Real.rpow_nonneg (le_of_lt hn) _)) (by positivity))
          (by positivity)
    _ = 120 * b * (((d ^ t : ℕ) : ℝ) * (d : ℝ)) *
          (((1 : ℝ) / m) * (m ^ ((t : ℝ) / ((t + 1 : ℕ) : ℝ)) *
            n ^ ((1 : ℝ) / ((t + 1 : ℕ) : ℝ)))) := by ring
    _ = 120 * b * ((d ^ (t + 1) : ℕ) : ℝ) * m := by
        rw [hm_comb, pow_succ]; push_cast; ring

/-! ### 2. Subsequence Invariance, Group Interleaving, and Column Concatenation -/

private theorem inGeneralPositionSeq_comp_emb {n m : ℕ} {X : Fin n → ℝ}
    (hX : InGeneralPositionSeq X) (emb : Fin m ↪o Fin n) :
    InGeneralPositionSeq (fun i ↦ X (emb i)) := fun _ _ hij ↦
  emb.injective (hX hij)

private theorem seqAvoidsPattern_comp_emb {n m k : ℕ} {X : Fin n → ℝ}
    {π : Equiv.Perm (Fin k)} (hX : SeqAvoidsPattern X π) (emb : Fin m ↪o Fin n) :
    SeqAvoidsPattern (fun i ↦ X (emb i)) π := by
  rintro ⟨ι, hι⟩
  exact hX ⟨ι.trans emb, fun j ℓ ↦ hι j ℓ⟩

private theorem inGeneralPositionSeq_affine {n : ℕ} {X : Fin n → ℝ}
    (hX : InGeneralPositionSeq X) {a b : ℝ} (hab : a < b) :
    InGeneralPositionSeq (fun i ↦ (X i - a) / (b - a)) := by
  intro i j hij
  have hba : b - a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
  rw [div_left_inj₀ hba, sub_left_inj] at hij
  exact hX hij

private theorem seqAvoidsPattern_affine {n k : ℕ} {X : Fin n → ℝ}
    {π : Equiv.Perm (Fin k)} (hX : SeqAvoidsPattern X π) {a b : ℝ} (hab : a < b) :
    SeqAvoidsPattern (fun i ↦ (X i - a) / (b - a)) π := by
  have hba : 0 < b - a := sub_pos.mpr hab
  rintro ⟨ι, hι⟩
  apply hX
  refine ⟨ι, fun j ℓ ↦ ?_⟩
  have h1 := hι j ℓ
  rw [div_lt_div_iff_of_pos_right hba, sub_lt_sub_iff_right] at h1
  exact h1

private theorem filter_lt_card_lt {α : Type*} [LinearOrder α] (S : Finset α)
    {u : α} (hu : u ∈ S) : (S.filter fun v ↦ v < u).card < S.card := by
  refine Finset.card_lt_card ⟨Finset.filter_subset _ _, fun heq ↦ ?_⟩
  have hu' : u ∈ S.filter (fun v ↦ v < u) := heq hu
  exact lt_irrefl u (Finset.mem_filter.mp hu').2

private theorem exists_one_server_embed_on {D n : ℕ} (hD : 1 ≤ D) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) {X : Fin n → ℝ}
    (hX : ∀ i : Fin n, X i ∈ Set.Icc a b) :
    let initD : Fin D → ℝ := fun r ↦ if r.val = 0 then a else 0
    ∃ p : Fin (n + 1) → Fin D → ℝ,
      (∀ j : Fin D, initD j ∈ Set.Icc (0 : ℝ) 1) ∧
      ValidKServerScheduleOn D n 0 1 initD X p ∧
      kServerScheduleCost D n p ≤ (n : ℝ) * (b - a) := by
  intro initD
  rcases validKServerScheduleOn_one_server (n := n) (a := a) (b := b)
      (init := fun _ ↦ a) (fin := fun _ ↦ a) ⟨le_rfl, hab⟩ ⟨le_rfl, hab⟩ hX with ⟨p1, hp1, _⟩
  have hcost1 : kServerScheduleCost 1 n p1 ≤ (n : ℝ) * (b - a) := by
    calc kServerScheduleCost 1 n p1
      _ ≤ ∑ _i : Fin n, (b - a) := Finset.sum_le_sum fun i _ ↦ by
          simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
          have h1 := hp1.2.1 i.succ 0; have h2 := hp1.2.1 i.castSucc 0
          rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      _ = (n : ℝ) * (b - a) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  let emb0 : Fin 1 ↪ Fin D := ⟨fun _ ↦ ⟨0, hD⟩, fun x y _ ↦ Subsingleton.elim x y⟩
  have hinitD : ∀ r : Fin D, initD r ∈ Set.Icc (0 : ℝ) 1 := fun r ↦ by
    dsimp [initD]; split_ifs
    · exact ⟨ha, le_trans hab hb⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hp1_unit : ValidKServerScheduleOn 1 n 0 1 (fun r ↦ initD (emb0 r)) X p1 :=
    ⟨funext fun r ↦ by
        have h0 : initD (emb0 r) = a := by change (if (0 : ℕ) = 0 then a else 0) = a; rfl
        rw [h0]; exact congrFun hp1.1 r,
      fun i r ↦ ⟨le_trans ha (hp1.2.1 i r).1, le_trans (hp1.2.1 i r).2 hb⟩, hp1.2.2⟩
  rcases validKServerScheduleOn_embed_servers emb0 hinitD
      (fin := fun r ↦ if r = emb0 0 then p1 (Fin.last n) 0 else initD r)
      (fun r hr ↦ ite_eq_right_iff.mpr fun h ↦ absurd h fun h0 ↦ hr ⟨0, h0.symm⟩)
      hp1_unit with ⟨pD, hpD, _⟩
  refine ⟨pD, hinitD, hpD, ?_⟩
  have h1 := kServerScheduleCost_le_costTo D n pD
    (fun r ↦ if r = emb0 0 then p1 (Fin.last n) 0 else initD r)
  have h2 : kServerScheduleCostTo 1 n p1
      (fun r ↦ (if emb0 r = emb0 0 then p1 (Fin.last n) 0 else initD (emb0 r))) =
      kServerScheduleCost 1 n p1 := by simp [kServerScheduleCostTo_def]
  linarith

private theorem orderEmbOfFin_apply_count_lt {L : ℕ} (S : Finset (Fin L))
    (u : Fin L) (hu : u ∈ S) :
    S.orderEmbOfFin rfl ⟨(S.filter fun v ↦ v < u).card, filter_lt_card_lt S hu⟩ = u := by
  set emb := S.orderEmbOfFin rfl
  set idx : Fin S.card := ⟨(S.filter fun v ↦ v < u).card, filter_lt_card_lt S hu⟩
  have hrange : Set.range emb = (S : Set (Fin L)) := S.range_orderEmbOfFin rfl
  have hu_range : u ∈ Set.range emb := by rw [hrange]; exact hu
  rcases hu_range with ⟨w, hw⟩
  suffices hidx_eq : idx = w by rw [hidx_eq, hw]
  ext
  dsimp only [idx]
  have hbij : (Finset.univ.filter fun a : Fin S.card ↦ a < w).image emb =
      S.filter (fun v ↦ v < u) := by
    ext v
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, haw, rfl⟩
      refine ⟨?_, ?_⟩
      · have hmem : emb a ∈ Set.range emb := ⟨a, rfl⟩
        rwa [hrange] at hmem
      · rw [← hw]
        exact emb.strictMono haw
    · rintro ⟨hvS, hvu⟩
      have hv_range : v ∈ Set.range emb := by rw [hrange]; exact hvS
      rcases hv_range with ⟨a, rfl⟩
      refine ⟨a, ?_, rfl⟩
      rw [← hw] at hvu
      exact emb.strictMono.lt_iff_lt.mp hvu
  rw [← hbij, Finset.card_image_of_injective _ emb.injective]
  have hIio : (Finset.univ.filter fun a : Fin S.card ↦ a < w) = Finset.Iio w := by ext a; simp
  rw [hIio, Fin.card_Iio]

/-- Interleaving `d` independent `g`-server schedules on `[0, 1]` handling disjoint subsets of
requests partitioned by `grp : Fin L → Fin d`. -/
private theorem validKServerScheduleOn_interleave_groups {d g L : ℕ}
    (grp : Fin L → Fin d) (X : Fin L → ℝ)
    (subIdx : ∀ j : Fin d, Fin ((Finset.univ.filter fun u : Fin L ↦ grp u = j).card) ↪o Fin L)
    (hsubIdx : ∀ (j : Fin d) (u : Fin L) (_hu : grp u = j),
      ∃ (hlt : ((Finset.univ.filter fun v : Fin L ↦ grp v = j).filter fun v ↦ v < u).card <
        (Finset.univ.filter fun v : Fin L ↦ grp v = j).card),
        subIdx j ⟨((Finset.univ.filter fun v : Fin L ↦ grp v = j).filter fun v ↦ v < u).card,
          hlt⟩ = u)
    (initGrp : Fin d → Fin g → ℝ)
    (pGrp : ∀ j : Fin d,
      Fin ((Finset.univ.filter fun u : Fin L ↦ grp u = j).card + 1) → Fin g → ℝ)
    (hpGrp : ∀ j : Fin d,
      ValidKServerScheduleOn g (Finset.univ.filter fun u : Fin L ↦ grp u = j).card
        0 1 (initGrp j) (fun w ↦ X (subIdx j w)) (pGrp j)) :
    let initAll : Fin (d * g) → ℝ := fun k ↦
      initGrp (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
    ∃ p : Fin (L + 1) → Fin (d * g) → ℝ,
      ValidKServerScheduleOn (d * g) L 0 1 initAll X p ∧
      kServerScheduleCost (d * g) L p =
        ∑ j : Fin d, kServerScheduleCost g
          (Finset.univ.filter fun u : Fin L ↦ grp u = j).card (pGrp j) := by
  classical
  intro initAll
  let S : Fin d → Finset (Fin L) := fun j ↦ Finset.univ.filter fun u : Fin L ↦ grp u = j
  let pos : Fin d → ℕ → ℕ := fun j t ↦
    ((S j).filter fun v : Fin L ↦ v.val < t).card
  have hpos_zero : ∀ j : Fin d, pos j 0 = 0 := fun j ↦ by simp [pos]
  have hpos_le : ∀ (j : Fin d) (t : ℕ), pos j t ≤ (S j).card := fun j t ↦
    Finset.card_le_card (Finset.filter_subset _ _)
  have hpos_succ_eq : ∀ (j : Fin d) (u : Fin L),
      grp u = j → pos j (u.val + 1) = pos j u.val + 1 := by
    intro j u hgu
    have heq : (S j).filter (fun v : Fin L ↦ v.val < u.val + 1) =
        insert u ((S j).filter (fun v : Fin L ↦ v.val < u.val)) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_insert, S, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hgv, hlt⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq'
        · exact Or.inr ⟨hgv, hlt'⟩
        · exact Or.inl (Fin.ext heq')
      · rintro (rfl | ⟨hgv, hlt'⟩)
        · exact ⟨hgu, Nat.lt_succ_self _⟩
        · exact ⟨hgv, Nat.lt_succ_of_lt hlt'⟩
    have hnot : u ∉ (S j).filter (fun v : Fin L ↦ v.val < u.val) := by simp
    dsimp only [pos]
    rw [heq, Finset.card_insert_of_notMem hnot]
  have hpos_succ_ne : ∀ (j : Fin d) (u : Fin L),
      grp u ≠ j → pos j (u.val + 1) = pos j u.val := by
    intro j u hgu
    dsimp only [pos]
    congr 1
    ext v
    simp only [Finset.mem_filter, S, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hgv, hlt⟩
      refine ⟨hgv, ?_⟩
      have hne : v.val ≠ u.val := fun heq ↦ hgu (by rw [← Fin.ext heq, hgv])
      omega
    · rintro ⟨hgv, hlt⟩
      exact ⟨hgv, Nat.lt_succ_of_lt hlt⟩
  let p : Fin (L + 1) → Fin (d * g) → ℝ := fun i k ↦
    let jr := finProdFinEquiv.symm k
    pGrp jr.1 ⟨pos jr.1 i.val, Nat.lt_succ_of_le (hpos_le jr.1 i.val)⟩ jr.2
  have hp_init : p 0 = initAll := by
    ext k
    dsimp only [p, initAll]
    have h0 : (⟨pos (finProdFinEquiv.symm k).1 (0 : Fin (L + 1)).val,
        Nat.lt_succ_of_le (hpos_le _ _)⟩ :
        Fin ((S (finProdFinEquiv.symm k).1).card + 1)) = 0 := by
      ext; exact hpos_zero _
    rw [h0, (hpGrp _).1]
  have hp_bounds : ∀ (i : Fin (L + 1)) (k : Fin (d * g)), p i k ∈ Set.Icc (0 : ℝ) 1 :=
    fun i k ↦ (hpGrp _).2.1 _ _
  have hp_serve : ∀ u : Fin L, ∃ k : Fin (d * g), p u.succ k = X u := by
    intro u
    let j := grp u
    rcases hsubIdx j u rfl with ⟨hlt, hsub_eq⟩
    have hpos_eq : pos j u.val = ((S j).filter fun v : Fin L ↦ v < u).card := by
      dsimp only [pos]; rfl
    have hpos_lt : pos j u.val < (S j).card := hpos_eq ▸ hlt
    rcases (hpGrp j).2.2 ⟨pos j u.val, hpos_lt⟩ with ⟨r, hr⟩
    refine ⟨finProdFinEquiv (j, r), ?_⟩
    dsimp only [p]
    rw [finProdFinEquiv.symm_apply_apply]
    have hsucc_idx :
        (⟨pos j u.succ.val, Nat.lt_succ_of_le (hpos_le j u.succ.val)⟩ :
          Fin ((S j).card + 1)) =
        (⟨pos j u.val, hpos_lt⟩ : Fin (S j).card).succ := by
      ext
      simp only [Fin.val_succ]
      exact hpos_succ_eq j u rfl
    rw [hsucc_idx, hr]
    dsimp only
    have hfin_eq : (⟨pos j u.val, hpos_lt⟩ : Fin (S j).card) =
        ⟨((S j).filter fun v : Fin L ↦ v < u).card, hlt⟩ := by
      ext; exact hpos_eq
    rw [hfin_eq, hsub_eq]
  refine ⟨p, ⟨hp_init, hp_bounds, hp_serve⟩, ?_⟩
  dsimp only [kServerScheduleCost_def]
  have hsum_k : ∀ u : Fin L,
      (∑ k : Fin (d * g), |p u.succ k - p u.castSucc k|) =
        ∑ j : Fin d, ∑ r : Fin g,
          |pGrp j ⟨pos j (u.val + 1), Nat.lt_succ_of_le (hpos_le j _)⟩ r -
           pGrp j ⟨pos j u.val, Nat.lt_succ_of_le (hpos_le j _)⟩ r| := by
    intro u
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp only [p]
    rw [finProdFinEquiv.symm_apply_apply]
    rfl
  simp_rw [hsum_k]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hzero : ∀ u ∈ (Finset.univ : Finset (Fin L)), u ∉ S j →
      (∑ r : Fin g,
        |pGrp j ⟨pos j (u.val + 1), Nat.lt_succ_of_le (hpos_le j _)⟩ r -
         pGrp j ⟨pos j u.val, Nat.lt_succ_of_le (hpos_le j _)⟩ r|) = 0 := by
    intro u _ huS
    have hne : grp u ≠ j := by simpa [S] using huS
    have hpeq : pos j (u.val + 1) = pos j u.val := hpos_succ_ne j u hne
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hidx : (⟨pos j (u.val + 1), Nat.lt_succ_of_le (hpos_le j _)⟩ :
        Fin ((S j).card + 1)) =
        ⟨pos j u.val, Nat.lt_succ_of_le (hpos_le j _)⟩ := by ext; exact hpeq
    rw [hidx, sub_self, abs_zero]
  rw [← Finset.sum_subset (Finset.subset_univ (S j)) hzero]
  let emb := (S j).orderEmbOfFin rfl
  have hrange : (Finset.univ : Finset (Fin (S j).card)).image emb = S j := by
    ext u
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨w, rfl⟩
      have hmem : emb w ∈ Set.range emb := ⟨w, rfl⟩
      rwa [Finset.range_orderEmbOfFin] at hmem
    · intro huS
      have hmem : u ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact huS
      exact hmem
  rw [← hrange, Finset.sum_image (fun _ _ _ _ h ↦ emb.injective h)]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hw_mem : emb w ∈ S j :=
    hrange.subset (Finset.mem_image_of_mem _ (Finset.mem_univ w))
  have hpos_w : pos j (emb w).val = w.val := by
    have happ := orderEmbOfFin_apply_count_lt (S j) (emb w) hw_mem
    have winj := emb.injective happ
    exact congrArg Fin.val winj
  have hpos_w1 : pos j ((emb w).val + 1) = w.val + 1 := by
    rw [hpos_succ_eq j (emb w) (Finset.mem_filter.mp hw_mem).2, hpos_w]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hi1 : (⟨pos j ((emb w).val + 1), Nat.lt_succ_of_le (hpos_le j _)⟩ :
      Fin ((S j).card + 1)) = w.succ := by ext; exact hpos_w1
  have hi0 : (⟨pos j (emb w).val, Nat.lt_succ_of_le (hpos_le j _)⟩ :
      Fin ((S j).card + 1)) = w.castSucc := by ext; exact hpos_w
  rw [hi1, hi0]

/-- Concatenating `r` contiguous slice schedules on `[0, 1]` starting from `0`, paying at most `D`
for each inter-slice transition. -/
private theorem validKServerScheduleOn_concat_blocks {D r n : ℕ} (hr : 0 < r)
    (len : Fin r → ℕ) (start : Fin r → ℕ)
    (hstart0 : start ⟨0, hr⟩ = 0)
    (hstart_succ : ∀ (c : ℕ) (hc : c + 1 < r),
      start ⟨c + 1, hc⟩ = start ⟨c, Nat.lt_of_succ_lt hc⟩ + len ⟨c, Nat.lt_of_succ_lt hc⟩)
    (hend : start ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ + len ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ = n)
    (hbound : ∀ x : Fin r, start x + len x ≤ n)
    (X : Fin n → ℝ)
    (initCol : Fin r → Fin D → ℝ)
    (hinitCol : ∀ (x : Fin r) (j : Fin D), initCol x j ∈ Set.Icc (0 : ℝ) 1)
    (pCol : ∀ x : Fin r, Fin (len x + 1) → Fin D → ℝ)
    (hpCol : ∀ x : Fin r,
      ValidKServerScheduleOn D (len x) 0 1 (initCol x)
        (fun u : Fin (len x) ↦
          X ⟨start x + u.val, lt_of_lt_of_le (Nat.add_lt_add_left u.isLt _) (hbound x)⟩)
        (pCol x))
    (costCol : Fin r → ℝ)
    (hcostCol : ∀ x : Fin r,
      1 ≤ len x → kServerScheduleCost D (len x) (pCol x) ≤ costCol x) :
    ∃ p : Fin (n + 1) → Fin D → ℝ,
      ValidKServerScheduleOn D n 0 1 (fun _ ↦ 0) X p ∧
      kServerScheduleCost D n p ≤
        (r : ℝ) * (D : ℝ) +
          ∑ x ∈ Finset.univ.filter (fun x : Fin r ↦ 1 ≤ len x), costCol x := by
  classical
  have hprefix : ∀ (c : ℕ) (hc : c ≤ r),
      let prefLen := if hc0 : c = 0 then 0 else start ⟨c - 1, by omega⟩ + len ⟨c - 1, by omega⟩
      ∃ (hp : prefLen ≤ n) (p : Fin (prefLen + 1) → Fin D → ℝ),
        ValidKServerScheduleOn D prefLen 0 1 (fun _ ↦ 0)
          (fun i : Fin prefLen ↦ X ⟨i.val, lt_of_lt_of_le i.isLt hp⟩) p ∧
        kServerScheduleCost D prefLen p ≤
          (c : ℝ) * (D : ℝ) +
            ∑ x : Fin r, if x.val < c ∧ 1 ≤ len x then costCol x else 0 := by
    intro c
    induction c with
    | zero =>
      intro _
      dsimp only
      simp only [↓reduceDIte, Nat.not_lt_zero, false_and, ↓reduceIte, Finset.sum_const_zero,
        Nat.cast_zero, zero_mul, add_zero]
      refine ⟨Nat.zero_le n, fun _ _ ↦ 0,
        validKServerScheduleOn_zero (fun _ ↦ ⟨le_rfl, zero_le_one⟩) _, ?_⟩
      simp [kServerScheduleCost_def]
    | succ c ih =>
      intro hc1
      rcases ih (Nat.le_of_succ_le hc1) with ⟨hp_prev, p_prev, hv_prev, hcost_prev⟩
      let prevLen := if hc0 : c = 0 then 0 else start ⟨c - 1, by omega⟩ + len ⟨c - 1, by omega⟩
      have hv_prev' : ValidKServerScheduleOn D prevLen 0 1 (fun _ ↦ 0)
          (fun i : Fin prevLen ↦ X ⟨i.val, lt_of_lt_of_le i.isLt hp_prev⟩) p_prev := hv_prev
      have hcost_prev' : kServerScheduleCost D prevLen p_prev ≤
          (c : ℝ) * (D : ℝ) +
            ∑ x : Fin r, if x.val < c ∧ 1 ≤ len x then costCol x else 0 :=
        hcost_prev
      have hprev_eq_start : prevLen = start ⟨c, hc1⟩ := by
        dsimp only [prevLen]
        split_ifs with hc0
        · subst hc0; exact hstart0.symm
        · have hc_pred : c - 1 + 1 = c := by omega
          have hst := hstart_succ (c - 1) (by omega)
          have hidx : (⟨c - 1 + 1, by omega⟩ : Fin r) = ⟨c, hc1⟩ := by ext; exact hc_pred
          rw [hidx] at hst; exact hst.symm
      let xc : Fin r := ⟨c, hc1⟩
      let nextLen := start xc + len xc
      have hnext_eq : (if hc0 : c + 1 = 0 then 0 else
          start ⟨c + 1 - 1, by omega⟩ + len ⟨c + 1 - 1, by omega⟩) = nextLen := by
        simp [nextLen, xc]
      rw [hnext_eq]
      have hnext_le_n : nextLen ≤ n := hbound xc
      have hsum_split :
          (∑ x : Fin r, if x.val < c + 1 ∧ 1 ≤ len x then costCol x else 0) =
            (∑ x : Fin r, if x.val < c ∧ 1 ≤ len x then costCol x else 0) +
              if 1 ≤ len xc then costCol xc else 0 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ xc)]
        have hself : (if xc.val < c + 1 ∧ 1 ≤ len xc then costCol xc else 0) =
            (if xc.val < c ∧ 1 ≤ len xc then costCol xc else 0) +
              if 1 ≤ len xc then costCol xc else 0 := by
          have hxc_val : xc.val = c := rfl
          by_cases hl : 1 ≤ len xc <;> simp [hxc_val, hl]
        have hrest :
            (∑ x ∈ Finset.univ.erase xc, if x.val < c + 1 ∧ 1 ≤ len x then costCol x else 0) =
              ∑ x ∈ Finset.univ.erase xc, if x.val < c ∧ 1 ≤ len x then costCol x else 0 := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hne : x.val ≠ c := fun h ↦ Finset.ne_of_mem_erase hx (Fin.ext h)
          by_cases hlt : x.val < c <;> by_cases hl : 1 ≤ len x <;>
            simp [hlt, hl, show x.val < c + 1 ↔ x.val < c by omega]
        rw [hself, hrest, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ xc)]
        ring
      by_cases hlen_c : 1 ≤ len xc
      · rcases validKServerScheduleOn_change_init
            (init := p_prev (Fin.last prevLen))
            (hv_prev'.2.1 (Fin.last prevLen))
            (hpCol xc)
            (fin := (pCol xc) (Fin.last (len xc))) with ⟨qCol, hqCol, hqCol_cost⟩
        rcases validKServerScheduleOn_concat hv_prev' hqCol
            (fin := (pCol xc) (Fin.last (len xc))) with ⟨pComb, hvComb, hcostComb⟩
        have hlen_sum : prevLen + len xc = nextLen := by
          dsimp only [nextLen]; rw [hprev_eq_start]
        have hX_congr : ∀ i : Fin (prevLen + len xc),
            Fin.append
              (fun j : Fin prevLen ↦ X ⟨j.val, lt_of_lt_of_le j.isLt hp_prev⟩)
              (fun u : Fin (len xc) ↦
                X ⟨start xc + u.val, lt_of_lt_of_le (Nat.add_lt_add_left u.isLt _) (hbound xc)⟩)
              i =
            X ⟨(i.cast hlen_sum).val, lt_of_lt_of_le (i.cast hlen_sum).isLt hnext_le_n⟩ := by
          intro i
          by_cases hi : i.val < prevLen
          · have hidx : i = Fin.castAdd (len xc) ⟨i.val, hi⟩ := by ext; simp
            conv_lhs => rw [hidx, Fin.append_left]
            rfl
          · have hi' : i.val - prevLen < len xc := by omega
            have hidx : i = Fin.natAdd prevLen ⟨i.val - prevLen, hi'⟩ := by ext; simp; omega
            conv_lhs => rw [hidx, Fin.append_right]
            have hst : prevLen = start xc := hprev_eq_start
            congr 1; ext; dsimp; omega
        rcases validKServerScheduleOn_congr_len
            (X₂ := fun i' : Fin nextLen ↦ X ⟨i'.val, lt_of_lt_of_le i'.isLt hnext_le_n⟩)
            hlen_sum hX_congr ⟨pComb, hvComb, le_rfl⟩ with ⟨pNext, hvNext, hcostNext⟩
        refine ⟨hnext_le_n, pNext, hvNext, ?_⟩
        have hshift_bound :
            (∑ j : Fin D, |initCol xc j - p_prev (Fin.last prevLen) j|) ≤ (D : ℝ) := by
          calc ∑ j : Fin D, |initCol xc j - p_prev (Fin.last prevLen) j|
            _ ≤ ∑ _j : Fin D, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
                have ha := hinitCol xc j; have hb := hv_prev'.2.1 (Fin.last prevLen) j
                rw [abs_le]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
            _ = (D : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
        have hto_prev :
            kServerScheduleCostTo D prevLen p_prev (p_prev (Fin.last prevLen)) =
              kServerScheduleCost D prevLen p_prev := by simp [kServerScheduleCostTo_def]
        have hto_col :
            kServerScheduleCostTo D (len xc) (pCol xc) ((pCol xc) (Fin.last (len xc))) =
              kServerScheduleCost D (len xc) (pCol xc) := by simp [kServerScheduleCostTo_def]
        have hcost_le_next :
            kServerScheduleCost D nextLen pNext ≤
              kServerScheduleCostTo D nextLen pNext ((pCol xc) (Fin.last (len xc))) :=
          kServerScheduleCost_le_costTo D nextLen pNext _
        rw [hsum_split, ite_eq_left_iff.mpr fun h ↦ absurd hlen_c h]
        have hcost_prev_match : kServerScheduleCost D prevLen p_prev ≤
            (c : ℝ) * (D : ℝ) + ∑ x : Fin r, if x.val < c ∧ 1 ≤ len x then costCol x else 0 := by
          convert hcost_prev'
        have hcd : ((c : ℝ) + 1) * (D : ℝ) = (c : ℝ) * (D : ℝ) + (D : ℝ) := by ring
        push_cast; have h1 := hcostCol xc hlen_c; linarith
      · have hlen_zero : len xc = 0 := by omega
        have hprev_eq_next : prevLen = nextLen := by
          dsimp only [nextLen]; rw [hprev_eq_start, hlen_zero, add_zero]
        have hX_congr : ∀ i : Fin prevLen,
            X ⟨i.val, lt_of_lt_of_le i.isLt hp_prev⟩ =
            (fun i' : Fin nextLen ↦ X ⟨i'.val, lt_of_lt_of_le i'.isLt hnext_le_n⟩)
              (i.cast hprev_eq_next) := fun _ ↦ rfl
        have hcost_prev_to :
            kServerScheduleCostTo D prevLen p_prev (p_prev (Fin.last prevLen)) ≤
              (c : ℝ) * (D : ℝ) +
                ∑ x : Fin r, if x.val < c ∧ 1 ≤ len x then costCol x else 0 := by
          have : kServerScheduleCostTo D prevLen p_prev (p_prev (Fin.last prevLen)) =
              kServerScheduleCost D prevLen p_prev := by simp [kServerScheduleCostTo_def]
          rw [this]; exact hcost_prev'
        rcases validKServerScheduleOn_congr_len
            (X₂ := fun i' : Fin nextLen ↦ X ⟨i'.val, lt_of_lt_of_le i'.isLt hnext_le_n⟩)
            hprev_eq_next hX_congr ⟨p_prev, hv_prev', hcost_prev_to⟩ with ⟨pNext, hvNext, hcostNext⟩
        refine ⟨hnext_le_n, pNext, hvNext, ?_⟩
        rw [hsum_split, ite_eq_right_iff.mpr fun h ↦ absurd h hlen_c, add_zero]
        have hcostNext_match :
            kServerScheduleCostTo D nextLen pNext (p_prev (Fin.last prevLen)) ≤
              (c : ℝ) * (D : ℝ) + ∑ x : Fin r, if x.val < c ∧ 1 ≤ len x then costCol x else 0 := by
          convert hcostNext
        push_cast; have hD_nonneg : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
        have hle1 : kServerScheduleCost D nextLen pNext ≤
            kServerScheduleCostTo D nextLen pNext (p_prev (Fin.last prevLen)) :=
          kServerScheduleCost_le_costTo D nextLen pNext _
        linarith
  rcases hprefix r le_rfl with ⟨_, p, hv, hcost⟩
  have hfull_len :
      (if hc0 : r = 0 then 0 else start ⟨r - 1, by omega⟩ + len ⟨r - 1, by omega⟩) = n := by
    simp only [Nat.ne_of_gt hr, ↓reduceDIte]; exact hend
  have hcost_to :
      kServerScheduleCostTo D
        (if hc0 : r = 0 then 0 else start ⟨r - 1, by omega⟩ + len ⟨r - 1, by omega⟩)
        p (p (Fin.last _)) ≤
      (r : ℝ) * (D : ℝ) +
        ∑ x : Fin r, if x.val < r ∧ 1 ≤ len x then costCol x else 0 := by
    have : kServerScheduleCostTo D _ p (p (Fin.last _)) = kServerScheduleCost D _ p := by
      simp [kServerScheduleCostTo_def]
    rw [this]; exact hcost
  rcases validKServerScheduleOn_congr_len hfull_len (fun _ ↦ rfl)
      ⟨p, hv, hcost_to⟩ with ⟨pFinal, hvFinal, hcostFinal⟩
  refine ⟨pFinal, hvFinal, ?_⟩
  have hle1 : kServerScheduleCost D n pFinal ≤
      kServerScheduleCostTo D n pFinal (p (Fin.last _)) :=
    kServerScheduleCost_le_costTo D n pFinal _
  have hsum_all :
      (∑ x : Fin r, if x.val < r ∧ 1 ≤ len x then costCol x else 0) =
        ∑ x ∈ Finset.univ.filter (fun x : Fin r ↦ 1 ≤ len x), costCol x := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [x.isLt]
  linarith

/-! ### 3. Column-Interval Decomposition of a Request Sequence -/

private noncomputable def seqPointX {n : ℕ} (i : Fin n) : ℝ :=
  ((i.val + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)

private theorem seqPointX_nonneg {n : ℕ} (i : Fin n) : 0 ≤ seqPointX i := by
  dsimp only [seqPointX]; positivity

private theorem seqPointX_le_one {n : ℕ} (i : Fin n) : seqPointX i ≤ 1 := by
  dsimp only [seqPointX]
  rw [div_le_one (by positivity)]
  exact_mod_cast Nat.succ_le_succ (Nat.le_of_lt i.isLt)

private theorem seqPointX_strictMono (n : ℕ) : StrictMono (seqPointX (n := n)) := by
  intro i j hij
  dsimp only [seqPointX]
  rw [div_lt_div_iff_of_pos_right (by positivity), Nat.cast_lt]
  exact Nat.succ_lt_succ hij

private noncomputable def colIndices {r s : ℕ} (G : UnitSquareGridding r s) (n : ℕ)
    (x : Fin r) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i : Fin n ↦ G.cols.memCell x (seqPointX i)

private noncomputable def colSliceLen {r s : ℕ} (G : UnitSquareGridding r s) (n : ℕ)
    (x : Fin r) : ℕ :=
  (colIndices G n x).card

private noncomputable def colSliceStart {r s : ℕ} (G : UnitSquareGridding r s) (n : ℕ)
    (x : Fin r) : ℕ :=
  ∑ x' ∈ Finset.Iio x, colSliceLen G n x'

private theorem colIndices_disjoint {r s : ℕ} (G : UnitSquareGridding r s) (n : ℕ) :
    ((Finset.univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint (colIndices G n) := by
  classical
  intro x _ y _ hxy
  change Disjoint (colIndices G n x) (colIndices G n y)
  rw [Finset.disjoint_left]
  intro i hix hiy
  simp only [colIndices, Finset.mem_filter, Finset.mem_univ, true_and] at hix hiy
  exact hxy (G.cols.unique_of_memCell hix hiy)

private theorem colIndices_biUnion_univ {r s : ℕ} (G : UnitSquareGridding r s) (n : ℕ) :
    (Finset.univ : Finset (Fin r)).biUnion (colIndices G n) = Finset.univ := by
  classical
  ext i
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, colIndices, Finset.mem_filter,
    iff_true]
  exact ⟨G.cols.cellOf (seqPointX_nonneg i) (seqPointX_le_one i),
    G.cols.memCell_cellOf (seqPointX_nonneg i) (seqPointX_le_one i)⟩

private theorem sum_colSliceLen {r s : ℕ} (G : UnitSquareGridding r s) (n : ℕ) :
    ∑ x : Fin r, colSliceLen G n x = n := by
  have hcard : ((Finset.univ : Finset (Fin r)).biUnion (colIndices G n)).card =
      ∑ x : Fin r, colSliceLen G n x :=
    Finset.card_biUnion (colIndices_disjoint G n)
  rw [colIndices_biUnion_univ, Finset.card_univ, Fintype.card_fin] at hcard
  exact hcard.symm

private theorem colSliceStart_zero {r s : ℕ} (G : UnitSquareGridding r s) (n : ℕ)
    (hr : 0 < r) : colSliceStart G n ⟨0, hr⟩ = 0 := by
  dsimp only [colSliceStart]
  exact Finset.sum_eq_zero fun y hy ↦ by
    have := Fin.lt_def.mp (Finset.mem_Iio.mp hy); dsimp at this; omega

private theorem colSliceStart_succ {r s : ℕ} (G : UnitSquareGridding r s) (n : ℕ)
    (c : ℕ) (hc : c + 1 < r) :
    colSliceStart G n ⟨c + 1, hc⟩ =
      colSliceStart G n ⟨c, Nat.lt_of_succ_lt hc⟩ +
        colSliceLen G n ⟨c, Nat.lt_of_succ_lt hc⟩ := by
  let xc : Fin r := ⟨c, Nat.lt_of_succ_lt hc⟩
  let xc1 : Fin r := ⟨c + 1, hc⟩
  have hIio : Finset.Iio xc1 = insert xc (Finset.Iio xc) := by
    ext y
    simp only [Finset.mem_Iio, Finset.mem_insert, Fin.lt_def, Fin.ext_iff, xc, xc1]
    omega
  dsimp only [colSliceStart]
  rw [hIio, Finset.sum_insert (Finset.notMem_Iio_self), add_comm]

private theorem colSliceStart_end {r s : ℕ} (G : UnitSquareGridding r s) (n : ℕ)
    (hr : 0 < r) :
    colSliceStart G n ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ +
      colSliceLen G n ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ = n := by
  let xlast : Fin r := ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
  have huniv : insert xlast (Finset.Iio xlast) = Finset.univ := by
    ext y
    simp only [Finset.mem_insert, Finset.mem_Iio, Finset.mem_univ, iff_true, Fin.lt_def,
      Fin.ext_iff, xlast]
    have := y.isLt; omega
  calc colSliceStart G n xlast + colSliceLen G n xlast
    _ = ∑ x ∈ insert xlast (Finset.Iio xlast), colSliceLen G n x := by
        rw [Finset.sum_insert (Finset.notMem_Iio_self), add_comm]; rfl
    _ = ∑ x : Fin r, colSliceLen G n x := by rw [huniv]
    _ = n := sum_colSliceLen G n

private theorem colSliceStart_add_len_le {r s : ℕ} (G : UnitSquareGridding r s) (n : ℕ)
    (x : Fin r) : colSliceStart G n x + colSliceLen G n x ≤ n := by
  have hsum := Finset.sum_le_sum_of_subset (Finset.subset_univ (insert x (Finset.Iio x)))
    (f := colSliceLen G n)
  rw [Finset.sum_insert (Finset.notMem_Iio_self), add_comm, sum_colSliceLen] at hsum
  exact hsum

private theorem memCell_col_mono {r s : ℕ} (G : UnitSquareGridding r s) {x₁ x₂ : Fin r}
    {t₁ t₂ : ℝ} (h₁ : G.cols.memCell x₁ t₁) (h₂ : G.cols.memCell x₂ t₂) (hx : x₁ < x₂) :
    t₁ < t₂ := by
  have hb1 := G.cols.memCell_bounds h₁
  have h2_gt := h₂.1
  have hx2_ne : x₂.val ≠ 0 := by have := Fin.lt_def.mp hx; omega
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx2_ne] at h2_gt
  have hmono : G.cols.bounds x₁.succ ≤ G.cols.bounds x₂.castSucc :=
    G.cols.strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hx)
  linarith

private theorem slice_mem_colIndices {r s : ℕ} (G : UnitSquareGridding r s) (n : ℕ)
    (x : Fin r) (u : Fin (colSliceLen G n x)) :
    (⟨colSliceStart G n x + u.val,
      lt_of_lt_of_le (Nat.add_lt_add_left u.isLt _) (colSliceStart_add_len_le G n x)⟩ : Fin n) ∈
      colIndices G n x := by
  classical
  let idx : Fin n := ⟨colSliceStart G n x + u.val,
    lt_of_lt_of_le (Nat.add_lt_add_left u.isLt _) (colSliceStart_add_len_le G n x)⟩
  let x₀ : Fin r := G.cols.cellOf (seqPointX_nonneg idx) (seqPointX_le_one idx)
  have hx₀_mem : G.cols.memCell x₀ (seqPointX idx) :=
    G.cols.memCell_cellOf (seqPointX_nonneg idx) (seqPointX_le_one idx)
  suffices hx_eq : x₀ = x by
    simp only [colIndices, Finset.mem_filter, Finset.mem_univ, true_and]
    change G.cols.memCell x (seqPointX idx)
    rw [← hx_eq]; exact hx₀_mem
  by_contra hne
  rcases lt_trichotomy x₀ x with hlt | heq | hgt
  · let Slt : Finset (Fin n) := (Finset.Iio x).biUnion (colIndices G n)
    have hSlt_card : Slt.card = colSliceStart G n x :=
      Finset.card_biUnion fun a _ b _ hab ↦
        colIndices_disjoint G n (Finset.mem_univ a) (Finset.mem_univ b) hab
    have hsub : insert idx (Finset.Iio idx) ⊆ Slt := by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk_lt
      · exact Finset.mem_biUnion.mpr ⟨x₀, Finset.mem_Iio.mpr hlt,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀_mem⟩⟩
      · let xk : Fin r := G.cols.cellOf (seqPointX_nonneg k) (seqPointX_le_one k)
        have hxk_mem := G.cols.memCell_cellOf (seqPointX_nonneg k) (seqPointX_le_one k)
        have hxk_le : xk ≤ x₀ := by
          by_contra hxk_gt; push Not at hxk_gt
          linarith [memCell_col_mono G hx₀_mem hxk_mem hxk_gt,
            seqPointX_strictMono n (Finset.mem_Iio.mp hk_lt)]
        exact Finset.mem_biUnion.mpr ⟨xk, Finset.mem_Iio.mpr (lt_of_le_of_lt hxk_le hlt),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxk_mem⟩⟩
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem Finset.notMem_Iio_self, Fin.card_Iio, hSlt_card] at hcard_le
    dsimp only [idx] at hcard_le; omega
  · exact hne heq
  · let Sle : Finset (Fin n) := (insert x (Finset.Iio x)).biUnion (colIndices G n)
    have hSle_card : Sle.card = colSliceStart G n x + colSliceLen G n x := by
      rw [Finset.card_biUnion (fun a _ b _ hab ↦
        colIndices_disjoint G n (Finset.mem_univ a) (Finset.mem_univ b) hab),
        Finset.sum_insert Finset.notMem_Iio_self, add_comm]; rfl
    have hsub : Sle ⊆ Finset.Iio idx := by
      intro k hk
      rcases Finset.mem_biUnion.mp hk with ⟨xk, hxk_mem_set, hk_col⟩
      simp only [colIndices, Finset.mem_filter, Finset.mem_univ, true_and] at hk_col
      have hxk_le : xk ≤ x := by
        rcases Finset.mem_insert.mp hxk_mem_set with rfl | hlt'
        · exact le_rfl
        · exact le_of_lt (Finset.mem_Iio.mp hlt')
      exact Finset.mem_Iio.mpr ((seqPointX_strictMono n).lt_iff_lt.mp
        (memCell_col_mono G hk_col hx₀_mem (lt_of_le_of_lt hxk_le hgt)))
    have hcard_le := Finset.card_le_card hsub
    rw [hSle_card, Fin.card_Iio] at hcard_le
    dsimp only [idx] at hcard_le; omega

private theorem mem_colIndices_iff {r s n : ℕ} (G : UnitSquareGridding r s) (x : Fin r)
    (i : Fin n) :
    i ∈ colIndices G n x ↔
      colSliceStart G n x ≤ i.val ∧ i.val < colSliceStart G n x + colSliceLen G n x := by
  classical
  let icoSet : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦
    colSliceStart G n x ≤ j.val ∧ j.val < colSliceStart G n x + colSliceLen G n x
  have hsub : icoSet ⊆ colIndices G n x := by
    intro j hj
    rcases (Finset.mem_filter.mp hj).2 with ⟨hlo, hhi⟩
    let u : Fin (colSliceLen G n x) := ⟨j.val - colSliceStart G n x, by omega⟩
    have hj_eq : (⟨colSliceStart G n x + u.val,
        lt_of_lt_of_le (Nat.add_lt_add_left u.isLt _) (colSliceStart_add_len_le G n x)⟩ : Fin n) =
        j := by ext; simp [u]; omega
    rw [← hj_eq]; exact slice_mem_colIndices G n x u
  have hcard_ico : icoSet.card = colSliceLen G n x := by
    refine (Finset.card_bij (fun (u : Fin (colSliceLen G n x)) _ ↦
        (⟨colSliceStart G n x + u.val,
          lt_of_lt_of_le (Nat.add_lt_add_left u.isLt _) (colSliceStart_add_len_le G n x)⟩ : Fin n))
      (fun u _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Nat.le_add_right _ _, Nat.add_lt_add_left u.isLt _⟩)
      (fun u₁ _ u₂ _ heq ↦ Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega))
      (fun j hj ↦ by
        rcases (Finset.mem_filter.mp hj).2 with ⟨hlo, hhi⟩
        exact ⟨⟨j.val - colSliceStart G n x, by omega⟩, Finset.mem_univ _,
          Fin.ext (by simp; omega)⟩)).symm.trans (Finset.card_fin _)
  have heq_set : icoSet = colIndices G n x :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard_ico]; rfl)
  rw [← heq_set]; simp [icoSet]

/-! ### 4. Inductive Schedule Construction and Theorem 2 (`p:k-server-tww`) -/

/-- **Section 6.1 (inductive schedule construction)**: For any non-trivial permutation `π`
(`2 ≤ k_pat`), `d = ⌈5 c_π⌉`, `t n : ℕ`, and `π`-avoiding sequence `X : Fin n → ℝ` in `[0, 1]^n`
in general position, there exists a `(d ^ t)`-server schedule on `[0, 1]` starting at `0` of total
cost at most `b_t * d ^ t * n ^ (1 / (t + 1))`. -/
theorem exists_kServerSchedule_pow_of_avoidsPattern {k_pat : ℕ} (hk : 2 ≤ k_pat)
    (π : Equiv.Perm (Fin k_pat)) (t n : ℕ) {X : Fin n → ℝ}
    (hX_gp : InGeneralPositionSeq X)
    (hX01 : ∀ i : Fin n, X i ∈ Set.Icc (0 : ℝ) 1)
    (hav : SeqAvoidsPattern X π) :
    let d := Nat.ceil (5 * π.furediHajnalLimit)
    ∃ p : Fin (n + 1) → Fin (d ^ t) → ℝ,
      ValidKServerScheduleOn (d ^ t) n 0 1 (fun _ ↦ 0) X p ∧
      kServerScheduleCost (d ^ t) n p ≤
        kServerTwwCoeff t * ((d ^ t : ℕ) : ℝ) * (n : ℝ) ^ ((1 : ℝ) / ((t + 1 : ℕ) : ℝ)) := by
  classical
  intro d
  have hfh_ge1 : 1 ≤ π.furediHajnalLimit := π.one_le_furediHajnalLimit hk
  have hd_ge5 : 5 ≤ d := by
    have h5 : (5 : ℝ) ≤ (d : ℝ) := le_trans (by linarith) (Nat.le_ceil _)
    exact_mod_cast h5
  have hd_pos : 0 < d := by omega
  have hd_real_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  induction t generalizing n X with
  | zero =>
    rcases exists_one_server_embed_on (D := d ^ 0) (Nat.one_le_pow 0 d hd_pos)
        le_rfl zero_le_one le_rfl hX01 with ⟨p, _, hp, hcost⟩
    have hinit0 : (fun r : Fin (d ^ 0) ↦ if r.val = 0 then (0 : ℝ) else 0) = fun _ ↦ 0 := by
      ext r; simp
    rw [hinit0] at hp
    refine ⟨p, hp, ?_⟩
    have hpow0 : ((d ^ 0 : ℕ) : ℝ) = 1 := by simp
    rw [kServerTwwCoeff_zero, hpow0]
    norm_num
    rw [sub_zero, mul_one] at hcost; exact hcost
  | succ t ih =>
    set m : ℝ := (n : ℝ) ^ ((1 : ℝ) / ((t + 2 : ℕ) : ℝ))
    have hm_nonneg : 0 ≤ m := Real.rpow_nonneg (Nat.cast_nonneg n) _
    have ht2_pos : (0 : ℝ) < ((t + 2 : ℕ) : ℝ) := by positivity
    by_cases hgrid_cond : 2 ≤ m ∧ m ≤ ((seqToPointSet X).card : ℝ) / (d : ℝ)
    · rcases hgrid_cond with ⟨hm2, hmn⟩
      have hm_pos : 0 < m := by linarith
      have hn_pos : 0 < (n : ℝ) := by
        by_contra hle; push Not at hle
        have hn0 : n = 0 := by exact_mod_cast le_antisymm hle (Nat.cast_nonneg n)
        have hm0 : m = 0 := by dsimp [m]; rw [hn0, Nat.cast_zero, Real.zero_rpow (by positivity)]
        linarith
      rcases exists_balanced_gridding_of_avoidsPattern hk π
          (inGeneralPosition_seqToPointSet hX_gp) (seqToPointSet_in_unitSquare hX01)
          (pointSetAvoidsPattern_seqToPointSet hav) hm2 hmn with
        ⟨r, s, G, ⟨hm_r, hr_3m, hm_s, hs_3m⟩, hcol_cells, hrow_cells, _, hrow_tall⟩
      have hr_pos : 0 < r := by
        have : (0 : ℝ) < (r : ℝ) := by linarith
        exact_mod_cast this
      let len : Fin r → ℕ := colSliceLen G n
      let start : Fin r → ℕ := colSliceStart G n
      let sliceEmb : ∀ x : Fin r, Fin (len x) ↪o Fin n := fun x ↦
        OrderEmbedding.ofStrictMono
          (fun u : Fin (len x) ↦
            ⟨start x + u.val,
              lt_of_lt_of_le (Nat.add_lt_add_left u.isLt _) (colSliceStart_add_len_le G n x)⟩)
          (fun _ _ huv ↦ Fin.mk_lt_mk.mpr (Nat.add_lt_add_left huv _))
      let rowOf : ∀ (x : Fin r), Fin (len x) → Fin s := fun x u ↦
        G.rows.cellOf (hX01 (sliceEmb x u)).1 (hX01 (sliceEmb x u)).2
      let cellSet : Fin r → Fin s → Finset (Fin n) := fun x y ↦
        (colIndices G n x).filter fun i : Fin n ↦ G.rows.memCell y (X i)
      let cellCost : Fin r → Fin s → ℝ := fun x y ↦
        if (40 : ℝ) / m < G.rows.width y then
          ((cellSet x y).card : ℝ) * G.rows.width y
        else
          ((40 : ℝ) / m) * (kServerTwwCoeff t * ((d ^ t : ℕ) : ℝ) *
            ((cellSet x y).card : ℝ) ^ ((1 : ℝ) / ((t + 1 : ℕ) : ℝ)))
      have hcol_sched : ∀ x : Fin r,
          ∃ (initCol : Fin (d ^ (t + 1)) → ℝ) (pCol : Fin (len x + 1) → Fin (d ^ (t + 1)) → ℝ),
            (∀ j : Fin (d ^ (t + 1)), initCol j ∈ Set.Icc (0 : ℝ) 1) ∧
            ValidKServerScheduleOn (d ^ (t + 1)) (len x) 0 1 initCol
              (fun u : Fin (len x) ↦ X (sliceEmb x u)) pCol ∧
            (1 ≤ len x →
              kServerScheduleCost (d ^ (t + 1)) (len x) pCol ≤
                ∑ y ∈ Finset.univ.filter (fun y : Fin s ↦ 1 ≤ (cellSet x y).card),
                  cellCost x y) := by
        intro x
        let L := len x
        let Xcol : Fin L → ℝ := fun u ↦ X (sliceEmb x u)
        let activeRows : Finset (Fin s) := Finset.univ.image (rowOf x)
        have hactive_le : activeRows.card ≤ d := by
          refine le_trans (Finset.card_le_card ?_) (hcol_cells x)
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨u, _, hy_eq⟩
          rw [← hy_eq]
          let i := sliceEmb x u
          have hi_col := slice_mem_colIndices G n x u
          simp only [colIndices, Finset.mem_filter, Finset.mem_univ, true_and] at hi_col ⊢
          exact ⟨mkPoint2 (seqPointX i) (X i),
            Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩,
            by dsimp only [i]; exact hi_col,
            by simpa [yCoord_mkPoint2] using G.rows.memCell_cellOf (hX01 i).1 (hX01 i).2⟩
        let rowToGrp : Fin s → Fin d := fun y ↦
          if hy : y ∈ activeRows then
            ⟨(activeRows.filter fun y' ↦ y' < y).card,
              lt_of_lt_of_le (filter_lt_card_lt activeRows hy) hactive_le⟩
          else ⟨0, hd_pos⟩
        let grp : Fin L → Fin d := fun u ↦ rowToGrp (rowOf x u)
        let grpSet : Fin d → Finset (Fin L) := fun j ↦
          Finset.univ.filter fun u : Fin L ↦ grp u = j
        have hgrpSet_eq : ∀ (j : Fin d) (hj : j.val < activeRows.card),
            grpSet j = Finset.univ.filter (fun u : Fin L ↦
              rowOf x u = (activeRows.orderEmbOfFin rfl) ⟨j.val, hj⟩) := by
          intro j hj
          let y := (activeRows.orderEmbOfFin rfl) ⟨j.val, hj⟩
          have hy_mem : y ∈ activeRows := by
            have hr := activeRows.range_orderEmbOfFin rfl
            have hm : y ∈ Set.range (activeRows.orderEmbOfFin rfl) := ⟨⟨j.val, hj⟩, rfl⟩
            rwa [hr] at hm
          ext u
          have hu_mem : rowOf x u ∈ activeRows := Finset.mem_image_of_mem _ (Finset.mem_univ u)
          simp only [grpSet, grp, rowToGrp, hu_mem, ↓reduceDIte, Finset.mem_filter,
            Finset.mem_univ, true_and]
          constructor
          · intro hfin
            have hval : (activeRows.filter fun y' ↦ y' < rowOf x u).card = j.val :=
              congrArg Fin.val hfin
            have happ_u := orderEmbOfFin_apply_count_lt activeRows (rowOf x u) hu_mem
            have hidx_eq : (⟨(activeRows.filter fun y' ↦ y' < rowOf x u).card,
                filter_lt_card_lt activeRows hu_mem⟩ : Fin activeRows.card) = ⟨j.val, hj⟩ := by
              ext; exact hval
            rw [← happ_u, hidx_eq]
          · intro hrow_eq
            ext
            change (activeRows.filter fun y' ↦ y' < rowOf x u).card = j.val
            rw [hrow_eq]
            exact congrArg Fin.val ((activeRows.orderEmbOfFin rfl).injective
              (orderEmbOfFin_apply_count_lt activeRows y hy_mem))
        have hgrpSet_empty : ∀ (j : Fin d), activeRows.card ≤ j.val → grpSet j = ∅ := by
          intro j hj
          ext u
          have hu_mem : rowOf x u ∈ activeRows := Finset.mem_image_of_mem _ (Finset.mem_univ u)
          simp only [grpSet, grp, rowToGrp, hu_mem, ↓reduceDIte, Finset.mem_filter,
            Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          intro hfin
          have hval : (activeRows.filter fun y' ↦ y' < rowOf x u).card = j.val :=
            congrArg Fin.val hfin
          have hlt := filter_lt_card_lt activeRows hu_mem; omega
        have hcell_card_eq : ∀ (j : Fin d) (hj : j.val < activeRows.card),
            (grpSet j).card = (cellSet x ((activeRows.orderEmbOfFin rfl) ⟨j.val, hj⟩)).card := by
          intro j hj
          let y := (activeRows.orderEmbOfFin rfl) ⟨j.val, hj⟩
          rw [hgrpSet_eq j hj]
          refine Finset.card_bij (fun u _ ↦ sliceEmb x u)
            (fun u hu ↦ Finset.mem_filter.mpr ⟨slice_mem_colIndices G n x u, by
              rw [← (Finset.mem_filter.mp hu).2]
              exact G.rows.memCell_cellOf (hX01 (sliceEmb x u)).1 (hX01 (sliceEmb x u)).2⟩)
            (fun _ _ _ _ heq ↦ (sliceEmb x).injective heq)
            (fun i hi ↦ by
              rcases Finset.mem_filter.mp hi with ⟨hi_col, hi_row⟩
              rcases (mem_colIndices_iff G x i).mp hi_col with ⟨hlo, hhi⟩
              let u : Fin L := ⟨i.val - start x, by
                change i.val - colSliceStart G n x < colSliceLen G n x; omega⟩
              have hu_slice : sliceEmb x u = i := by
                ext; change colSliceStart G n x + (i.val - colSliceStart G n x) = i.val; omega
              refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩, hu_slice⟩
              dsimp only [rowOf]; rw [hu_slice]
              exact G.rows.cellOf_eq_of_memCell (hX01 i).1 (hX01 i).2 hi_row)
        let subIdx : ∀ j : Fin d, Fin (grpSet j).card ↪o Fin L := fun j ↦
          (grpSet j).orderEmbOfFin rfl
        have hsubIdx : ∀ (j : Fin d) (u : Fin L) (hu : grp u = j),
            ∃ (hlt : ((grpSet j).filter fun v ↦ v < u).card < (grpSet j).card),
              subIdx j ⟨((grpSet j).filter fun v ↦ v < u).card, hlt⟩ = u := by
          intro j u hu
          have hu_mem : u ∈ grpSet j := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
          exact ⟨filter_lt_card_lt (grpSet j) hu_mem,
            orderEmbOfFin_apply_count_lt (grpSet j) u hu_mem⟩
        have hgrp_sched : ∀ j : Fin d,
            ∃ (initJ : Fin (d ^ t) → ℝ) (pJ : Fin ((grpSet j).card + 1) → Fin (d ^ t) → ℝ),
              (∀ r : Fin (d ^ t), initJ r ∈ Set.Icc (0 : ℝ) 1) ∧
              ValidKServerScheduleOn (d ^ t) (grpSet j).card 0 1 initJ
                (fun w ↦ Xcol (subIdx j w)) pJ ∧
              kServerScheduleCost (d ^ t) (grpSet j).card pJ ≤
                if hj : j.val < activeRows.card then
                  cellCost x ((activeRows.orderEmbOfFin rfl) ⟨j.val, hj⟩)
                else 0 := by
          intro j
          by_cases hj : j.val < activeRows.card
          · simp only [hj, ↓reduceDIte]
            let y := (activeRows.orderEmbOfFin rfl) ⟨j.val, hj⟩
            let ay := G.rows.bounds y.castSucc
            let by_ := G.rows.bounds y.succ
            have hay0 : 0 ≤ ay := by
              have h0le := G.rows.strictMono.monotone (Fin.zero_le y.castSucc)
              linarith [G.rows.zero_eq]
            have hby1 : by_ ≤ 1 := by
              have hle1 := G.rows.strictMono.monotone (Fin.le_last y.succ)
              linarith [G.rows.last_eq]
            have hab_lt : ay < by_ := G.rows.strictMono y.castSucc_lt_succ
            have hab_le : ay ≤ by_ := le_of_lt hab_lt
            have hw_eq : by_ - ay = G.rows.width y := rfl
            have hXw_mem : ∀ w : Fin (grpSet j).card, Xcol (subIdx j w) ∈ Set.Icc ay by_ := by
              intro w
              have hw_in : subIdx j w ∈ grpSet j := by
                have hr := (grpSet j).range_orderEmbOfFin rfl
                have hm : subIdx j w ∈ Set.range (subIdx j) := ⟨w, rfl⟩
                rwa [hr] at hm
              have hrow_eq : rowOf x (subIdx j w) = y := by
                have hw_in' : subIdx j w ∈ Finset.univ.filter (fun u : Fin L ↦
                    rowOf x u = (activeRows.orderEmbOfFin rfl) ⟨j.val, hj⟩) := by
                  rw [← hgrpSet_eq j hj]; exact hw_in
                exact (Finset.mem_filter.mp hw_in').2
              have hm_cell := G.rows.memCell_cellOf (hX01 (sliceEmb x (subIdx j w))).1
                (hX01 (sliceEmb x (subIdx j w))).2
              change G.rows.memCell (rowOf x (subIdx j w)) (Xcol (subIdx j w)) at hm_cell
              rw [hrow_eq] at hm_cell
              exact G.rows.memCell_bounds hm_cell
            by_cases htall : (40 : ℝ) / m < G.rows.width y
            · rcases exists_one_server_embed_on (D := d ^ t) (Nat.one_le_pow t d hd_pos)
                  hay0 hab_le hby1 hXw_mem with ⟨pJ, hinitJ, hpJ, hcostJ⟩
              refine ⟨_, pJ, hinitJ, hpJ, ?_⟩
              dsimp only [cellCost]
              rw [ite_eq_left_iff.mpr fun h ↦ absurd htall h, ← hcell_card_eq j hj, ← hw_eq]
              exact hcostJ
            · let Y : Fin (grpSet j).card → ℝ := fun w ↦ (Xcol (subIdx j w) - ay) / (by_ - ay)
              have hba_pos : 0 < by_ - ay := sub_pos.mpr hab_lt
              have hY01 : ∀ w : Fin (grpSet j).card, Y w ∈ Set.Icc 0 1 := fun w ↦ by
                have hw := hXw_mem w
                exact ⟨div_nonneg (sub_nonneg.mpr hw.1) (le_of_lt hba_pos),
                  (div_le_one hba_pos).mpr (sub_le_sub_right hw.2 ay)⟩
              have hY_gp : InGeneralPositionSeq Y :=
                inGeneralPositionSeq_affine (inGeneralPositionSeq_comp_emb
                  (inGeneralPositionSeq_comp_emb hX_gp (sliceEmb x)) (subIdx j)) hab_lt
              have hY_av : SeqAvoidsPattern Y π :=
                seqAvoidsPattern_affine (seqAvoidsPattern_comp_emb
                  (seqAvoidsPattern_comp_emb hav (sliceEmb x)) (subIdx j)) hab_lt
              rcases ih (grpSet j).card hY_gp hY01 hY_av with ⟨q, hq, hq_cost⟩
              have hsc := validKServerScheduleOn_scale hab_le hq
                (init := fun _ ↦ 0) (fin := q (Fin.last _))
              have hY_recover : (fun w ↦ ay + (by_ - ay) * Y w) = fun w ↦ Xcol (subIdx j w) := by
                ext w; dsimp only [Y]; rw [mul_div_cancel₀ _ (ne_of_gt hba_pos)]; ring
              let pJ := scaleSchedule ay by_ q
              refine ⟨fun _ ↦ ay, pJ, fun _ ↦ ⟨hay0, le_trans hab_le hby1⟩,
                ⟨by dsimp only [pJ]; simpa using hsc.1.1,
                  fun i r ↦ ⟨le_trans hay0 (hsc.1.2.1 i r).1, le_trans (hsc.1.2.1 i r).2 hby1⟩,
                  fun i ↦ let ⟨r, hr⟩ := hsc.1.2.2 i; ⟨r, hr.trans (congrFun hY_recover i)⟩⟩, ?_⟩
              have hcost_sc : kServerScheduleCost (d ^ t) (grpSet j).card pJ =
                  (by_ - ay) * kServerScheduleCost (d ^ t) (grpSet j).card q := by
                have h2 := hsc.2
                simp only [kServerScheduleCostTo_def, scaleSchedule_apply, sub_self, abs_zero,
                  Finset.sum_const_zero, add_zero] at h2
                dsimp only [pJ]; exact h2
              dsimp only [cellCost]
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h htall, ← hcell_card_eq j hj,
                hcost_sc, hw_eq]
              exact mul_le_mul (not_lt.mp htall) hq_cost
                (kServerScheduleCost_nonneg _ _ _) (by positivity)
          · simp only [hj, ↓reduceDIte]
            have hemp : (grpSet j).card = 0 := by rw [hgrpSet_empty j (by omega), Finset.card_empty]
            refine ⟨fun _ ↦ 0, fun _ _ ↦ 0, fun _ ↦ ⟨le_rfl, zero_le_one⟩,
              ⟨rfl, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩, fun w ↦ by exfalso; have := w.isLt; omega⟩, ?_⟩
            simp [kServerScheduleCost_def]
        choose initGrp pGrp hinitGrp hpGrp hcostGrp using hgrp_sched
        rcases validKServerScheduleOn_interleave_groups grp Xcol subIdx hsubIdx initGrp pGrp hpGrp
          with ⟨pProd, hpProd, hcostProd⟩
        have hpow_succ : d * d ^ t = d ^ (t + 1) := (pow_succ' d t).symm
        let initCol : Fin (d ^ (t + 1)) → ℝ := fun k ↦
          initGrp (finProdFinEquiv.symm (k.cast hpow_succ.symm)).1
            (finProdFinEquiv.symm (k.cast hpow_succ.symm)).2
        let pCol : Fin (L + 1) → Fin (d ^ (t + 1)) → ℝ := fun i k ↦
          pProd i (k.cast hpow_succ.symm)
        refine ⟨initCol, pCol, fun k ↦ hinitGrp _ _,
          ⟨funext fun k ↦ congrFun hpProd.1 (k.cast hpow_succ.symm),
            fun i k ↦ hpProd.2.1 i (k.cast hpow_succ.symm),
            fun i ↦ let ⟨k, hk⟩ := hpProd.2.2 i; ⟨k.cast hpow_succ, by simpa [pCol] using hk⟩⟩,
          fun _ ↦ ?_⟩
        have hcost_eq : kServerScheduleCost (d ^ (t + 1)) L pCol =
            kServerScheduleCost (d * d ^ t) L pProd := by
          dsimp only [kServerScheduleCost_def, pCol]
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [← Equiv.sum_comp (finCongr hpow_succ.symm)]; rfl
        rw [hcost_eq, hcostProd]
        calc ∑ j : Fin d, kServerScheduleCost (d ^ t) (grpSet j).card (pGrp j)
          _ ≤ ∑ j : Fin d,
                if hj : j.val < activeRows.card then
                  cellCost x ((activeRows.orderEmbOfFin rfl) ⟨j.val, hj⟩)
                else 0 := Finset.sum_le_sum fun j _ ↦ hcostGrp j
          _ = ∑ y ∈ activeRows, cellCost x y := by
              let embA := activeRows.orderEmbOfFin rfl
              have hrangeA :
                  (Finset.univ : Finset (Fin activeRows.card)).image embA = activeRows := by
                ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and]
                constructor
                · rintro ⟨w, rfl⟩
                  have hm : embA w ∈ Set.range embA := ⟨w, rfl⟩
                  rwa [Finset.range_orderEmbOfFin] at hm
                · intro hy
                  have hm : y ∈ Set.range embA := by rw [Finset.range_orderEmbOfFin]; exact hy
                  exact hm
              conv_rhs => rw [← hrangeA]
              rw [Finset.sum_image (fun _ _ _ _ h ↦ embA.injective h)]
              let liftIdx : Fin activeRows.card ↪ Fin d :=
                ⟨fun w ↦ ⟨w.val, lt_of_lt_of_le w.isLt hactive_le⟩,
                  fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
              rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image liftIdx))
                (fun j _ hj_not ↦ by
                  have hnot_lt : ¬ j.val < activeRows.card := fun hlt ↦
                    hj_not (Finset.mem_image.mpr ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
                  simp [hnot_lt]),
                Finset.sum_image (fun _ _ _ _ h ↦ liftIdx.injective h)]
              exact Finset.sum_congr rfl fun w _ ↦ by
                have hlt : (liftIdx w).val < activeRows.card := w.isLt
                rw [dite_eq_left hlt]; congr 1
          _ = ∑ y ∈ Finset.univ.filter (fun y : Fin s ↦ 1 ≤ (cellSet x y).card), cellCost x y := by
              congr 1; ext y
              change y ∈ Finset.univ.image (rowOf x) ↔
                y ∈ Finset.univ.filter (fun y : Fin s ↦ 1 ≤ (cellSet x y).card)
              simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter,
                Finset.one_le_card]
              constructor
              · rintro ⟨u, rfl⟩
                exact ⟨sliceEmb x u, Finset.mem_filter.mpr ⟨slice_mem_colIndices G n x u,
                  G.rows.memCell_cellOf (hX01 (sliceEmb x u)).1 (hX01 (sliceEmb x u)).2⟩⟩
              · rintro ⟨i, hi⟩
                rcases Finset.mem_filter.mp hi with ⟨hi_col, hi_row⟩
                rcases (mem_colIndices_iff G x i).mp hi_col with ⟨hlo, hhi⟩
                let u : Fin L := ⟨i.val - start x, by
                  change i.val - colSliceStart G n x < colSliceLen G n x; omega⟩
                have hu_slice : sliceEmb x u = i := by
                  ext; change colSliceStart G n x + (i.val - colSliceStart G n x) = i.val; omega
                refine ⟨u, ?_⟩; dsimp only [rowOf]; rw [hu_slice]
                exact G.rows.cellOf_eq_of_memCell (hX01 i).1 (hX01 i).2 hi_row
      choose initCol pCol hinitCol hpCol hcostCol using hcol_sched
      rcases validKServerScheduleOn_concat_blocks hr_pos len start
          (colSliceStart_zero G n hr_pos) (colSliceStart_succ G n)
          (colSliceStart_end G n hr_pos) (colSliceStart_add_len_le G n)
          X initCol hinitCol pCol hpCol
          (fun x ↦ ∑ y ∈ Finset.univ.filter (fun y : Fin s ↦ 1 ≤ (cellSet x y).card), cellCost x y)
          hcostCol with ⟨pAll, hpAll, hcostAll⟩
      refine ⟨pAll, hpAll, ?_⟩
      let allCells : Finset (Fin r × Fin s) :=
        (Finset.univ : Finset (Fin r × Fin s)).filter fun xy ↦ 1 ≤ (cellSet xy.1 xy.2).card
      let tallCells : Finset (Fin r × Fin s) :=
        allCells.filter fun xy ↦ (40 : ℝ) / m < G.rows.width xy.2
      let regCells : Finset (Fin r × Fin s) :=
        allCells.filter fun xy ↦ ¬ (40 : ℝ) / m < G.rows.width xy.2
      have hdouble_eq :
          (∑ x ∈ Finset.univ.filter (fun x : Fin r ↦ 1 ≤ len x),
            ∑ y ∈ Finset.univ.filter (fun y : Fin s ↦ 1 ≤ (cellSet x y).card), cellCost x y) =
          ∑ xy ∈ allCells, cellCost xy.1 xy.2 := by
        simp only [allCells, Finset.sum_filter]; rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        split_ifs with hlen_x
        · rfl
        · symm; refine Finset.sum_eq_zero fun y _ ↦ ?_
          split_ifs with hcell_y
          · dsimp only at hcell_y
            have hle_len : (cellSet x y).card ≤ len x :=
              Finset.card_le_card (Finset.filter_subset _ _)
            omega
          · rfl
      have hsplit_cells :
          ∑ xy ∈ allCells, cellCost xy.1 xy.2 =
            (∑ xy ∈ tallCells, ((cellSet xy.1 xy.2).card : ℝ) * G.rows.width xy.2) +
            ∑ xy ∈ regCells, ((40 : ℝ) / m) * (kServerTwwCoeff t * ((d ^ t : ℕ) : ℝ) *
              ((cellSet xy.1 xy.2).card : ℝ) ^ ((1 : ℝ) / ((t + 1 : ℕ) : ℝ))) := by
        rw [← Finset.sum_filter_add_sum_filter_not allCells
          (fun xy : Fin r × Fin s ↦ (40 : ℝ) / m < G.rows.width xy.2)]
        congr 1
        · exact Finset.sum_congr rfl fun xy hxy ↦ by
            have ht := (Finset.mem_filter.mp hxy).2; simp [cellCost, ht]
        · exact Finset.sum_congr rfl fun xy hxy ↦ by
            have ht := (Finset.mem_filter.mp hxy).2; simp [cellCost, ht]
      have htall_bound :
          (∑ xy ∈ tallCells, ((cellSet xy.1 xy.2).card : ℝ) * G.rows.width xy.2) ≤ (d : ℝ) := by
        have hrew :
            (∑ xy ∈ tallCells, ((cellSet xy.1 xy.2).card : ℝ) * G.rows.width xy.2) =
            ∑ y ∈ Finset.univ.filter (fun y : Fin s ↦ (40 : ℝ) / m < G.rows.width y),
              G.rows.width y * ∑ x : Fin r, ((cellSet x y).card : ℝ) := by
          simp only [tallCells, allCells, Finset.sum_filter]
          rw [Fintype.sum_prod_type, Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          by_cases htall : (40 : ℝ) / m < G.rows.width y
          · simp only [htall, ↓reduceIte, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            by_cases h1 : 1 ≤ (cellSet x y).card
            · simp only [h1, ↓reduceIte]; ring
            · have hc0 : (cellSet x y).card = 0 := by omega
              simp [hc0]
          · simp [htall]
        rw [hrew]
        have hrow_sum_le :
            ∀ y ∈ Finset.univ.filter (fun y : Fin s ↦ (40 : ℝ) / m < G.rows.width y),
              (∑ x : Fin r, ((cellSet x y).card : ℝ)) ≤ (d : ℝ) := by
          intro y hy
          have ht := (Finset.mem_filter.mp hy).2
          have hdisj_y : ((Finset.univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint
              (fun x ↦ cellSet x y) := by
            intro x₁ _ x₂ _ hne
            exact Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦
              Finset.disjoint_left.mp
                (colIndices_disjoint G n (Finset.mem_univ x₁) (Finset.mem_univ x₂) hne)
                (Finset.mem_filter.mp hi₁).1 (Finset.mem_filter.mp hi₂).1
          have hcard_union : ((Finset.univ : Finset (Fin r)).biUnion (fun x ↦ cellSet x y)).card =
              ∑ x : Fin r, (cellSet x y).card := Finset.card_biUnion hdisj_y
          have hsub_P : ((Finset.univ : Finset (Fin r)).biUnion (fun x ↦ cellSet x y)).card ≤
              ((seqToPointSet X).filter fun pt ↦ G.rows.memCell y (yCoord pt)).card :=
            Finset.card_le_card_of_injOn (fun i : Fin n ↦ mkPoint2 (seqPointX i) (X i))
              (fun i hi ↦ by
                rcases Finset.mem_biUnion.mp hi with ⟨_, _, hixy⟩
                exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i),
                  by simpa [yCoord_mkPoint2] using (Finset.mem_filter.mp hixy).2⟩)
              (fun _ _ _ _ heq ↦
                (seqPointX_strictMono n).injective
                  (by simpa [xCoord_mkPoint2] using congrArg xCoord heq))
          exact_mod_cast le_trans hcard_union.symm.le (le_trans hsub_P (hrow_tall y ht))
        calc ∑ y ∈ Finset.univ.filter (fun y : Fin s ↦ (40 : ℝ) / m < G.rows.width y),
              G.rows.width y * ∑ x : Fin r, ((cellSet x y).card : ℝ)
          _ ≤ ∑ y ∈ Finset.univ.filter (fun y : Fin s ↦ (40 : ℝ) / m < G.rows.width y),
                G.rows.width y * (d : ℝ) := Finset.sum_le_sum fun y hy ↦
              mul_le_mul_of_nonneg_left (hrow_sum_le y hy) (le_of_lt (G.rows.width_pos y))
          _ ≤ ∑ y : Fin s, G.rows.width y * (d : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun y _ _ ↦
                mul_nonneg (le_of_lt (G.rows.width_pos y)) (Nat.cast_nonneg d)
          _ = (∑ y : Fin s, G.rows.width y) * (d : ℝ) := (Finset.sum_mul _ _ _).symm
          _ = (d : ℝ) := by rw [G.rows.sum_width, one_mul]
      have hreg_card_bound : (regCells.card : ℝ) ≤ 3 * (d : ℝ) * m := by
        have hall_le_sd : allCells.card ≤ s * d := by
          have hdecomp : allCells.card =
              ∑ y : Fin s, (Finset.univ.filter fun x : Fin r ↦ 1 ≤ (cellSet x y).card).card := by
            simp only [allCells, Finset.card_filter]; rw [Fintype.sum_prod_type, Finset.sum_comm]
          rw [hdecomp]
          calc ∑ y : Fin s, (Finset.univ.filter fun x : Fin r ↦ 1 ≤ (cellSet x y).card).card
            _ ≤ ∑ _y : Fin s, d := Finset.sum_le_sum fun y _ ↦ by
                refine le_trans (Finset.card_le_card ?_) (hrow_cells y)
                intro x hx
                rcases Finset.one_le_card.mp (Finset.mem_filter.mp hx).2 with ⟨i, hi⟩
                rcases Finset.mem_filter.mp hi with ⟨hi_col, hi_row⟩
                simp only [colIndices, Finset.mem_filter, Finset.mem_univ, true_and] at hi_col ⊢
                exact ⟨mkPoint2 (seqPointX i) (X i),
                  Finset.mem_image_of_mem _ (Finset.mem_univ i), hi_col, hi_row⟩
            _ = s * d := by simp [Finset.sum_const]
        have hreg_le_sd : (regCells.card : ℝ) ≤ ((s * d : ℕ) : ℝ) :=
          Nat.cast_le.mpr (le_trans (Finset.card_le_card (Finset.filter_subset _ _)) hall_le_sd)
        push_cast at hreg_le_sd; nlinarith [hs_3m, hd_real_pos]
      have hreg_sum_le : ∑ xy ∈ regCells, ((cellSet xy.1 xy.2).card : ℝ) ≤ (n : ℝ) := by
        have hdisj_all :
            ((Finset.univ : Finset (Fin r × Fin s)) : Set (Fin r × Fin s)).PairwiseDisjoint
              (fun xy ↦ cellSet xy.1 xy.2) := by
          intro xy₁ _ xy₂ _ hne
          change Disjoint (cellSet xy₁.1 xy₁.2) (cellSet xy₂.1 xy₂.2)
          rw [Finset.disjoint_left]; intro i hi₁ hi₂
          rcases Finset.mem_filter.mp hi₁ with ⟨hc₁, hr₁⟩
          rcases Finset.mem_filter.mp hi₂ with ⟨hc₂, hr₂⟩
          simp only [colIndices, Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
          exact hne (Prod.ext (G.cols.unique_of_memCell hc₁ hc₂) (G.rows.unique_of_memCell hr₁ hr₂))
        have hcard_le_n : ∑ xy ∈ regCells, (cellSet xy.1 xy.2).card ≤ n :=
          calc ∑ xy ∈ regCells, (cellSet xy.1 xy.2).card
            _ ≤ ∑ xy : Fin r × Fin s, (cellSet xy.1 xy.2).card :=
                Finset.sum_le_sum_of_subset (Finset.subset_univ _)
            _ = ((Finset.univ : Finset (Fin r × Fin s)).biUnion
                  (fun xy ↦ cellSet xy.1 xy.2)).card :=
                (Finset.card_biUnion hdisj_all).symm
            _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
            _ = n := Finset.card_fin n
        exact_mod_cast hcard_le_n
      have hreg_bound :
          (∑ xy ∈ regCells, ((40 : ℝ) / m) * (kServerTwwCoeff t * ((d ^ t : ℕ) : ℝ) *
            ((cellSet xy.1 xy.2).card : ℝ) ^ ((1 : ℝ) / ((t + 1 : ℕ) : ℝ)))) ≤
          120 * kServerTwwCoeff t * ((d ^ (t + 1) : ℕ) : ℝ) * m := by
        have hb0 : 0 ≤ kServerTwwCoeff t := le_trans zero_le_one (one_le_kServerTwwCoeff t)
        rcases regCells.eq_empty_or_nonempty with hemp | hne
        · rw [hemp, Finset.sum_empty]; positivity
        · rw [← Finset.mul_sum, ← Finset.mul_sum]
          have hj := sum_rpow_le_of_card_le regCells
            (fun xy ↦ ((cellSet xy.1 xy.2).card : ℝ)) (fun _ _ ↦ Nat.cast_nonneg _)
            le_rfl (Finset.card_pos.mpr hne) (le_of_lt hn_pos) hreg_sum_le t
          calc ((40 : ℝ) / m) * (kServerTwwCoeff t * ((d ^ t : ℕ) : ℝ) *
                ∑ xy ∈ regCells, ((cellSet xy.1 xy.2).card : ℝ) ^ ((1 : ℝ) / ((t + 1 : ℕ) : ℝ)))
            _ ≤ ((40 : ℝ) / m) * (kServerTwwCoeff t * ((d ^ t : ℕ) : ℝ) *
                  ((regCells.card : ℝ) ^ ((t : ℝ) / ((t + 1 : ℕ) : ℝ)) *
                    (n : ℝ) ^ ((1 : ℝ) / ((t + 1 : ℕ) : ℝ)))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hj (by positivity))
                  (by positivity)
            _ ≤ 120 * kServerTwwCoeff t * ((d ^ (t + 1) : ℕ) : ℝ) * m :=
                nonExtraTall_algebra (Nat.one_le_of_lt hd_pos) hb0 hm_pos hn_pos rfl
                  hreg_card_bound
      have hr_trans : (r : ℝ) * ((d ^ (t + 1) : ℕ) : ℝ) ≤ 3 * ((d ^ (t + 1) : ℕ) : ℝ) * m := by
        calc (r : ℝ) * ((d ^ (t + 1) : ℕ) : ℝ)
          _ ≤ (3 * m) * ((d ^ (t + 1) : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hr_3m (by positivity)
          _ = 3 * ((d ^ (t + 1) : ℕ) : ℝ) * m := by ring
      have hd_le_dm : (d : ℝ) ≤ ((d ^ (t + 1) : ℕ) : ℝ) * m := by
        have h3 : (d : ℝ) ≤ ((d ^ (t + 1) : ℕ) : ℝ) := by
          exact_mod_cast
            (by rw [pow_succ']; exact Nat.le_mul_of_pos_right d (Nat.one_le_pow t d hd_pos))
        calc (d : ℝ)
          _ ≤ ((d ^ (t + 1) : ℕ) : ℝ) := h3
          _ = ((d ^ (t + 1) : ℕ) : ℝ) * 1 := (mul_one _).symm
          _ ≤ ((d ^ (t + 1) : ℕ) : ℝ) * m :=
              mul_le_mul_of_nonneg_left (le_trans one_le_two hm2) (by positivity)
      rw [hdouble_eq, hsplit_cells] at hcostAll
      rw [kServerTwwCoeff_succ]; linarith
    · have hsmall : (n : ℝ) ≤ ((d ^ (t + 1) : ℕ) : ℝ) * m := by
        push Not at hgrid_cond
        by_cases hm_lt : m < 2
        · rcases Nat.eq_zero_or_pos n with rfl | hn_pos_nat
          · simp only [CharP.cast_eq_zero, Nat.cast_pow]; positivity
          · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos_nat
            have hn_eq : (n : ℝ) = m ^ ((t + 2 : ℕ) : ℝ) := by
              dsimp only [m]
              rw [← Real.rpow_mul (le_of_lt hn_pos), one_div_mul_cancel (ne_of_gt ht2_pos),
                Real.rpow_one]
            have hm_pow : m ^ (t + 1) ≤ ((d ^ (t + 1) : ℕ) : ℝ) := by
              have h2d : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 2 ≤ d)
              calc m ^ (t + 1)
                _ ≤ (2 : ℝ) ^ (t + 1) := pow_le_pow_left₀ hm_nonneg (le_of_lt hm_lt) (t + 1)
                _ ≤ (d : ℝ) ^ (t + 1) := pow_le_pow_left₀ (by norm_num) h2d (t + 1)
                _ = ((d ^ (t + 1) : ℕ) : ℝ) := by push_cast; rfl
            calc (n : ℝ)
              _ = m ^ ((t + 2 : ℕ) : ℝ) := hn_eq
              _ = m ^ (t + 2) := Real.rpow_natCast m (t + 2)
              _ = m ^ (t + 1) * m := pow_succ m (t + 1)
              _ ≤ ((d ^ (t + 1) : ℕ) : ℝ) * m := mul_le_mul_of_nonneg_right hm_pow hm_nonneg
        · push Not at hm_lt
          have hmn_gt : ((seqToPointSet X).card : ℝ) / (d : ℝ) < m := hgrid_cond hm_lt
          rw [card_seqToPointSet] at hmn_gt
          have hn_le_dm : (n : ℝ) ≤ (d : ℝ) * m := le_of_lt ((div_lt_iff₀' hd_real_pos).mp hmn_gt)
          have hd_le_pow : (d : ℝ) ≤ ((d ^ (t + 1) : ℕ) : ℝ) := by
            exact_mod_cast
              (by rw [pow_succ']; exact Nat.le_mul_of_pos_right d (Nat.one_le_pow t d hd_pos))
          exact le_trans hn_le_dm (mul_le_mul_of_nonneg_right hd_le_pow hm_nonneg)
      rcases exists_one_server_embed_on (D := d ^ (t + 1)) (Nat.one_le_pow (t + 1) d hd_pos)
          le_rfl zero_le_one le_rfl hX01 with ⟨p, _, hp, hcost_p⟩
      have hinit0 : (fun r : Fin (d ^ (t + 1)) ↦ if r.val = 0 then (0 : ℝ) else 0) =
          fun _ ↦ 0 := by ext r; simp
      rw [hinit0] at hp
      rw [sub_zero, mul_one] at hcost_p
      refine ⟨p, hp, ?_⟩
      have hb_ge1 : 1 ≤ kServerTwwCoeff (t + 1) := one_le_kServerTwwCoeff (t + 1)
      have hdm_nonneg : 0 ≤ ((d ^ (t + 1) : ℕ) : ℝ) * m := by positivity
      calc kServerScheduleCost (d ^ (t + 1)) n p
        _ ≤ (n : ℝ) := hcost_p
        _ ≤ ((d ^ (t + 1) : ℕ) : ℝ) * m := hsmall
        _ = 1 * (((d ^ (t + 1) : ℕ) : ℝ) * m) := (one_mul _).symm
        _ ≤ kServerTwwCoeff (t + 1) * (((d ^ (t + 1) : ℕ) : ℝ) * m) :=
            mul_le_mul_of_nonneg_right hb_ge1 hdm_nonneg
        _ = kServerTwwCoeff (t + 1) * ((d ^ (t + 1) : ℕ) : ℝ) *
              (n : ℝ) ^ ((1 : ℝ) / ((t + 1 + 1 : ℕ) : ℝ)) := by
            dsimp only [m]; ring

/-- Offline `(d ^ t)`-server cost upper bound for `π`-avoiding sequences in general position. -/
theorem kServerOpt_le_of_avoidsPattern_pow {k_pat : ℕ} (hk : 2 ≤ k_pat)
    (π : Equiv.Perm (Fin k_pat)) (t n : ℕ) {X : Fin n → ℝ}
    (hX_gp : InGeneralPositionSeq X)
    (hX01 : ∀ i : Fin n, X i ∈ Set.Icc (0 : ℝ) 1)
    (hav : SeqAvoidsPattern X π) :
    let d := Nat.ceil (5 * π.furediHajnalLimit)
    kServerOpt (d ^ t) n X ≤
      kServerTwwCoeff t * ((d ^ t : ℕ) : ℝ) * (n : ℝ) ^ ((1 : ℝ) / ((t + 1 : ℕ) : ℝ)) := by
  intro d
  rcases exists_kServerSchedule_pow_of_avoidsPattern hk π t n hX_gp hX01 hav with ⟨p, hp, hcost⟩
  exact le_trans (kServerOpt_le (validKServerSchedule_of_on_unit hp)) hcost

/-- **Theorem 2 / Theorem `p:k-server-tww`**: For any non-trivial permutation `π` (`2 ≤ k_pat`),
`d = ⌈5 c_π⌉`, `1 ≤ k`, `t = ⌊log k / log d⌋`, and any `π`-avoiding request sequence
`X : Fin n → ℝ` in `[0, 1]^n` in general position,
`OPT_k(X) ≤ 2 * k ^ (1 + log 120 / log d) * n ^ (1 / (t + 1))`. -/
theorem kServerOpt_le_of_avoidsPattern {k n k_pat : ℕ} (hk1 : 1 ≤ k) (hk_pat : 2 ≤ k_pat)
    (π : Equiv.Perm (Fin k_pat)) {X : Fin n → ℝ}
    (hX_gp : InGeneralPositionSeq X)
    (hX01 : ∀ i : Fin n, X i ∈ Set.Icc (0 : ℝ) 1)
    (hav : SeqAvoidsPattern X π) :
    let d := Nat.ceil (5 * π.furediHajnalLimit)
    let t := Nat.floor (Real.log (k : ℝ) / Real.log (d : ℝ))
    kServerOpt k n X ≤
      2 * (k : ℝ) ^ (1 + Real.log 120 / Real.log (d : ℝ)) *
        (n : ℝ) ^ ((1 : ℝ) / ((t + 1 : ℕ) : ℝ)) := by
  intro d t
  have hfh_ge1 : 1 ≤ π.furediHajnalLimit := π.one_le_furediHajnalLimit hk_pat
  have hd_ge5 : 5 ≤ d := by
    have h5 : (5 : ℝ) ≤ (d : ℝ) := le_trans (by linarith) (Nat.le_ceil _)
    exact_mod_cast h5
  have hd_gt1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
  have hlogd_pos : 0 < Real.log (d : ℝ) := Real.log_pos hd_gt1
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have ht_le : (t : ℝ) ≤ Real.log (k : ℝ) / Real.log (d : ℝ) :=
    Nat.floor_le (div_nonneg (Real.log_nonneg hk_ge1) (le_of_lt hlogd_pos))
  have ht_mul_logd : (t : ℝ) * Real.log (d : ℝ) ≤ Real.log (k : ℝ) :=
    (le_div_iff₀ hlogd_pos).mp ht_le
  have hdt_real_le : ((d ^ t : ℕ) : ℝ) ≤ (k : ℝ) := by
    calc ((d ^ t : ℕ) : ℝ)
      _ = (d : ℝ) ^ (t : ℝ) := by rw [Real.rpow_natCast]; push_cast; rfl
      _ = Real.exp ((t : ℝ) * Real.log (d : ℝ)) := by
          rw [Real.rpow_def_of_pos (by linarith : (0 : ℝ) < (d : ℝ)), mul_comm]
      _ ≤ Real.exp (Real.log (k : ℝ)) := Real.exp_le_exp.mpr ht_mul_logd
      _ = (k : ℝ) := Real.exp_log hk_pos
  have hdt_le_k : d ^ t ≤ k := by exact_mod_cast hdt_real_le
  have hdt_ge1 : 1 ≤ d ^ t := Nat.one_le_pow t d (by omega)
  have hbt_le : kServerTwwCoeff t ≤ 2 * (k : ℝ) ^ (Real.log 120 / Real.log (d : ℝ)) := by
    have hexp_le :
        (t : ℝ) * Real.log 120 ≤ Real.log (k : ℝ) * (Real.log 120 / Real.log (d : ℝ)) := by
      calc (t : ℝ) * Real.log 120
        _ ≤ (Real.log (k : ℝ) / Real.log (d : ℝ)) * Real.log 120 :=
            mul_le_mul_of_nonneg_right ht_le (le_of_lt (Real.log_pos (by norm_num)))
        _ = Real.log (k : ℝ) * (Real.log 120 / Real.log (d : ℝ)) := by ring
    have hpow_le : (120 : ℝ) ^ t ≤ (k : ℝ) ^ (Real.log 120 / Real.log (d : ℝ)) := by
      calc (120 : ℝ) ^ t
        _ = (120 : ℝ) ^ (t : ℝ) := (Real.rpow_natCast 120 t).symm
        _ = Real.exp ((t : ℝ) * Real.log 120) := by
            rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 120), mul_comm]
        _ ≤ Real.exp (Real.log (k : ℝ) * (Real.log 120 / Real.log (d : ℝ))) :=
            Real.exp_le_exp.mpr hexp_le
        _ = (k : ℝ) ^ (Real.log 120 / Real.log (d : ℝ)) := (Real.rpow_def_of_pos hk_pos _).symm
    exact le_trans (kServerTwwCoeff_le_pow t) (by linarith)
  have hcoeff_prod : kServerTwwCoeff t * ((d ^ t : ℕ) : ℝ) ≤
      2 * (k : ℝ) ^ (1 + Real.log 120 / Real.log (d : ℝ)) := by
    calc kServerTwwCoeff t * ((d ^ t : ℕ) : ℝ)
      _ ≤ (2 * (k : ℝ) ^ (Real.log 120 / Real.log (d : ℝ))) * (k : ℝ) :=
          mul_le_mul hbt_le hdt_real_le (Nat.cast_nonneg _) (by positivity)
      _ = 2 * ((k : ℝ) ^ (1 : ℝ) * (k : ℝ) ^ (Real.log 120 / Real.log (d : ℝ))) := by
          rw [Real.rpow_one]; ring
      _ = 2 * (k : ℝ) ^ (1 + Real.log 120 / Real.log (d : ℝ)) := by
          rw [← Real.rpow_add hk_pos 1 _]
  calc kServerOpt k n X
    _ ≤ kServerOpt (d ^ t) n X := kServerOpt_le_of_le_servers hdt_ge1 hdt_le_k hX01
    _ ≤ kServerTwwCoeff t * ((d ^ t : ℕ) : ℝ) *
          (n : ℝ) ^ ((1 : ℝ) / ((t + 1 : ℕ) : ℝ)) :=
        kServerOpt_le_of_avoidsPattern_pow hk_pat π t n hX_gp hX01 hav
    _ ≤ 2 * (k : ℝ) ^ (1 + Real.log 120 / Real.log (d : ℝ)) *
          (n : ℝ) ^ ((1 : ℝ) / ((t + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right hcoeff_prod (Real.rpow_nonneg (Nat.cast_nonneg n) _)

end Papers.arxiv_2310_04236
