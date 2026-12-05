module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Lyu, Avishay Tal, Hongxun Wu, Junzhao
   Yang, "Tight Time-Space Lower Bounds for Constant-Pass Learning", arXiv:2310.08070,
   https://arxiv.org/abs/2310.08070. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_08070.TwoPassStops
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tight Time-Space Lower Bound for Two-Pass Learning (`arXiv:2310.08070`)

This module completes Section 4.2 (`setup.tex`, Theorem 5) and Section 4.5
(`two-pass-analysis.tex`), together with the concrete two-pass parity learning lower bound
(`intro.tex`, Theorem 1) of Lyu–Tal–Wu–Yang (`arXiv:2310.08070`).

## Main results

- `theo_two_pass_main_result`: two-pass learning lower bound for any `(k_ext, ℓ_ext, r_ext)`-
  `L₂`-extractor (`setup.tex`, Theorem 5 / `theo:two-pass-main-result`).
- `theo_two_pass_successProb`: success-probability upper bound corollary.
- `theo_two_pass_parity_lower_bound`: tight `Ω(n²)`-memory or `2^Ω(n)`-sample lower bound for
  two-pass `n`-bit parity learning (`intro.tex`, Theorem 1).
- `two_pass_main_result_nonvacuous`: unconditional non-degenerate witness showing all hypotheses
  of `theo_two_pass_main_result` hold simultaneously on a concrete parity learning instance.
-/

namespace Papers.arxiv_2310_08070

public section

/-! ### Stopping-Rule Bounds 4–6 (`two-pass-analysis.tex`) -/

/-- Bound 4 (`two-pass-analysis.tex:90-96`): Stopping due to a significant value in pass 2 (at a
non-significant pass-1 vertex `v'`) has probability at most `(17 / 64) · 2^(-(2/3) ℓ)`. -/
private theorem twoPass_stopSigVal2_le {T : ℕ} {V A X : Type*}
    [Fintype V] [Fintype A] [Fintype X] [Nonempty A] [Nonempty X]
    (B : LearningBP 2 T V A X) (M : A → X → ℤˣ)
    {k_ext ell_ext r_ext ell r_len : ℝ}
    (hM : IsL2Extractor M k_ext ell_ext r_ext)
    (hr_ge1 : 1 ≤ r_len) (hr_rext : 2 * r_len ≤ r_ext) (hr_ell : 3 * r_len + 12 ≤ ell)
    (hell_ext : 100 * ell + 4 ≤ ell_ext) (hk_ext : 8 * ell ≤ k_ext)
    (hcardV : (Fintype.card V : ℝ) ≤ (2 : ℝ) ^ ((1 / 32 : ℝ) * k_ext * ell))
    (hT : (T : ℝ) ≤ (2 : ℝ) ^ r_len) :
    let chCap := Nat.floor ell
    let cbCap := Nat.floor (15 * ell)
    unifProb (fun p : X × (Fin T → A) =>
      ∃ i : Fin (T + 1), ∃ v₁ : V, ∃ u : TwoPassVert V chCap cbCap,
        twoPassFullReach2 B M k_ext r_ext ell (17 * ell) (50 * ell) chCap cbCap v₁
          i.val (Nat.le_of_lt_succ i.isLt) u p ∧
        l2Norm (condDistX (twoPassReach1 B M r_ext ell (50 * ell)
          i.val (Nat.le_of_lt_succ i.isLt) u.v1Cur)) < (2 : ℝ) ^ ell * (Fintype.card X : ℝ)⁻¹ ∧
        l2Norm (condDistX (twoPassReach2 B M k_ext r_ext ell (17 * ell) (50 * ell) chCap cbCap v₁
          i.val (Nat.le_of_lt_succ i.isLt) u)) < (2 : ℝ) ^ (17 * ell) * (Fintype.card X : ℝ)⁻¹ ∧
        (2 : ℝ) ^ (50 * ell) * (Fintype.card X : ℝ)⁻¹ ≤
          condDistX (twoPassReach2 B M k_ext r_ext ell (17 * ell) (50 * ell) chCap cbCap v₁
            i.val (Nat.le_of_lt_succ i.isLt) u) p.1) ≤
      (17 / 64 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ) * ell) := by
  classical
  dsimp only
  set chCap : ℕ := Nat.floor ell
  set cbCap : ℕ := Nat.floor (15 * ell)
  have hell_ge15 : 15 ≤ ell := by linarith
  have hwidth_tr : (Fintype.card V : ℝ) ≤ (2 : ℝ) ^ ((1 / 2 : ℝ) * k_ext * ell) :=
    hcardV.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith))
  have hk_tr : max (4 * ell + r_len + 2) (max (12 * r_len + 4) 16) ≤ k_ext :=
    max_le (by linarith) (max_le (by linarith) (by linarith))
  -- Layer `0` contributes `0` because `condDistX (reach2 v₁ 0 u)` is uniform.
  have hlayer0 : ∀ v₁ : V, ∀ u : TwoPassVert V chCap cbCap,
      ∀ p : X × (Fin T → A),
        ¬ (twoPassFullReach2 B M k_ext r_ext ell (17 * ell) (50 * ell) chCap cbCap v₁ 0
            (Nat.zero_le T) u p ∧
          (2 : ℝ) ^ (50 * ell) * (Fintype.card X : ℝ)⁻¹ ≤
            condDistX (twoPassReach2 B M k_ext r_ext ell (17 * ell) (50 * ell) chCap cbCap v₁ 0
              (Nat.zero_le T) u) p.1) := by
    intro v₁ u p ⟨hfr, hge⟩
    have hr2 : twoPassReach2 B M k_ext r_ext ell (17 * ell) (50 * ell) chCap cbCap v₁ 0
        (Nat.zero_le T) u p := ((twoPassFullReach2_iff ..).mp hfr).2
    rw [twoPassReach2_zero] at hr2
    subst hr2
    have hdist : condDistX (twoPassReach2 B M k_ext r_ext ell (17 * ell) (50 * ell) chCap cbCap v₁
        0 (Nat.zero_le T) ⟨B.start, v₁, ⟨0, Nat.zero_lt_succ _⟩, ⟨0, Nat.zero_lt_succ _⟩⟩) p.1 =
        (Fintype.card X : ℝ)⁻¹ := by
      have hc : condDistX (twoPassReach2 B M k_ext r_ext ell (17 * ell) (50 * ell) chCap cbCap v₁
          0 (Nat.zero_le T) ⟨B.start, v₁, ⟨0, Nat.zero_lt_succ _⟩, ⟨0, Nat.zero_lt_succ _⟩⟩) =
          condDistX (fun _ : X × (Fin T → A) => True) :=
        condDistX_congr fun q => by rw [twoPassReach2_zero]; simp
      rw [hc]
      exact condDistX_true p.1
    rw [hdist] at hge
    have hgt1 : (1 : ℝ) < (2 : ℝ) ^ (50 * ell) :=
      Real.one_lt_rpow (by norm_num) (by linarith)
    have hXpos : (0 : ℝ) < (Fintype.card X : ℝ)⁻¹ :=
      inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
    nlinarith
  let svAt : Fin (T + 1) → X × (Fin T → A) → Prop := fun i p =>
    ∃ v₁ : V, ∃ u : TwoPassVert V chCap cbCap,
      twoPassFullReach2 B M k_ext r_ext ell (17 * ell) (50 * ell) chCap cbCap v₁
        i.val (Nat.le_of_lt_succ i.isLt) u p ∧
      l2Norm (condDistX (twoPassReach1 B M r_ext ell (50 * ell)
        i.val (Nat.le_of_lt_succ i.isLt) u.v1Cur)) < (2 : ℝ) ^ ell * (Fintype.card X : ℝ)⁻¹ ∧
      l2Norm (condDistX (twoPassReach2 B M k_ext r_ext ell (17 * ell) (50 * ell) chCap cbCap v₁
        i.val (Nat.le_of_lt_succ i.isLt) u)) < (2 : ℝ) ^ (17 * ell) * (Fintype.card X : ℝ)⁻¹ ∧
      (2 : ℝ) ^ (50 * ell) * (Fintype.card X : ℝ)⁻¹ ≤
        condDistX (twoPassReach2 B M k_ext r_ext ell (17 * ell) (50 * ell) chCap cbCap v₁
          i.val (Nat.le_of_lt_succ i.isLt) u) p.1
  -- Each layer `i.succ` (`i : Fin T`) is bounded via the Transfer Lemma.
  have hlayer_succ : ∀ i : Fin T,
      unifProb (svAt i.succ) ≤ (2 : ℝ) ^ (-4 * ell + 4) + (2 : ℝ) ^ (-ell + 2) := by
    intro i
    let hi : i.succ.val ≤ T := Nat.le_of_lt_succ i.succ.isLt
    let E : V → X → TwoPassVert V chCap cbCap → Prop := fun v₁ x u =>
      l2Norm (condDistX (twoPassReach2 B M k_ext r_ext ell (17 * ell) (50 * ell) chCap cbCap v₁
        i.succ.val hi u)) < (2 : ℝ) ^ (17 * ell) * (Fintype.card X : ℝ)⁻¹ ∧
      (2 : ℝ) ^ (50 * ell) * (Fintype.card X : ℝ)⁻¹ ≤
        condDistX (twoPassReach2 B M k_ext r_ext ell (17 * ell) (50 * ell) chCap cbCap v₁
          i.succ.val hi u) x
    have hper_v' : ∀ v' : V,
        l2Norm (condDistX (twoPassReach1 B M r_ext ell (50 * ell) i.succ.val hi v')) <
          (2 : ℝ) ^ ell * (Fintype.card X : ℝ)⁻¹ →
        ∑ v₁ : V, ∑ u ∈ (Finset.univ : Finset (TwoPassVert V chCap cbCap)).filter
            (fun u => u.v1Cur = v'),
          unifProb (fun p =>
            twoPassFullReach2 B M k_ext r_ext ell (17 * ell) (50 * ell) chCap cbCap v₁
              i.succ.val hi u p ∧ E v₁ p.1 u) ≤
          unifProb (twoPassReach1 B M r_ext ell (50 * ell) i.succ.val hi v') *
            ((2 : ℝ) ^ (-4 * ell + 4) + (2 : ℝ) ^ (-ell + 2)) := by
      intro v' hns
      have hassum : ∀ v₁ : V,
          ∑ u ∈ (Finset.univ : Finset (TwoPassVert V chCap cbCap)).filter (fun u => u.v1Cur = v'),
            unifProb (fun p =>
              twoPassReach2 B M k_ext r_ext ell (17 * ell) (50 * ell) chCap cbCap v₁
                i.succ.val hi u p ∧ E v₁ p.1 u) ≤
            unifProb (twoPassReach1 B M r_ext ell (50 * ell) i.succ.val hi v') *
              (2 : ℝ) ^ (-(16 * ell)) := by
        intro v₁
        have hper_u : ∀ u ∈ (Finset.univ : Finset (TwoPassVert V chCap cbCap)).filter
              (fun u => u.v1Cur = v'),
            unifProb (fun p =>
              twoPassReach2 B M k_ext r_ext ell (17 * ell) (50 * ell) chCap cbCap v₁
                i.succ.val hi u p ∧ E v₁ p.1 u) ≤
              unifProb (twoPassReach2 B M k_ext r_ext ell (17 * ell) (50 * ell) chCap cbCap v₁
                i.succ.val hi u) * (2 : ℝ) ^ (-(16 * ell)) := by
          intro u _
          set R2 := twoPassReach2 B M k_ext r_ext ell (17 * ell) (50 * ell) chCap cbCap v₁
            i.succ.val hi u
          by_cases hl2 : l2Norm (condDistX R2) < (2 : ℝ) ^ (17 * ell) * (Fintype.card X : ℝ)⁻¹
          · have hc : unifProb (fun p => R2 p ∧ E v₁ p.1 u) =
                unifProb (fun p => R2 p ∧
                  (2 : ℝ) ^ (50 * ell) * (Fintype.card X : ℝ)⁻¹ ≤ condDistX R2 p.1) :=
              unifProb_congr fun _ => by dsimp only [E]; simp only [R2, hl2, true_and]
            rw [hc, unifProb_and_of_X_pred_massOf R2
              (fun x => (2 : ℝ) ^ (50 * ell) * (Fintype.card X : ℝ)⁻¹ ≤ condDistX R2 x)]
            refine mul_le_mul_of_nonneg_left ?_ (unifProb_nonneg _)
            have h1 := claim_v1_sig_value_stop (X := X) (j := 1) (ell_s := 17 * ell)
              (ell_sigv := 50 * ell) le_rfl (condDistX_nonneg _) (fun t => Fin.elim0 t)
              (fun t => Fin.elim0 t) (le_of_lt hl2) (fun t => Fin.elim0 t)
            have h1' : massOf (fun x : X =>
                (2 : ℝ) ^ (50 * ell) * (Fintype.card X : ℝ)⁻¹ ≤ condDistX R2 x ∨
                ∃ t : Fin (1 - 1),
                  (2 : ℝ) ^ (50 * ell) * (Fintype.card X : ℝ)⁻¹ ≤ (Fin.elim0 t : X → ℝ) x)
                (condDistX R2) ≤ (2 : ℝ) ^ (-(16 * ell)) := by
              have he : 2 * (17 * ell) - 50 * ell = -(16 * ell) := by ring
              simpa only [Nat.cast_one, one_mul, he] using h1
            exact (massOf_mono (fun _ h => Or.inl h) (condDistX_nonneg _)).trans h1'
          · have h0 : unifProb (fun p => R2 p ∧ E v₁ p.1 u) = 0 := by
              rw [unifProb_eq_zero_iff]; intro _ h; exact hl2 h.2.1
            rw [h0]; exact mul_nonneg (unifProb_nonneg _) (Real.rpow_nonneg (by norm_num) _)
        have hsum_u : ∑ u ∈ (Finset.univ : Finset (TwoPassVert V chCap cbCap)).filter
              (fun u => u.v1Cur = v'),
            unifProb (twoPassReach2 B M k_ext r_ext ell (17 * ell) (50 * ell) chCap cbCap v₁
              i.succ.val hi u) ≤
            unifProb (twoPassReach1 B M r_ext ell (50 * ell) i.succ.val hi v') := by
          rw [← unifProb_sum_disjoint]
          · refine unifProb_mono fun p ⟨u, hu, hru⟩ => ?_
            have huv : u.v1Cur = v' := (Finset.mem_filter.mp hu).2
            rw [← huv]
            exact twoPassReach2_implies_reach1 B M k_ext r_ext ell (17 * ell) (50 * ell)
              chCap cbCap v₁ i.succ.val hi u p hru
          · intro u₁ _ u₂ _ hne p ⟨h1, h2⟩
            exact hne (twoPassReach2_disjoint B M k_ext r_ext ell (17 * ell) (50 * ell)
              chCap cbCap v₁ i.succ.val hi u₁ u₂ p h1 h2)
        calc _ ≤ ∑ u ∈ (Finset.univ : Finset (TwoPassVert V chCap cbCap)).filter
                (fun u => u.v1Cur = v'),
              unifProb (twoPassReach2 B M k_ext r_ext ell (17 * ell) (50 * ell) chCap cbCap v₁
                i.succ.val hi u) * (2 : ℝ) ^ (-(16 * ell)) := Finset.sum_le_sum hper_u
          _ = (∑ u ∈ (Finset.univ : Finset (TwoPassVert V chCap cbCap)).filter
                (fun u => u.v1Cur = v'),
              unifProb (twoPassReach2 B M k_ext r_ext ell (17 * ell) (50 * ell) chCap cbCap v₁
                i.succ.val hi u)) * (2 : ℝ) ^ (-(16 * ell)) := (Finset.sum_mul _ _ _).symm
          _ ≤ unifProb (twoPassReach1 B M r_ext ell (50 * ell) i.succ.val hi v') *
                (2 : ℝ) ^ (-(16 * ell)) :=
              mul_le_mul_of_nonneg_right hsum_u (Real.rpow_nonneg (by norm_num) _)
      have htr := lemma_two_pass_transfer hi B M (k_ext := k_ext) (ell_ext := ell_ext)
        (r_ext := r_ext) (ell_s1 := ell) (ell_s2 := 17 * ell) (ell_sigv := 50 * ell)
        (r_len := r_len) (k := 16 * ell) (chCap := chCap) (cbCap := cbCap) hM (by linarith)
        (by linarith) hr_rext (by linarith) hk_tr hwidth_tr hT v' (le_of_lt hns) E hassum
      have hexp : -(16 * ell) + 12 * ell + 4 = -4 * ell + 4 := by ring
      simpa only [hexp] using htr
    let NS := (Finset.univ : Finset V).filter (fun v' =>
      l2Norm (condDistX (twoPassReach1 B M r_ext ell (50 * ell) i.succ.val hi v')) <
        (2 : ℝ) ^ ell * (Fintype.card X : ℝ)⁻¹)
    have hsum_R1 : ∑ v' ∈ NS, unifProb (twoPassReach1 B M r_ext ell (50 * ell) i.succ.val hi v') ≤
        1 := by
      rw [← unifProb_sum_disjoint NS _
        (fun u₁ _ u₂ _ hne p ⟨h1, h2⟩ =>
          hne (twoPassReach1_disjoint B M r_ext ell (50 * ell) i.succ.val hi u₁ u₂ p h1 h2))]
      exact unifProb_le_one _
    calc unifProb (svAt i.succ)
        ≤ unifProb (fun p => ∃ v' ∈ NS, ∃ v₁ ∈ (Finset.univ : Finset V),
            ∃ u ∈ (Finset.univ : Finset (TwoPassVert V chCap cbCap)).filter (fun u => u.v1Cur = v'),
              twoPassFullReach2 B M k_ext r_ext ell (17 * ell) (50 * ell) chCap cbCap v₁
                i.succ.val hi u p ∧ E v₁ p.1 u) :=
          unifProb_mono fun p ⟨v₁, u, hfr, hns, hl2, hval⟩ =>
            ⟨u.v1Cur, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hns⟩, v₁, Finset.mem_univ _,
              u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, hfr, hl2, hval⟩
      _ ≤ ∑ v' ∈ NS, ∑ v₁ : V,
            ∑ u ∈ (Finset.univ : Finset (TwoPassVert V chCap cbCap)).filter (fun u => u.v1Cur = v'),
              unifProb (fun p =>
                twoPassFullReach2 B M k_ext r_ext ell (17 * ell) (50 * ell) chCap cbCap v₁
                  i.succ.val hi u p ∧ E v₁ p.1 u) := by
          refine (unifProb_exists_le NS _).trans (Finset.sum_le_sum fun v' _ => ?_)
          exact (unifProb_exists_le Finset.univ _).trans
            (Finset.sum_le_sum fun v₁ _ => unifProb_exists_le _ _)
      _ ≤ ∑ v' ∈ NS, unifProb (twoPassReach1 B M r_ext ell (50 * ell) i.succ.val hi v') *
            ((2 : ℝ) ^ (-4 * ell + 4) + (2 : ℝ) ^ (-ell + 2)) :=
          Finset.sum_le_sum fun v' hv' => hper_v' v' (Finset.mem_filter.mp hv').2
      _ = (∑ v' ∈ NS, unifProb (twoPassReach1 B M r_ext ell (50 * ell) i.succ.val hi v')) *
            ((2 : ℝ) ^ (-4 * ell + 4) + (2 : ℝ) ^ (-ell + 2)) := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * ((2 : ℝ) ^ (-4 * ell + 4) + (2 : ℝ) ^ (-ell + 2)) :=
          mul_le_mul_of_nonneg_right hsum_R1 (by positivity)
      _ = (2 : ℝ) ^ (-4 * ell + 4) + (2 : ℝ) ^ (-ell + 2) := one_mul _
  have hdrop0 : unifProb (fun p => ∃ i : Fin (T + 1), svAt i p) ≤
      ∑ _i : Fin T, ((2 : ℝ) ^ (-4 * ell + 4) + (2 : ℝ) ^ (-ell + 2)) := by
    have hcov : unifProb (fun p => ∃ i : Fin (T + 1), svAt i p) ≤
        unifProb (fun p => ∃ i ∈ (Finset.univ : Finset (Fin T)), svAt i.succ p) := by
      refine unifProb_mono fun p ⟨i, hi⟩ => ?_
      refine Fin.cases ?_ (fun j hj => ⟨j, Finset.mem_univ _, hj⟩) i hi
      rintro ⟨v₁, u, hfr0, _, _, hval0⟩
      exact False.elim (hlayer0 v₁ u p ⟨hfr0, hval0⟩)
    exact hcov.trans ((unifProb_exists_le Finset.univ _).trans
      (Finset.sum_le_sum fun i _ => hlayer_succ i))
  calc unifProb (fun p => ∃ i : Fin (T + 1), svAt i p)
      ≤ (T : ℝ) * ((2 : ℝ) ^ (-4 * ell + 4) + (2 : ℝ) ^ (-ell + 2)) := by
        simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hdrop0
    _ ≤ (2 : ℝ) ^ r_len * ((2 : ℝ) ^ (-4 * ell + 4) + (2 : ℝ) ^ (-ell + 2)) :=
        mul_le_mul_of_nonneg_right hT (by positivity)
    _ = (2 : ℝ) ^ (r_len - 4 * ell + 4) + (2 : ℝ) ^ (r_len - ell + 2) := by
        rw [mul_add, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
        congr 2 <;> ring
    _ ≤ (2 : ℝ) ^ (-(2 / 3 : ℝ) * ell - 6) + (2 : ℝ) ^ (-(2 / 3 : ℝ) * ell - 2) :=
        add_le_add (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
    _ = (17 / 64 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ) * ell) := by
        rw [Real.rpow_sub (by norm_num), Real.rpow_sub (by norm_num)]; norm_num; ring

/-- Bound 5 (`two-pass-analysis.tex:97-115`): Stopping due to bias-counter (`cb`) overflow in pass
2 (arriving at a non-significant pass-1 vertex `v'`) has probability at most
`(17 / 64) · 2^(-(2/3) ℓ)`. -/
private theorem twoPass_stopCbOv_le {T : ℕ} {V A X : Type*}
    [Fintype V] [Fintype A] [Fintype X] [Nonempty A] [Nonempty X]
    (B : LearningBP 2 T V A X) (M : A → X → ℤˣ)
    {k_ext ell_ext r_ext ell r_len : ℝ}
    (hM : IsL2Extractor M k_ext ell_ext r_ext)
    (hr_ge1 : 1 ≤ r_len) (hr_rext : 2 * r_len ≤ r_ext) (hr_ell : 3 * r_len + 12 ≤ ell)
    (hell_ext : 100 * ell + 4 ≤ ell_ext) (hk_ext : 8 * ell ≤ k_ext)
    (hcardV : (Fintype.card V : ℝ) ≤ (2 : ℝ) ^ ((1 / 32 : ℝ) * k_ext * ell))
    (hT : (T : ℝ) ≤ (2 : ℝ) ^ r_len) :
    let chCap := Nat.floor ell
    let cbCap := Nat.floor (15 * ell)
    let η₁ := (9 / 8 : ℝ) * (2 : ℝ) ^ (-2 * r_len)
    have hη₁ : (2 : ℝ) ^ (-r_ext) + (2 : ℝ) ^ (2 * ell - 50 * ell) ≤ η₁ := by
      have h1 : (2 : ℝ) ^ (-r_ext) ≤ (2 : ℝ) ^ (-2 * r_len) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h2 : (2 : ℝ) ^ (2 * ell - 50 * ell) ≤ (1 / 8 : ℝ) * (2 : ℝ) ^ (-2 * r_len) := by
        calc (2 : ℝ) ^ (2 * ell - 50 * ell)
            ≤ (2 : ℝ) ^ (-2 * r_len - 3) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = (1 / 8 : ℝ) * (2 : ℝ) ^ (-2 * r_len) := by
              rw [Real.rpow_sub (by norm_num)]; norm_num; ring
      dsimp only [η₁]; linarith
    have hchCap : (chCap : ℝ) ≤ ell := Nat.floor_le (by linarith)
    unifProb (fun p : X × (Fin T → A) =>
      ∃ i : Fin T, ∃ v' : V, ∃ v₁ : V,
        l2Norm (condDistX (twoPassReach1 B M r_ext ell (50 * ell)
          i.succ.val (Nat.le_of_lt_succ i.succ.isLt) v')) <
          (2 : ℝ) ^ ell * (Fintype.card X : ℝ)⁻¹ ∧
        twoPassReach1 B M r_ext ell (50 * ell) T le_rfl v₁ p ∧
        (twoPassCoupledPasses B M (k_ext := k_ext) (ell_s2 := 17 * ell) (ell_bias := 15 * ell)
          hη₁ chCap cbCap hchCap v₁).biasOverflowAt i v' p) ≤
      (17 / 64 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ) * ell) := by
  classical
  intro chCap cbCap η₁ hη₁ hchCap
  have hell_ge15 : 15 ≤ ell := by linarith
  have hwidth_tr : (Fintype.card V : ℝ) ≤ (2 : ℝ) ^ ((1 / 2 : ℝ) * k_ext * ell) :=
    hcardV.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith))
  have hk_tr : max (4 * ell + r_len + 2) (max (12 * r_len + 4) 16) ≤ k_ext :=
    max_le (by linarith) (max_le (by linarith) (by linarith))
  rcases two_pass_pot_growth_bound hr_ge1 hT hr_rext le_rfl with ⟨hη_lt, hRT_le16⟩
  set R : ℝ := ((1 / 2 : ℝ) + (2 : ℝ) ^ (-r_ext)) / ((1 / 2 : ℝ) - η₁)
  have hR_ge1 : 1 ≤ R := by
    dsimp only [R]
    rw [one_le_div (sub_pos.mpr hη_lt)]
    have h1 : (0 : ℝ) ≤ η₁ := by positivity
    have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (-r_ext) := Real.rpow_nonneg (by norm_num) _
    dsimp only [η₁] at h1
    linarith
  let C : V → CoupledPasses T V (TwoPassVert V chCap cbCap) A X M r_ext η₁ ell (15 * ell) :=
    fun v₁ => twoPassCoupledPasses B M (k_ext := k_ext) (ell_s2 := 17 * ell) (ell_bias := 15 * ell)
      hη₁ chCap cbCap hchCap v₁
  let cbStep : Fin T → X × (Fin T → A) → Prop := fun i p =>
    ∃ v' : V, ∃ v₁ : V,
      l2Norm (condDistX (twoPassReach1 B M r_ext ell (50 * ell)
        i.succ.val (Nat.le_of_lt_succ i.succ.isLt) v')) <
        (2 : ℝ) ^ ell * (Fintype.card X : ℝ)⁻¹ ∧
      twoPassReach1 B M r_ext ell (50 * ell) T le_rfl v₁ p ∧
      (C v₁).biasOverflowAt i v' p
  have hstep : ∀ i : Fin T,
      unifProb (cbStep i) ≤ (2 : ℝ) ^ (-2 * ell + 9) + (2 : ℝ) ^ (-ell + 2) := by
    intro i
    let hi : i.succ.val ≤ T := Nat.le_of_lt_succ i.succ.isLt
    let NS := (Finset.univ : Finset V).filter (fun v' =>
      l2Norm (condDistX (twoPassReach1 B M r_ext ell (50 * ell) i.succ.val hi v')) <
        (2 : ℝ) ^ ell * (Fintype.card X : ℝ)⁻¹)
    have hper_v' : ∀ v' ∈ NS,
        ∑ v₁ : V, unifProb (fun p =>
          twoPassReach1 B M r_ext ell (50 * ell) T le_rfl v₁ p ∧ (C v₁).biasOverflowAt i v' p) ≤
        unifProb (twoPassReach1 B M r_ext ell (50 * ell) i.succ.val hi v') *
          ((2 : ℝ) ^ (-2 * ell + 9) + (2 : ℝ) ^ (-ell + 2)) := by
      intro v' hv'
      have hns : l2Norm (condDistX (twoPassReach1 B M r_ext ell (50 * ell) i.succ.val hi v')) ≤
          (2 : ℝ) ^ ell * (Fintype.card X : ℝ)⁻¹ := le_of_lt (Finset.mem_filter.mp hv').2
      have hF_pref : ∀ v₁ x a₁ a₂, (∀ t : Fin T, t.val < i.succ.val → a₁ t = a₂ t) →
          ((C v₁).biasOverflowAt i v' (x, a₁) ↔ (C v₁).biasOverflowAt i v' (x, a₂)) := by
        intro v₁ x a₁ a₂ h
        have hai : a₁ i = a₂ i := h i (Nat.lt_succ_self i.val)
        have hprev : ∀ t : Fin T, t.val < i.val → a₁ t = a₂ t :=
          fun t ht => h t (Nat.lt_succ_of_lt ht)
        rw [CoupledPasses.biasOverflowAt_iff, CoupledPasses.biasOverflowAt_iff]
        refine exists_congr fun u => ?_
        have hr2 : (C v₁).reach₂ i.castSucc u (x, a₁) ↔ (C v₁).reach₂ i.castSucc u (x, a₂) := by
          rw [twoPassCoupledPasses_reach2]
          exact twoPassReach2_prefix B M k_ext r_ext ell (17 * ell) (50 * ell) chCap cbCap v₁
            i.val (Nat.le_of_lt i.isLt) u x a₁ a₂ hprev
        have hr1 : (C v₁).edgeReach₁ i ((C v₁).proj i.castSucc u) (a₁ i) (M (a₁ i) x) (x, a₁) ↔
            (C v₁).edgeReach₁ i ((C v₁).proj i.castSucc u) (a₂ i) (M (a₂ i) x) (x, a₂) := by
          rw [twoPassCoupledPasses_proj, twoPassCoupledPasses_edgeReach1_iff,
            twoPassCoupledPasses_edgeReach1_iff]
          dsimp only
          rw [twoPassReach1_prefix B M r_ext ell (50 * ell) i.val (Nat.le_of_lt i.isLt)
            u.v1Cur x a₁ a₂ hprev, hai]
        rw [hr2, hr1]
        simp only [hai]
      have hF_imp : ∀ v₁ p, (C v₁).biasOverflowAt i v' p →
          twoPassReach1 B M r_ext ell (50 * ell) i.succ.val hi v' p := by
        intro v₁ p hov
        rw [CoupledPasses.biasOverflowAt_iff] at hov
        rcases hov with ⟨u, _, he1, hst, _, _, _⟩
        have hr := ((C v₁).reach₁_succ i v' p).mpr
          ⟨(C v₁).proj i.castSucc u, p.2 i, M (p.2 i) p.1, he1, hst⟩
        rwa [twoPassCoupledPasses_reach1] at hr
      have hF_bound : ∀ v₁ : V,
          unifProb ((C v₁).biasOverflowAt i v') ≤
            unifProb (twoPassReach1 B M r_ext ell (50 * ell) i.succ.val hi v') *
              (2 : ℝ) ^ (-(14 * ell - 5)) := by
        intro v₁
        have hov := (C v₁).coro_multi_counter_overflow hη_lt le_rfl i v'
        have hRpow : R ^ (i.val + 1) ≤ (2 : ℝ) ^ (4 : ℝ) := by
          calc R ^ (i.val + 1) ≤ R ^ T := pow_le_pow_right₀ hR_ge1 i.isLt
            _ ≤ 16 := hRT_le16
            _ = (2 : ℝ) ^ (4 : ℝ) := by norm_num
        rw [twoPassCoupledPasses_cb1, twoPassCoupledPasses_reach1, Nat.cast_zero] at hov
        calc unifProb ((C v₁).biasOverflowAt i v')
            ≤ R ^ (i.val + 1) * (2 : ℝ) ^ ((0 : ℝ) - 15 * ell + ell + 1) *
                unifProb (twoPassReach1 B M r_ext ell (50 * ell) i.succ.val hi v') := hov
          _ ≤ (2 : ℝ) ^ (4 : ℝ) * (2 : ℝ) ^ ((0 : ℝ) - 15 * ell + ell + 1) *
                unifProb (twoPassReach1 B M r_ext ell (50 * ell) i.succ.val hi v') :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hRpow (Real.rpow_nonneg (by norm_num) _))
                (unifProb_nonneg _)
          _ = unifProb (twoPassReach1 B M r_ext ell (50 * ell) i.succ.val hi v') *
                (2 : ℝ) ^ (-(14 * ell - 5)) := by
              rw [← Real.rpow_add (by norm_num), mul_comm]; congr 2; ring
      have htr := lemma_two_pass_transfer_prefix hi B M (k_ext := k_ext) (ell_ext := ell_ext)
        (r_ext := r_ext) (ell_s1 := ell) (ell_sigv := 50 * ell) (r_len := r_len)
        (k := 14 * ell - 5) hM (by linarith) (by linarith) hr_rext (by linarith) hk_tr hwidth_tr
        hT v' hns (fun v₁ => (C v₁).biasOverflowAt i v') hF_pref hF_imp hF_bound
      have hexp : -(14 * ell - 5) + 12 * ell + 4 = -2 * ell + 9 := by ring
      simpa only [hexp] using htr
    have hsum_R1 : ∑ v' ∈ NS, unifProb (twoPassReach1 B M r_ext ell (50 * ell) i.succ.val hi v') ≤
        1 := by
      rw [← unifProb_sum_disjoint NS _
        (fun u₁ _ u₂ _ hne p ⟨h1, h2⟩ =>
          hne (twoPassReach1_disjoint B M r_ext ell (50 * ell) i.succ.val hi u₁ u₂ p h1 h2))]
      exact unifProb_le_one _
    calc unifProb (cbStep i)
        ≤ unifProb (fun p => ∃ v' ∈ NS, ∃ v₁ ∈ (Finset.univ : Finset V),
            twoPassReach1 B M r_ext ell (50 * ell) T le_rfl v₁ p ∧
              (C v₁).biasOverflowAt i v' p) :=
          unifProb_mono fun p ⟨v', v₁, hns, h1, hov⟩ =>
            ⟨v', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hns⟩, v₁, Finset.mem_univ _, h1, hov⟩
      _ ≤ ∑ v' ∈ NS, ∑ v₁ : V,
            unifProb (fun p =>
              twoPassReach1 B M r_ext ell (50 * ell) T le_rfl v₁ p ∧
                (C v₁).biasOverflowAt i v' p) :=
          (unifProb_exists_le NS _).trans (Finset.sum_le_sum fun v' _ => unifProb_exists_le _ _)
      _ ≤ ∑ v' ∈ NS, unifProb (twoPassReach1 B M r_ext ell (50 * ell) i.succ.val hi v') *
            ((2 : ℝ) ^ (-2 * ell + 9) + (2 : ℝ) ^ (-ell + 2)) :=
          Finset.sum_le_sum hper_v'
      _ = (∑ v' ∈ NS, unifProb (twoPassReach1 B M r_ext ell (50 * ell) i.succ.val hi v')) *
            ((2 : ℝ) ^ (-2 * ell + 9) + (2 : ℝ) ^ (-ell + 2)) := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * ((2 : ℝ) ^ (-2 * ell + 9) + (2 : ℝ) ^ (-ell + 2)) :=
          mul_le_mul_of_nonneg_right hsum_R1 (by positivity)
      _ = (2 : ℝ) ^ (-2 * ell + 9) + (2 : ℝ) ^ (-ell + 2) := one_mul _
  calc unifProb (fun p => ∃ i : Fin T, cbStep i p)
      = unifProb (fun p => ∃ i ∈ (Finset.univ : Finset (Fin T)), cbStep i p) :=
        unifProb_congr fun _ => by simp
    _ ≤ ∑ _i : Fin T, ((2 : ℝ) ^ (-2 * ell + 9) + (2 : ℝ) ^ (-ell + 2)) :=
        (unifProb_exists_le Finset.univ _).trans (Finset.sum_le_sum fun i _ => hstep i)
    _ = (T : ℝ) * ((2 : ℝ) ^ (-2 * ell + 9) + (2 : ℝ) ^ (-ell + 2)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ r_len * ((2 : ℝ) ^ (-2 * ell + 9) + (2 : ℝ) ^ (-ell + 2)) :=
        mul_le_mul_of_nonneg_right hT (by positivity)
    _ = (2 : ℝ) ^ (r_len - 2 * ell + 9) + (2 : ℝ) ^ (r_len - ell + 2) := by
        rw [mul_add, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
        congr 2 <;> ring
    _ ≤ (2 : ℝ) ^ (-(2 / 3 : ℝ) * ell - 6) + (2 : ℝ) ^ (-(2 / 3 : ℝ) * ell - 2) :=
        add_le_add (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
    _ = (17 / 64 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ) * ell) := by
        rw [Real.rpow_sub (by norm_num), Real.rpow_sub (by norm_num)]; norm_num; ring

/-- Bound 6 (`two-pass-analysis.tex:117-128`): Reaching a significant state in pass 2 has
probability at most `(1 / 64) · 2^(-(2/3) ℓ)`. -/
private theorem twoPass_stopSigState2_le {T : ℕ} {V A X : Type*}
    [Fintype V] [Fintype A] [Fintype X] [Nonempty A] [Nonempty X]
    (B : LearningBP 2 T V A X) (M : A → X → ℤˣ)
    {k_ext ell_ext r_ext ell r_len : ℝ}
    (hM : IsL2Extractor M k_ext ell_ext r_ext)
    (hr_ge1 : 1 ≤ r_len) (hr_rext : 2 * r_len ≤ r_ext) (hr_ell : 3 * r_len + 12 ≤ ell)
    (hell_ext : 100 * ell + 4 ≤ ell_ext) (hk_ext : 8 * ell ≤ k_ext)
    (hcardV : (Fintype.card V : ℝ) ≤ (2 : ℝ) ^ ((1 / 32 : ℝ) * k_ext * ell))
    (hT : (T : ℝ) ≤ (2 : ℝ) ^ r_len) :
    let chCap := Nat.floor ell
    let cbCap := Nat.floor (15 * ell)
    unifProb (fun p : X × (Fin T → A) =>
      ∃ i : Fin (T + 1), ∃ v₁ : V, ∃ u : TwoPassVert V chCap cbCap,
        twoPassReach2 B M k_ext r_ext ell (17 * ell) (50 * ell) chCap cbCap v₁
          i.val (Nat.le_of_lt_succ i.isLt) u p ∧
        (2 : ℝ) ^ (17 * ell) * (Fintype.card X : ℝ)⁻¹ ≤
          l2Norm (condDistX (twoPassReach2 B M k_ext r_ext ell (17 * ell) (50 * ell) chCap cbCap v₁
            i.val (Nat.le_of_lt_succ i.isLt) u))) ≤
      (1 / 64 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ) * ell) := by
  classical
  dsimp only
  set chCap : ℕ := Nat.floor ell
  set cbCap : ℕ := Nat.floor (15 * ell)
  have hell_ge15 : 15 ≤ ell := by linarith
  have hchCap : (chCap : ℝ) ≤ ell := Nat.floor_le (by linarith)
  have hcbCap : (cbCap : ℝ) ≤ 15 * ell := Nat.floor_le (by linarith)
  have hT1_le : (T : ℝ) + 1 ≤ (2 : ℝ) ^ (r_len + 1) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one]
    have : (1 : ℝ) ≤ (2 : ℝ) ^ r_len := Real.one_le_rpow (by norm_num) (by linarith)
    linarith
  let sigEv : Fin (T + 1) → V → TwoPassVert V chCap cbCap → X × (Fin T → A) → Prop :=
    fun i v₁ u p =>
      twoPassReach2 B M k_ext r_ext ell (17 * ell) (50 * ell) chCap cbCap v₁
        i.val (Nat.le_of_lt_succ i.isLt) u p ∧
      (2 : ℝ) ^ (17 * ell) * (Fintype.card X : ℝ)⁻¹ ≤
        l2Norm (condDistX (twoPassReach2 B M k_ext r_ext ell (17 * ell) (50 * ell) chCap cbCap v₁
          i.val (Nat.le_of_lt_succ i.isLt) u))
  have hper : ∀ i : Fin (T + 1), ∀ v₁ : V, ∀ u : TwoPassVert V chCap cbCap,
      unifProb (sigEv i v₁ u) ≤
        (2 : ℝ) ^ (-(1 / 2 : ℝ) * k_ext * (17 * ell - 15 * ell - ell - 5)) := by
    intro i v₁ u
    set TP2 := twoPassTruncatedPass B M (k_ext := k_ext) (r_ext := r_ext) (ell_s1 := ell)
      (ell_s2 := 17 * ell) (ell_sigv := 50 * ell) (ell_high := ell) (ell_bias := 15 * ell)
      (by linarith) chCap cbCap hchCap hcbCap v₁
    have hreach_eq : TP2.reach i u =
        twoPassReach2 B M k_ext r_ext ell (17 * ell) (50 * ell) chCap cbCap v₁
          i.val (Nat.le_of_lt_succ i.isLt) u :=
      twoPassTruncatedPass_reach B M (k_ext := k_ext) (r_ext := r_ext) (ell_sigv := 50 * ell)
        (by linarith) chCap cbCap hchCap hcbCap v₁ i u
    by_cases hs : (2 : ℝ) ^ (17 * ell) * (Fintype.card X : ℝ)⁻¹ ≤ l2Norm (condDistX (TP2.reach i u))
    · have hsigv : (TP2.j : ℝ) * (2 : ℝ) ^ (2 * (17 * ell) + 15 * ell + 2 * r_len + 5) ≤
          (2 : ℝ) ^ (50 * ell) := by
        rw [show TP2.j = 2 from twoPassTruncatedPass_j B M (k_ext := k_ext) (r_ext := r_ext)
          (ell_sigv := 50 * ell) (by linarith) chCap cbCap hchCap hcbCap v₁]
        have h2eq : ((2 : ℕ) : ℝ) = (2 : ℝ) ^ (1 : ℝ) := by norm_num
        rw [h2eq, ← Real.rpow_add (by norm_num)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hle : unifProb (sigEv i v₁ u) ≤ unifProb (TP2.reach i u) := by
        rw [hreach_eq]; exact unifProb_mono fun _ h => h.1
      exact hle.trans (TP2.lemma_sig_state_multi_pass hM hr_ge1 hT (by linarith) (by linarith)
        (by linarith) hsigv (by linarith) (by linarith) i u hs)
    · have h0 : unifProb (sigEv i v₁ u) = 0 := by
        rw [unifProb_eq_zero_iff]; intro _ h; exact hs (by rw [hreach_eq]; exact h.2)
      rw [h0]; positivity
  have hcard_prod : (Fintype.card V : ℝ) * (Fintype.card (TwoPassVert V chCap cbCap) : ℝ) ≤
      (2 : ℝ) ^ ((3 / 32 : ℝ) * k_ext * ell + 2 * ell) := by
    rw [card_twoPassVert]
    push_cast
    have hV3 : (Fintype.card V : ℝ) ^ 3 ≤ (2 : ℝ) ^ ((3 / 32 : ℝ) * k_ext * ell) := by
      calc (Fintype.card V : ℝ) ^ 3
          ≤ ((2 : ℝ) ^ ((1 / 32 : ℝ) * k_ext * ell)) ^ 3 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hcardV 3
        _ = (2 : ℝ) ^ ((3 / 32 : ℝ) * k_ext * ell) := by
            rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
            congr 1; push_cast; ring
    have hcnt : ((chCap : ℝ) + 1) * ((cbCap : ℝ) + 1) ≤ (2 : ℝ) ^ (2 * ell) := by
      simpa only [Nat.cast_add, Nat.cast_one] using twoPass_counter_card_le hell_ge15
    calc (Fintype.card V : ℝ) *
            ((Fintype.card V : ℝ) * (Fintype.card V : ℝ) * ((chCap : ℝ) + 1) * ((cbCap : ℝ) + 1))
        = (Fintype.card V : ℝ) ^ 3 * (((chCap : ℝ) + 1) * ((cbCap : ℝ) + 1)) := by ring
      _ ≤ (2 : ℝ) ^ ((3 / 32 : ℝ) * k_ext * ell) * (2 : ℝ) ^ (2 * ell) :=
          mul_le_mul hV3 hcnt (by positivity) (by positivity)
      _ = (2 : ℝ) ^ ((3 / 32 : ℝ) * k_ext * ell + 2 * ell) :=
          (Real.rpow_add (by norm_num) _ _).symm
  have hunion : unifProb (fun p => ∃ i : Fin (T + 1), ∃ v₁ : V,
        ∃ u : TwoPassVert V chCap cbCap, sigEv i v₁ u p) ≤
      ∑ _i : Fin (T + 1), ∑ _v₁ : V, ∑ _u : TwoPassVert V chCap cbCap,
        (2 : ℝ) ^ (-(1 / 2 : ℝ) * k_ext * (17 * ell - 15 * ell - ell - 5)) := by
    have h1 : unifProb (fun p => ∃ i : Fin (T + 1), ∃ v₁ : V,
          ∃ u : TwoPassVert V chCap cbCap, sigEv i v₁ u p) =
        unifProb (fun p => ∃ i ∈ (Finset.univ : Finset (Fin (T + 1))), ∃ v₁ : V,
          ∃ u : TwoPassVert V chCap cbCap, sigEv i v₁ u p) :=
      unifProb_congr fun _ => by simp
    rw [h1]
    refine (unifProb_exists_le Finset.univ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have h2 : unifProb (fun p => ∃ v₁ : V, ∃ u : TwoPassVert V chCap cbCap, sigEv i v₁ u p) =
        unifProb (fun p => ∃ v₁ ∈ (Finset.univ : Finset V),
          ∃ u : TwoPassVert V chCap cbCap, sigEv i v₁ u p) :=
      unifProb_congr fun _ => by simp
    rw [h2]
    refine (unifProb_exists_le Finset.univ _).trans (Finset.sum_le_sum fun v₁ _ => ?_)
    have h3 : unifProb (fun p => ∃ u : TwoPassVert V chCap cbCap, sigEv i v₁ u p) =
        unifProb (fun p => ∃ u ∈ (Finset.univ : Finset (TwoPassVert V chCap cbCap)),
          sigEv i v₁ u p) :=
      unifProb_congr fun _ => by simp
    rw [h3]
    exact (unifProb_exists_le Finset.univ _).trans (Finset.sum_le_sum fun u _ => hper i v₁ u)
  calc _ ≤ ((T : ℝ) + 1) * ((Fintype.card V : ℝ) * (Fintype.card (TwoPassVert V chCap cbCap) : ℝ)) *
            (2 : ℝ) ^ (-(1 / 2 : ℝ) * k_ext * (17 * ell - 15 * ell - ell - 5)) := by
        refine hunion.trans (le_of_eq ?_)
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one]
        ring
    _ ≤ (2 : ℝ) ^ (r_len + 1) * (2 : ℝ) ^ ((3 / 32 : ℝ) * k_ext * ell + 2 * ell) *
          (2 : ℝ) ^ (-(1 / 2 : ℝ) * k_ext * (17 * ell - 15 * ell - ell - 5)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hT1_le hcard_prod (by positivity) (by positivity))
          (Real.rpow_nonneg (by norm_num) _)
    _ = (2 : ℝ) ^ (r_len + 1 + (3 / 32 : ℝ) * k_ext * ell + 2 * ell -
          (1 / 2 : ℝ) * k_ext * (ell - 5)) := by
        rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]; congr 1; ring
    _ ≤ (2 : ℝ) ^ (-(2 / 3 : ℝ) * ell - 6) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have h1 : (2 / 3 : ℝ) * ell ≤ ell - 5 := by linarith
        have h2 : (1 / 2 : ℝ) * k_ext * ((2 / 3 : ℝ) * ell) ≤ (1 / 2 : ℝ) * k_ext * (ell - 5) :=
          mul_le_mul_of_nonneg_left h1 (by linarith)
        have h3 : 120 * ell ≤ k_ext * ell := by nlinarith
        nlinarith
    _ = (1 / 64 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ) * ell) := by
        rw [Real.rpow_sub (by norm_num)]; norm_num; ring

/-! ### Main Two-Pass Theorem (`setup.tex`, Theorem 5) and Parity Corollary (Theorem 1) -/

/-- **Theorem 5 (`setup.tex:213-253`, `theo:two-pass-main-result`)**:
For any `(k_ext, ℓ_ext, r_ext)`-`L₂`-extractor `M`, parameters `r_len ≥ 0` and `ℓ` satisfying
`ℓ ≤ min ((ℓ_ext - 4) / 100) (k_ext / 8)` and `r_len ≤ min (r_ext / 2) (ℓ / 3 - 4)`, and any
two-pass learning branching program `B` of width at most `2^((1/32) k_ext ℓ)` and pass length
`T ≤ 2^r_len`, there exists a good event `G ⊆ X × A^T` with `Pr[¬ G] ≤ 2^(-(2/3) ℓ)` such that
every reachable final vertex `v` of `B` conditioned on `G` satisfies
`‖ℙ_{x | (v₀ ⇝ v) ∧ G}‖₂ ≤ 2^(18 ℓ + 1) · |X|⁻¹` and
`‖ℙ_{x | (v₀ ⇝ v) ∧ G}‖_∞ ≤ 2^(50 ℓ + 1) · |X|⁻¹`. -/
theorem theo_two_pass_main_result {T : ℕ} {V A X : Type*}
    [Finite V] [Fintype A] [Fintype X] [Nonempty A] [Nonempty X]
    (M : A → X → ℤˣ) {k_ext ell_ext r_ext ell r_len : ℝ}
    (hM : IsL2Extractor M k_ext ell_ext r_ext)
    (hr_nonneg : 0 ≤ r_len)
    (hell_le : ell ≤ min ((ell_ext - 4) / 100) (k_ext / 8))
    (hr_le : r_len ≤ min ((1 / 2 : ℝ) * r_ext) (ell / 3 - 4))
    (B : LearningBP 2 T V A X)
    (hwidth : (Nat.card V : ℝ) ≤ (2 : ℝ) ^ ((1 / 32 : ℝ) * k_ext * ell))
    (hT : (T : ℝ) ≤ (2 : ℝ) ^ r_len) :
    ∃ G : X × (Fin T → A) → Prop,
      unifProb (fun p => ¬ G p) ≤ (2 : ℝ) ^ (-(2 / 3 : ℝ) * ell) ∧
      ∀ v : V,
        0 < unifProb (fun p : X × (Fin T → A) => B.finalVertex M p.1 p.2 = v ∧ G p) →
        l2Norm (condDistX (fun p : X × (Fin T → A) => B.finalVertex M p.1 p.2 = v ∧ G p)) ≤
          (2 : ℝ) ^ (18 * ell + 1) * (Fintype.card X : ℝ)⁻¹ ∧
        linfNorm (condDistX (fun p : X × (Fin T → A) => B.finalVertex M p.1 p.2 = v ∧ G p)) ≤
          (2 : ℝ) ^ (50 * ell + 1) * (Fintype.card X : ℝ)⁻¹ := by
  classical
  have hr_ell : 3 * r_len + 12 ≤ ell := by
    have : r_len ≤ ell / 3 - 4 := hr_le.trans (min_le_right _ _)
    linarith
  have hell_ge12 : 12 ≤ ell := by linarith
  by_cases hT1 : T ≤ 1
  · rcases exists_goodEvent_of_T_le_one B M (by linarith : 1 ≤ ell) hT1 with ⟨G, hG, hflat⟩
    refine ⟨G, hG.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)),
      fun v hv => ?_⟩
    rcases hflat v hv with ⟨hl2, hlinf⟩
    have hXnn : (0 : ℝ) ≤ (Fintype.card X : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
    exact ⟨hl2.trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) hXnn),
      hlinf.trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) hXnn)⟩
  · have hTge2 : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (show 2 ≤ T by omega)
    have hr_ge1 : 1 ≤ r_len := by
      by_contra hlt
      have h1 : (2 : ℝ) ^ r_len < (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (not_le.mp hlt)
      rw [Real.rpow_one] at h1
      linarith
    have hr_rext : 2 * r_len ≤ r_ext := by
      have : r_len ≤ (1 / 2 : ℝ) * r_ext := hr_le.trans (min_le_left _ _)
      linarith
    have hell_ext : 100 * ell + 4 ≤ ell_ext := by
      have : ell ≤ (ell_ext - 4) / 100 := hell_le.trans (min_le_left _ _)
      linarith
    have hk_ext : 8 * ell ≤ k_ext := by
      have : ell ≤ k_ext / 8 := hell_le.trans (min_le_right _ _)
      linarith
    have hell_ge15 : 15 ≤ ell := by linarith
    let _ : Fintype V := Fintype.ofFinite V
    have hcardV : (Fintype.card V : ℝ) ≤ (2 : ℝ) ^ ((1 / 32 : ℝ) * k_ext * ell) := by
      rwa [Nat.card_eq_fintype_card] at hwidth
    set chCap : ℕ := Nat.floor ell
    set cbCap : ℕ := Nat.floor (15 * ell)
    have hchCap : (chCap : ℝ) ≤ ell := Nat.floor_le (by linarith)
    set η₁ : ℝ := (9 / 8 : ℝ) * (2 : ℝ) ^ (-2 * r_len)
    have hη₁ : (2 : ℝ) ^ (-r_ext) + (2 : ℝ) ^ (2 * ell - 50 * ell) ≤ η₁ := by
      have h1 : (2 : ℝ) ^ (-r_ext) ≤ (2 : ℝ) ^ (-2 * r_len) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h2 : (2 : ℝ) ^ (2 * ell - 50 * ell) ≤ (1 / 8 : ℝ) * (2 : ℝ) ^ (-2 * r_len) := by
        calc (2 : ℝ) ^ (2 * ell - 50 * ell)
            ≤ (2 : ℝ) ^ (-2 * r_len - 3) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = (1 / 8 : ℝ) * (2 : ℝ) ^ (-2 * r_len) := by
              rw [Real.rpow_sub (by norm_num)]; norm_num; ring
      dsimp only [η₁]; linarith
    let R1 := twoPassReach1 B M r_ext ell (50 * ell)
    let R2 := twoPassReach2 B M k_ext r_ext ell (17 * ell) (50 * ell) chCap cbCap
    let FR2 := twoPassFullReach2 B M k_ext r_ext ell (17 * ell) (50 * ell) chCap cbCap
    let C : V → CoupledPasses T V (TwoPassVert V chCap cbCap) A X M r_ext η₁ ell (15 * ell) :=
      fun v₁ => twoPassCoupledPasses B M (k_ext := k_ext) (ell_s2 := 17 * ell)
        (ell_bias := 15 * ell) hη₁ chCap cbCap hchCap v₁
    -- Good event `G`: survives both passes to a valid non-significant final modified vertex with
    -- `x ∉ SigV^{(all)}`.
    let G : X × (Fin T → A) → Prop := fun p =>
      ∃ v₁ : V, ∃ v : TwoPassVert V chCap cbCap,
        R1 T le_rfl v₁ p ∧ R2 v₁ T le_rfl v p ∧ v.v1Cur = v₁ ∧
        l2Norm (condDistX (R1 T le_rfl v₁)) < (2 : ℝ) ^ ell * (Fintype.card X : ℝ)⁻¹ ∧
        condDistX (R1 T le_rfl v₁) p.1 < (2 : ℝ) ^ (50 * ell) * (Fintype.card X : ℝ)⁻¹ ∧
        l2Norm (condDistX (R2 v₁ T le_rfl v)) < (2 : ℝ) ^ (17 * ell) * (Fintype.card X : ℝ)⁻¹ ∧
        condDistX (R2 v₁ T le_rfl v) p.1 < (2 : ℝ) ^ (50 * ell) * (Fintype.card X : ℝ)⁻¹
    let stop1 : X × (Fin T → A) → Prop := fun p =>
      (∃ i : Fin (T + 1), ∃ v' : V, R1 i.val (Nat.le_of_lt_succ i.isLt) v' p ∧
        (2 : ℝ) ^ ell * (Fintype.card X : ℝ)⁻¹ ≤
          l2Norm (condDistX (R1 i.val (Nat.le_of_lt_succ i.isLt) v'))) ∨
      (∃ i : Fin (T + 1), ∃ v' : V, R1 i.val (Nat.le_of_lt_succ i.isLt) v' p ∧
        l2Norm (condDistX (R1 i.val (Nat.le_of_lt_succ i.isLt) v')) <
          (2 : ℝ) ^ ell * (Fintype.card X : ℝ)⁻¹ ∧
        (2 : ℝ) ^ (50 * ell) * (Fintype.card X : ℝ)⁻¹ ≤
          condDistX (R1 i.val (Nat.le_of_lt_succ i.isLt) v') p.1) ∨
      (∃ i : Fin T, ∃ v' : V, R1 i.val (Nat.le_of_lt i.isLt) v' p ∧
        l2Norm (condDistX (R1 i.val (Nat.le_of_lt i.isLt) v')) <
          (2 : ℝ) ^ ell * (Fintype.card X : ℝ)⁻¹ ∧
        2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ ≤
          |innerX (fun x => signReal (M (p.2 i) x))
            (condDistX (R1 i.val (Nat.le_of_lt i.isLt) v'))|)
    let stopCh : X × (Fin T → A) → Prop := fun p =>
      ∃ v₁ : V, ∃ i : Fin T, ∃ u : TwoPassVert V chCap cbCap,
        R2 v₁ i.val (Nat.le_of_lt i.isLt) u p ∧
        twoPassHigh2 B M k_ext r_ext ell (17 * ell) (50 * ell) chCap cbCap v₁
          i.val i.isLt u (p.2 i) ∧ chCap < u.ch.val + 1
    let stopBad2 : X × (Fin T → A) → Prop := fun p =>
      ∃ i : Fin T, ∃ v₁ : V, ∃ u : TwoPassVert V chCap cbCap,
        FR2 v₁ i.val (Nat.le_of_lt i.isLt) u p ∧
        l2Norm (condDistX (R2 v₁ i.val (Nat.le_of_lt i.isLt) u)) <
          (2 : ℝ) ^ (17 * ell) * (Fintype.card X : ℝ)⁻¹ ∧
        2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ ≤
          |innerX (fun x => signReal (M (p.2 i) x))
            (condDistX (R2 v₁ i.val (Nat.le_of_lt i.isLt) u))| ∧
        ¬ twoPassHigh2 B M k_ext r_ext ell (17 * ell) (50 * ell) chCap cbCap v₁
            i.val i.isLt u (p.2 i)
    let stopSigVal2 : X × (Fin T → A) → Prop := fun p =>
      ∃ i : Fin (T + 1), ∃ v₁ : V, ∃ u : TwoPassVert V chCap cbCap,
        FR2 v₁ i.val (Nat.le_of_lt_succ i.isLt) u p ∧
        l2Norm (condDistX (R1 i.val (Nat.le_of_lt_succ i.isLt) u.v1Cur)) <
          (2 : ℝ) ^ ell * (Fintype.card X : ℝ)⁻¹ ∧
        l2Norm (condDistX (R2 v₁ i.val (Nat.le_of_lt_succ i.isLt) u)) <
          (2 : ℝ) ^ (17 * ell) * (Fintype.card X : ℝ)⁻¹ ∧
        (2 : ℝ) ^ (50 * ell) * (Fintype.card X : ℝ)⁻¹ ≤
          condDistX (R2 v₁ i.val (Nat.le_of_lt_succ i.isLt) u) p.1
    let stopCb : X × (Fin T → A) → Prop := fun p =>
      ∃ i : Fin T, ∃ v' : V, ∃ v₁ : V,
        l2Norm (condDistX (R1 i.succ.val (Nat.le_of_lt_succ i.succ.isLt) v')) <
          (2 : ℝ) ^ ell * (Fintype.card X : ℝ)⁻¹ ∧
        R1 T le_rfl v₁ p ∧ (C v₁).biasOverflowAt i v' p
    let stopSig2 : X × (Fin T → A) → Prop := fun p =>
      ∃ i : Fin (T + 1), ∃ v₁ : V, ∃ u : TwoPassVert V chCap cbCap,
        R2 v₁ i.val (Nat.le_of_lt_succ i.isLt) u p ∧
        (2 : ℝ) ^ (17 * ell) * (Fintype.card X : ℝ)⁻¹ ≤
          l2Norm (condDistX (R2 v₁ i.val (Nat.le_of_lt_succ i.isLt) u))
    -- Cover lemma: `¬ G p` implies one of the 6 stopping events.
    have hcover : ∀ p : X × (Fin T → A), ¬ G p →
        stop1 p ∨ stopCh p ∨ stopBad2 p ∨ stopSigVal2 p ∨ stopCb p ∨ stopSig2 p := by
      intro p hnotG
      by_cases hs1 : stop1 p
      · exact Or.inl hs1
      · right
        -- Since `¬ stop1 p`, pass 1 survives every layer `0..T` without stopping.
        have hp1_all : ∀ (k : ℕ) (hk : k ≤ T), ∃ v' : V, R1 k hk v' p := by
          intro k
          induction k with
          | zero =>
            intro hk0
            exact ⟨B.start, (twoPassReach1_zero B M r_ext ell (50 * ell) hk0 B.start p).mpr rfl⟩
          | succ k ih =>
            intro hk
            rcases ih (Nat.le_of_succ_le hk) with ⟨u', hu'⟩
            have h1l2 : l2Norm (condDistX (R1 k (Nat.le_of_succ_le hk) u')) <
                (2 : ℝ) ^ ell * (Fintype.card X : ℝ)⁻¹ := by
              by_contra h; push Not at h
              exact hs1 (Or.inl ⟨⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩, u', hu', h⟩)
            have h1val : condDistX (R1 k (Nat.le_of_succ_le hk) u') p.1 <
                (2 : ℝ) ^ (50 * ell) * (Fintype.card X : ℝ)⁻¹ := by
              by_contra h; push Not at h
              exact hs1 (Or.inr (Or.inl ⟨⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩,
                u', hu', h1l2, h⟩))
            have h1bad : |innerX (fun x => signReal (M (p.2 ⟨k, hk⟩) x))
                (condDistX (R1 k (Nat.le_of_succ_le hk) u'))| <
                2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ := by
              by_contra h; push Not at h
              exact hs1 (Or.inr (Or.inr ⟨⟨k, hk⟩, u', hu', h1l2, h⟩))
            refine ⟨B.step ⟨0, by omega⟩ ⟨k, hk⟩ u' (p.2 ⟨k, hk⟩) (M (p.2 ⟨k, hk⟩) p.1), ?_⟩
            exact (twoPassReach1_succ B M r_ext ell (50 * ell) k hk _ p).mpr
              ⟨u', hu', h1l2, h1val, h1bad, rfl⟩
        rcases hp1_all T le_rfl with ⟨v₁, hv₁⟩
        have hv₁_l2 : l2Norm (condDistX (R1 T le_rfl v₁)) <
            (2 : ℝ) ^ ell * (Fintype.card X : ℝ)⁻¹ := by
          by_contra h; push Not at h
          exact hs1 (Or.inl ⟨⟨T, Nat.lt_succ_self T⟩, v₁, hv₁, h⟩)
        have hv₁_val : condDistX (R1 T le_rfl v₁) p.1 <
            (2 : ℝ) ^ (50 * ell) * (Fintype.card X : ℝ)⁻¹ := by
          by_contra h; push Not at h
          exact hs1 (Or.inr (Or.inl ⟨⟨T, Nat.lt_succ_self T⟩, v₁, hv₁, hv₁_l2, h⟩))
        -- Trace pass 2 starting from `v₁`.
        have hp2_or : ∀ (k : ℕ) (hk : k ≤ T),
            (∃ u : TwoPassVert V chCap cbCap, R2 v₁ k hk u p) ∨
            stopCh p ∨ stopBad2 p ∨ stopSigVal2 p ∨ stopCb p ∨ stopSig2 p := by
          intro k
          induction k with
          | zero =>
            intro _
            exact Or.inl ⟨⟨B.start, v₁, ⟨0, Nat.zero_lt_succ _⟩, ⟨0, Nat.zero_lt_succ _⟩⟩,
              (twoPassReach2_zero ..).mpr rfl⟩
          | succ k ih =>
            intro hk
            rcases ih (Nat.le_of_succ_le hk) with ⟨u, hru⟩ | hstop
            · have hk_le : k ≤ T := Nat.le_of_succ_le hk
              have hru1 : R1 k hk_le u.v1Cur p :=
                twoPassReach2_implies_reach1 B M k_ext r_ext ell (17 * ell) (50 * ell)
                  chCap cbCap v₁ k hk_le u p hru
              have h1l2 : l2Norm (condDistX (R1 k hk_le u.v1Cur)) <
                  (2 : ℝ) ^ ell * (Fintype.card X : ℝ)⁻¹ := by
                by_contra h; push Not at h
                exact hs1 (Or.inl ⟨⟨k, Nat.lt_succ_of_le hk_le⟩, u.v1Cur, hru1, h⟩)
              have h1val : condDistX (R1 k hk_le u.v1Cur) p.1 <
                  (2 : ℝ) ^ (50 * ell) * (Fintype.card X : ℝ)⁻¹ := by
                by_contra h; push Not at h
                exact hs1 (Or.inr (Or.inl ⟨⟨k, Nat.lt_succ_of_le hk_le⟩,
                  u.v1Cur, hru1, h1l2, h⟩))
              have h1bad : |innerX (fun x => signReal (M (p.2 ⟨k, hk⟩) x))
                  (condDistX (R1 k hk_le u.v1Cur))| <
                  2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ := by
                by_contra h; push Not at h
                exact hs1 (Or.inr (Or.inr ⟨⟨k, hk⟩, u.v1Cur, hru1, h1l2, h⟩))
              by_cases h2l2 : (2 : ℝ) ^ (17 * ell) * (Fintype.card X : ℝ)⁻¹ ≤
                  l2Norm (condDistX (R2 v₁ k hk_le u))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  ⟨⟨k, Nat.lt_succ_of_le hk_le⟩, v₁, u, hru, h2l2⟩))))
              · push Not at h2l2
                by_cases h2val : (2 : ℝ) ^ (50 * ell) * (Fintype.card X : ℝ)⁻¹ ≤
                    condDistX (R2 v₁ k hk_le u) p.1
                · exact Or.inr (Or.inr (Or.inr (Or.inl
                    ⟨⟨k, Nat.lt_succ_of_le hk_le⟩, v₁, u, (twoPassFullReach2_iff ..).mpr ⟨hv₁, hru⟩,
                      h1l2, h2l2, h2val⟩)))
                · push Not at h2val
                  set idx : Fin T := ⟨k, hk⟩
                  set a := p.2 idx
                  set b := M a p.1
                  by_cases h2bad :
                      2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ ≤
                        |innerX (fun x => signReal (M a x)) (condDistX (R2 v₁ k hk_le u))| ∧
                      ¬ twoPassHigh2 B M k_ext r_ext ell (17 * ell) (50 * ell) chCap cbCap v₁
                          k hk u a
                  · exact Or.inr (Or.inr (Or.inl
                      ⟨idx, v₁, u, (twoPassFullReach2_iff ..).mpr ⟨hv₁, hru⟩,
                        h2l2, h2bad.1, h2bad.2⟩))
                  · by_cases hch : (if twoPassHigh2 B M k_ext r_ext ell (17 * ell) (50 * ell)
                        chCap cbCap v₁ k hk u a then u.ch.val + 1 else u.ch.val) ≤ chCap
                    · set Δ := biasDelta (massOf (fun x => M a x = b) (condDistX (R2 v₁ k hk_le u)))
                      by_cases hcb : (if twoPassHigh2 B M k_ext r_ext ell (17 * ell) (50 * ell)
                          chCap cbCap v₁ k hk u a then u.cb.val + Δ else u.cb.val) ≤ cbCap
                      · left
                        refine ⟨twoPassStep2 B M k_ext r_ext ell (17 * ell) (50 * ell) chCap cbCap
                          v₁ k hk u a b, ?_⟩
                        dsimp only [R2]
                        rw [twoPassReach2_succ]
                        exact ⟨u, hru, h1l2, h1val, h1bad, h2l2, h2val, h2bad, hch, hcb, rfl⟩
                      · have hh : twoPassHigh2 B M k_ext r_ext ell (17 * ell) (50 * ell)
                            chCap cbCap v₁ k hk u a := by
                          by_contra hnh
                          simp only [hnh, ↓reduceIte] at hcb
                          exact hcb (Nat.le_of_lt_succ u.cb.isLt)
                        simp only [hh, ↓reduceIte] at hcb
                        have hcb_gt : 15 * ell < (u.cb.val : ℝ) + (Δ : ℝ) := by
                          have hnat : cbCap + 1 ≤ u.cb.val + Δ := by omega
                          have hreal : ((cbCap + 1 : ℕ) : ℝ) ≤ ((u.cb.val + Δ : ℕ) : ℝ) := by
                            exact_mod_cast hnat
                          have hfl : 15 * ell < (cbCap : ℝ) + 1 := by
                            simpa [cbCap] using Nat.lt_floor_add_one (15 * ell)
                          push_cast at hreal
                          linarith
                        set v' := B.step ⟨0, by omega⟩ idx u.v1Cur a b
                        have hv'_reach : R1 (k + 1) hk v' p :=
                          (twoPassReach1_succ B M r_ext ell (50 * ell) k hk v' p).mpr
                            ⟨u.v1Cur, hru1, h1l2, h1val, h1bad, rfl⟩
                        have hv'_ns : l2Norm (condDistX (R1 (k + 1) hk v')) <
                            (2 : ℝ) ^ ell * (Fintype.card X : ℝ)⁻¹ := by
                          by_contra h; push Not at h
                          exact hs1 (Or.inl ⟨⟨k + 1, Nat.lt_succ_of_le hk⟩, v', hv'_reach, h⟩)
                        have hov_ev : (C v₁).biasOverflowAt idx v' p := by
                          rw [CoupledPasses.biasOverflowAt_iff]
                          refine ⟨u, ?_, ?_, ?_, ?_, ?_, ?_⟩
                          · rw [twoPassCoupledPasses_reach2]; exact hru
                          · rw [twoPassCoupledPasses_proj, twoPassCoupledPasses_edgeReach1_iff]
                            exact ⟨hru1, h1l2, h1val, h1bad, rfl, rfl⟩
                          · rw [twoPassCoupledPasses_proj, twoPassCoupledPasses_step1]
                          · rw [twoPassCoupledPasses_potEdgeOK_iff]
                            exact ⟨h1l2, h1bad, h2l2, h2bad, hch⟩
                          · rw [twoPassCoupledPasses_high2]; exact hh
                          · rw [twoPassCoupledPasses_cb2, twoPassCoupledPasses_labelProb]
                            exact hcb_gt
                        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                          ⟨idx, v', v₁, hv'_ns, hv₁, hov_ev⟩))))
                    · have hh : twoPassHigh2 B M k_ext r_ext ell (17 * ell) (50 * ell)
                          chCap cbCap v₁ k hk u a := by
                        by_contra hnh
                        simp only [hnh, ↓reduceIte] at hch
                        exact hch (Nat.le_of_lt_succ u.ch.isLt)
                      simp only [hh, ↓reduceIte] at hch
                      exact Or.inr (Or.inl ⟨v₁, idx, u, hru, hh, by omega⟩)
            · exact Or.inr hstop
        rcases hp2_or T le_rfl with ⟨v, hrv⟩ | hstop
        · have hv_v1 : v.v1Cur = v₁ :=
            twoPassReach1_disjoint B M r_ext ell (50 * ell) T le_rfl v.v1Cur v₁ p
              (twoPassReach2_implies_reach1 B M k_ext r_ext ell (17 * ell) (50 * ell)
                chCap cbCap v₁ T le_rfl v p hrv) hv₁
          by_cases h2l2 : (2 : ℝ) ^ (17 * ell) * (Fintype.card X : ℝ)⁻¹ ≤
              l2Norm (condDistX (R2 v₁ T le_rfl v))
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨T, Nat.lt_succ_self T⟩, v₁, v, hrv, h2l2⟩)))
          · push Not at h2l2
            by_cases h2val : (2 : ℝ) ^ (50 * ell) * (Fintype.card X : ℝ)⁻¹ ≤
                condDistX (R2 v₁ T le_rfl v) p.1
            · exact Or.inr (Or.inr (Or.inl ⟨⟨T, Nat.lt_succ_self T⟩, v₁, v,
                (twoPassFullReach2_iff ..).mpr ⟨hv₁, hrv⟩, by rwa [hv_v1], h2l2, h2val⟩))
            · push Not at h2val
              exact absurd ⟨v₁, v, hv₁, hrv, hv_v1, hv₁_l2, hv₁_val, h2l2, h2val⟩ hnotG
        · exact hstop
    refine ⟨G, ?_, ?_⟩
    · have hb1 := twoPass_stopPass1_le B M hM hr_ge1 hr_rext hr_ell hell_ext hk_ext hcardV hT
      have hb2 := twoPass_stopChOv_le B M (r_ext := r_ext) hr_ge1 hr_ell hk_ext hcardV hT
      have hb3 := twoPass_stopBad2_le B M hM hr_ge1 hr_ell hell_ext hk_ext hT
      have hb4 := twoPass_stopSigVal2_le B M hM hr_ge1 hr_rext hr_ell hell_ext hk_ext hcardV hT
      have hb5 := twoPass_stopCbOv_le B M hM hr_ge1 hr_rext hr_ell hell_ext hk_ext hcardV hT
      have hb6 := twoPass_stopSigState2_le B M hM hr_ge1 hr_rext hr_ell hell_ext hk_ext hcardV hT
      have hsum_or : unifProb (fun p => ¬ G p) ≤
          unifProb stop1 + unifProb stopCh + unifProb stopBad2 + unifProb stopSigVal2 +
            unifProb stopCb + unifProb stopSig2 := by
        have h0 := unifProb_mono hcover
        have h1 := unifProb_or_le stop1 (fun p => stopCh p ∨ stopBad2 p ∨ stopSigVal2 p ∨
          stopCb p ∨ stopSig2 p)
        have h2 := unifProb_or_le stopCh (fun p => stopBad2 p ∨ stopSigVal2 p ∨
          stopCb p ∨ stopSig2 p)
        have h3 := unifProb_or_le stopBad2 (fun p => stopSigVal2 p ∨ stopCb p ∨ stopSig2 p)
        have h4 := unifProb_or_le stopSigVal2 (fun p => stopCb p ∨ stopSig2 p)
        have h5 := unifProb_or_le stopCb stopSig2
        linarith
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-(2 / 3 : ℝ) * ell) := Real.rpow_pos_of_pos (by norm_num) _
      linarith
    · -- Final vertex posterior bounds via convex combination over surviving modified final states.
      intro v_orig hv_orig
      set Ev : X × (Fin T → A) → Prop := fun p => B.finalVertex M p.1 p.2 = v_orig ∧ G p
      let Valid : V × TwoPassVert V chCap cbCap → Prop := fun p =>
        p.2.v1Cur = p.1 ∧ p.2.v2Cur = v_orig ∧
        l2Norm (condDistX (R1 T le_rfl p.1)) < (2 : ℝ) ^ ell * (Fintype.card X : ℝ)⁻¹ ∧
        l2Norm (condDistX (R2 p.1 T le_rfl p.2)) < (2 : ℝ) ^ (17 * ell) * (Fintype.card X : ℝ)⁻¹
      let SubEv : V × TwoPassVert V chCap cbCap → X × (Fin T → A) → Prop := fun q p =>
        R2 q.1 T le_rfl q.2 p ∧
        condDistX (R1 T le_rfl q.1) p.1 < (2 : ℝ) ^ (50 * ell) * (Fintype.card X : ℝ)⁻¹ ∧
        condDistX (R2 q.1 T le_rfl q.2) p.1 < (2 : ℝ) ^ (50 * ell) * (Fintype.card X : ℝ)⁻¹
      set S := (Finset.univ : Finset (V × TwoPassVert V chCap cbCap)).filter
        (fun q => Valid q ∧ 0 < unifProb (SubEv q))
      have hEv_iff : ∀ p : X × (Fin T → A),
          Ev p ↔ ∃ q : V × TwoPassVert V chCap cbCap, Valid q ∧ SubEv q p := by
        intro p
        constructor
        · rintro ⟨hfv, v₁, v, h1, h2, hv1, hl1, hva1, hl2, hva2⟩
          have hv2 : v.v2Cur = v_orig := by
            have hrun1 : B.runPass M p.1 p.2 ⟨0, by omega⟩ B.start = v₁ := by
              rw [LearningBP.runPass_eq_runPassPrefix]
              exact twoPassReach1_eq_runPassPrefix B M r_ext ell (50 * ell) T le_rfl v₁ p h1
            have hrun2 : B.runPass M p.1 p.2 ⟨1, by omega⟩ v₁ = v.v2Cur := by
              rw [LearningBP.runPass_eq_runPassPrefix]
              exact twoPassReach2_v2Cur_eq B M k_ext r_ext ell (17 * ell) (50 * ell) chCap cbCap v₁
                T le_rfl v p h2
            rw [LearningBP.finalVertex_eq, LearningBP.runPasses_succ, LearningBP.runPasses_succ,
              LearningBP.runPasses_zero, hrun1, hrun2] at hfv
            exact hfv
          exact ⟨(v₁, v), ⟨hv1, hv2, hl1, hl2⟩, h2, hva1, hva2⟩
        · rintro ⟨⟨v₁, v⟩, ⟨hv1, hv2, hl1, hl2⟩, h2, hva1, hva2⟩
          dsimp only at hv1 hv2 hl1 hl2 h2 hva1 hva2
          have h1 : R1 T le_rfl v₁ p := by
            rw [← hv1]
            exact twoPassReach2_implies_reach1 B M k_ext r_ext ell (17 * ell) (50 * ell)
              chCap cbCap v₁ T le_rfl v p h2
          have hfv : B.finalVertex M p.1 p.2 = v_orig := by
            have hrun1 : B.runPass M p.1 p.2 ⟨0, by omega⟩ B.start = v₁ := by
              rw [LearningBP.runPass_eq_runPassPrefix]
              exact twoPassReach1_eq_runPassPrefix B M r_ext ell (50 * ell) T le_rfl v₁ p h1
            have hrun2 : B.runPass M p.1 p.2 ⟨1, by omega⟩ v₁ = v.v2Cur := by
              rw [LearningBP.runPass_eq_runPassPrefix]
              exact twoPassReach2_v2Cur_eq B M k_ext r_ext ell (17 * ell) (50 * ell) chCap cbCap v₁
                T le_rfl v p h2
            rw [LearningBP.finalVertex_eq, LearningBP.runPasses_succ, LearningBP.runPasses_succ,
              LearningBP.runPasses_zero, hrun1, hrun2, hv2]
          exact ⟨hfv, v₁, v, h1, h2, hv1, hl1, hva1, hl2, hva2⟩
      have hdisj_Sub : ∀ q₁ ∈ (Finset.univ : Finset (V × TwoPassVert V chCap cbCap)).filter Valid,
          ∀ q₂ ∈ (Finset.univ : Finset (V × TwoPassVert V chCap cbCap)).filter Valid,
          q₁ ≠ q₂ → ∀ p, ¬ (SubEv q₁ p ∧ SubEv q₂ p) := by
        intro q₁ hq₁ q₂ hq₂ hne p ⟨⟨h1, _, _⟩, ⟨h2, _, _⟩⟩
        apply hne
        have hv1 : q₁.1 = q₂.1 := by
          have hr1 : R1 T le_rfl q₁.1 p := by
            rw [← (Finset.mem_filter.mp hq₁).2.1]
            exact twoPassReach2_implies_reach1 B M k_ext r_ext ell (17 * ell) (50 * ell)
              chCap cbCap q₁.1 T le_rfl q₁.2 p h1
          have hr2 : R1 T le_rfl q₂.1 p := by
            rw [← (Finset.mem_filter.mp hq₂).2.1]
            exact twoPassReach2_implies_reach1 B M k_ext r_ext ell (17 * ell) (50 * ell)
              chCap cbCap q₂.1 T le_rfl q₂.2 p h2
          exact twoPassReach1_disjoint B M r_ext ell (50 * ell) T le_rfl q₁.1 q₂.1 p hr1 hr2
        rcases q₁ with ⟨v₁, u₁⟩; rcases q₂ with ⟨v₂, u₂⟩
        dsimp only at hv1; subst hv1
        exact Prod.ext rfl (twoPassReach2_disjoint B M k_ext r_ext ell (17 * ell) (50 * ell)
          chCap cbCap v₁ T le_rfl u₁ u₂ p h1 h2)
      have hpart : unifProb Ev = ∑ q ∈ S, unifProb (SubEv q) := by
        set SV := (Finset.univ : Finset (V × TwoPassVert V chCap cbCap)).filter Valid
        have hall : unifProb Ev = ∑ q ∈ SV, unifProb (SubEv q) := by
          rw [← unifProb_sum_disjoint SV SubEv hdisj_Sub]
          refine unifProb_congr fun p => ?_
          rw [hEv_iff p]
          simp [SV]
        have hS_eq : S = SV.filter (fun q => 0 < unifProb (SubEv q)) := by
          ext q; simp [S, SV]
        rw [hall, hS_eq, Finset.sum_filter (s := SV)]
        refine Finset.sum_congr rfl fun q _ => ?_
        split_ifs with h
        · rfl
        · exact le_antisymm (not_lt.mp h) (unifProb_nonneg _)
      have hconv : condDistX Ev = fun x =>
          ∑ q ∈ S, (unifProb (SubEv q) / unifProb Ev) * condDistX (SubEv q) x := by
        funext x
        set SV := (Finset.univ : Finset (V × TwoPassVert V chCap cbCap)).filter Valid
        have hnum : unifProb (fun p => p.1 = x ∧ Ev p) =
            ∑ q ∈ S, unifProb (fun p => p.1 = x ∧ SubEv q p) := by
          have hall : unifProb (fun p => p.1 = x ∧ Ev p) =
              ∑ q ∈ SV, unifProb (fun p => p.1 = x ∧ SubEv q p) := by
            rw [← unifProb_sum_disjoint SV (fun q p => p.1 = x ∧ SubEv q p)
              (fun q₁ h1 q₂ h2 hne p ⟨⟨_, a1⟩, ⟨_, a2⟩⟩ =>
                hdisj_Sub q₁ h1 q₂ h2 hne p ⟨a1, a2⟩)]
            refine unifProb_congr fun p => ?_
            rw [hEv_iff p]
            simp only [SV, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hx, q, hv, hs⟩; exact ⟨q, hv, hx, hs⟩
            · rintro ⟨q, hv, hx, hs⟩; exact ⟨hx, q, hv, hs⟩
          have hS_eq : S = SV.filter (fun q => 0 < unifProb (SubEv q)) := by
            ext q; simp [S, SV]
          rw [hall, hS_eq, Finset.sum_filter (s := SV)]
          refine Finset.sum_congr rfl fun q _ => ?_
          split_ifs with h
          · rfl
          · have h0 : unifProb (SubEv q) = 0 := le_antisymm (not_lt.mp h) (unifProb_nonneg _)
            exact le_antisymm ((unifProb_mono fun _ hp => hp.2).trans (le_of_eq h0))
              (unifProb_nonneg _)
        apply mul_right_cancel₀ (ne_of_gt hv_orig)
        rw [condDistX_mul_prob, hnum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [← condDistX_mul_prob]
        field_simp [ne_of_gt hv_orig]
      have hper_q : ∀ q ∈ S,
          l2Norm (condDistX (SubEv q)) ≤ (2 : ℝ) ^ (18 * ell + 1) * (Fintype.card X : ℝ)⁻¹ ∧
          linfNorm (condDistX (SubEv q)) ≤ (2 : ℝ) ^ (50 * ell + 1) * (Fintype.card X : ℝ)⁻¹ := by
        intro q hq
        rcases (Finset.mem_filter.mp hq).2 with ⟨⟨_, _, hl1, hl2⟩, hpos_q⟩
        set P1 := condDistX (R1 T le_rfl q.1)
        set P2 := condDistX (R2 q.1 T le_rfl q.2)
        have hR2_pos : 0 < unifProb (R2 q.1 T le_rfl q.2) :=
          lt_of_lt_of_le hpos_q (unifProb_mono fun _ h => h.1)
        set keep : X → Prop := fun x =>
          P1 x < (2 : ℝ) ^ (50 * ell) * (Fintype.card X : ℝ)⁻¹ ∧
          P2 x < (2 : ℝ) ^ (50 * ell) * (Fintype.card X : ℝ)⁻¹
        have hdrop : massOf (fun x => ¬ keep x) P2 ≤ 1 / 2 := by
          have h1 := claim_v1_sig_value_stop (X := X) (j := 2) (ell_s := 17 * ell)
            (ell_sigv := 50 * ell) (by omega) (condDistX_nonneg _)
            (fun _ : Fin (2 - 1) => P1) (fun _ => condDistX_nonneg _) (le_of_lt hl2)
            (fun _ => (le_of_lt hl1).trans (mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
              (inv_nonneg.mpr (Nat.cast_nonneg _))))
          have hmono : massOf (fun x => ¬ keep x) P2 ≤
              massOf (fun x => (2 : ℝ) ^ (50 * ell) * (Fintype.card X : ℝ)⁻¹ ≤ P2 x ∨
                ∃ _ : Fin (2 - 1), (2 : ℝ) ^ (50 * ell) * (Fintype.card X : ℝ)⁻¹ ≤ P1 x) P2 :=
            massOf_mono (fun x hx => by
              simp only [keep, not_and, not_lt] at hx
              by_cases h1x : P1 x < (2 : ℝ) ^ (50 * ell) * (Fintype.card X : ℝ)⁻¹
              · exact Or.inl (hx h1x)
              · exact Or.inr ⟨⟨0, by omega⟩, not_lt.mp h1x⟩) (condDistX_nonneg _)
          calc massOf (fun x => ¬ keep x) P2
              ≤ (2 : ℝ) * (2 : ℝ) ^ (2 * (17 * ell) - 50 * ell) :=
                hmono.trans (by simpa only [Nat.cast_ofNat] using h1)
            _ = (2 : ℝ) ^ (-16 * ell + 1) := by
                rw [show 2 * (17 * ell) - 50 * ell = -16 * ell by ring,
                  Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]; ring
            _ ≤ (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = 1 / 2 := by norm_num
        have hkeep_ge : (1 / 2 : ℝ) ≤ massOf keep P2 := by
          have htot := massOf_add_compl keep P2
          rw [sum_condDistX hR2_pos] at htot
          linarith
        have hSub_ge : (1 / 2 : ℝ) * unifProb (R2 q.1 T le_rfl q.2) ≤ unifProb (SubEv q) := by
          have hc : unifProb (SubEv q) = unifProb (fun p => R2 q.1 T le_rfl q.2 p ∧ keep p.1) :=
            unifProb_congr fun _ => by simp only [SubEv, keep, P1, P2]
          rw [hc, unifProb_and_of_X_pred_massOf (R2 q.1 T le_rfl q.2) keep]
          nlinarith [le_of_lt hR2_pos]
        have hpt : ∀ x : X, condDistX (SubEv q) x ≤ if keep x then 2 * P2 x else 0 := by
          intro x
          by_cases hkx : keep x
          · simp only [hkx, ↓reduceIte]
            rw [condDistX_eq_div_unifProb]
            have hnum : unifProb (fun p => p.1 = x ∧ SubEv q p) ≤
                unifProb (fun p => p.1 = x ∧ R2 q.1 T le_rfl q.2 p) :=
              unifProb_mono fun _ h => ⟨h.1, h.2.1⟩
            calc unifProb (fun p => p.1 = x ∧ SubEv q p) / unifProb (SubEv q)
                ≤ unifProb (fun p => p.1 = x ∧ R2 q.1 T le_rfl q.2 p) /
                    ((1 / 2 : ℝ) * unifProb (R2 q.1 T le_rfl q.2)) :=
                  div_le_div₀ (unifProb_nonneg _) hnum (by positivity) hSub_ge
              _ = 2 * P2 x := by
                  rw [show P2 x = unifProb (fun p => p.1 = x ∧ R2 q.1 T le_rfl q.2 p) /
                    unifProb (R2 q.1 T le_rfl q.2) from condDistX_eq_div_unifProb _ x]
                  field_simp [ne_of_gt hR2_pos]
          · simp only [hkx, ↓reduceIte]
            have h0 : unifProb (fun p => p.1 = x ∧ SubEv q p) = 0 := by
              rw [unifProb_eq_zero_iff]
              rintro p ⟨hp1, _, ha1, ha2⟩
              apply hkx; rw [← hp1]; exact ⟨ha1, ha2⟩
            rw [condDistX_eq_div_unifProb, h0, zero_div]
        constructor
        · calc l2Norm (condDistX (SubEv q))
              ≤ l2Norm (fun x => 2 * P2 x) := by
                refine l2Norm_mono (condDistX_nonneg _) fun x => (hpt x).trans ?_
                split_ifs <;> [exact le_rfl; exact mul_nonneg (by norm_num) (condDistX_nonneg _ _)]
            _ = 2 * l2Norm P2 := l2Norm_const_mul (by norm_num) P2
            _ ≤ 2 * ((2 : ℝ) ^ (17 * ell) * (Fintype.card X : ℝ)⁻¹) := by linarith
            _ = (2 : ℝ) ^ (17 * ell + 1) * (Fintype.card X : ℝ)⁻¹ := by
                rw [Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]; ring
            _ ≤ (2 : ℝ) ^ (18 * ell + 1) * (Fintype.card X : ℝ)⁻¹ :=
                mul_le_mul_of_nonneg_right
                  (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
                  (inv_nonneg.mpr (Nat.cast_nonneg _))
        · rw [linfNorm_le_iff]
          intro x
          rw [abs_of_nonneg (condDistX_nonneg _ _)]
          refine (hpt x).trans ?_
          by_cases hkx : keep x
          · simp only [hkx, ↓reduceIte]
            calc 2 * P2 x
                ≤ 2 * ((2 : ℝ) ^ (50 * ell) * (Fintype.card X : ℝ)⁻¹) := by linarith [hkx.2]
              _ = (2 : ℝ) ^ (50 * ell + 1) * (Fintype.card X : ℝ)⁻¹ := by
                  rw [Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]; ring
          · simp only [hkx, ↓reduceIte]; positivity
      have hw_nn : ∀ q ∈ S, 0 ≤ unifProb (SubEv q) / unifProb Ev := fun q _ =>
        div_nonneg (unifProb_nonneg _) (le_of_lt hv_orig)
      have hw_sum : ∑ q ∈ S, unifProb (SubEv q) / unifProb Ev = 1 := by
        rw [← Finset.sum_div, ← hpart, div_self (ne_of_gt hv_orig)]
      rw [hconv]
      exact ⟨l2Norm_convex_combo_le S _ _ hw_nn hw_sum fun q hq => (hper_q q hq).1,
        linfNorm_convex_combo_le S _ _ hw_nn hw_sum fun q hq => (hper_q q hq).2⟩

/-- Success-probability corollary of `theo_two_pass_main_result`. -/
theorem theo_two_pass_successProb {T : ℕ} {V A X : Type*}
    [Finite V] [Fintype A] [Fintype X] [Nonempty A] [Nonempty X]
    (M : A → X → ℤˣ) {k_ext ell_ext r_ext ell r_len : ℝ}
    (hM : IsL2Extractor M k_ext ell_ext r_ext)
    (hr_nonneg : 0 ≤ r_len)
    (hell_le : ell ≤ min ((ell_ext - 4) / 100) (k_ext / 8))
    (hr_le : r_len ≤ min ((1 / 2 : ℝ) * r_ext) (ell / 3 - 4))
    (B : LearningBP 2 T V A X)
    (hwidth : (Nat.card V : ℝ) ≤ (2 : ℝ) ^ ((1 / 32 : ℝ) * k_ext * ell))
    (hT : (T : ℝ) ≤ (2 : ℝ) ^ r_len) :
    B.successProb M ≤
      (2 : ℝ) ^ (-(2 / 3 : ℝ) * ell) + (2 : ℝ) ^ (50 * ell + 1) * (Fintype.card X : ℝ)⁻¹ := by
  rcases theo_two_pass_main_result M hM hr_nonneg hell_le hr_le B hwidth hT with ⟨G, hG, hflat⟩
  exact B.successProb_le_of_goodEvent M (by positivity) hG fun v hv => (hflat v hv).2

/-- **Theorem 1 (`intro.tex:31-33`)**: Tight time-space lower bound for two-pass `n`-bit parity
learning. For any `n ≥ 12000`, every two-pass learning branching program of width at most
`2^(n² / 48000)` and pass length `T ≤ 2^(n / 3000)` succeeds with probability at most
`2^(-(n / 1000))`. -/
theorem theo_two_pass_parity_lower_bound {n T : ℕ} {V : Type*} [Finite V]
    (hn : 12000 ≤ n) (B : LearningBP 2 T V (Fin n → Bool) (Fin n → Bool))
    (hwidth : (Nat.card V : ℝ) ≤ (2 : ℝ) ^ (((n : ℝ) ^ 2) / 48000))
    (hT : (T : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 3000)) :
    B.successProb (parityMatrix n) ≤ (2 : ℝ) ^ (-((n : ℝ) / 1000)) := by
  have hnR : (12000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let k_ext : ℝ := (n : ℝ) / 3
  let ell_ext : ℝ := (n : ℝ) / 4
  let r_ext : ℝ := (n : ℝ) / 12
  let ell : ℝ := (n : ℝ) / 500
  let r_len : ℝ := (n : ℝ) / 3000
  have hM : IsL2Extractor (parityMatrix n) k_ext ell_ext r_ext :=
    parityMatrix_isL2Extractor n (by dsimp only [k_ext, ell_ext, r_ext]; linarith)
  have hw : (Nat.card V : ℝ) ≤ (2 : ℝ) ^ ((1 / 32 : ℝ) * k_ext * ell) := by
    convert hwidth using 2
    dsimp only [k_ext, ell]; ring
  have hsp := theo_two_pass_successProb (parityMatrix n) hM
    (by dsimp only [r_len]; linarith : 0 ≤ r_len)
    (le_min (by dsimp only [ell, ell_ext]; linarith) (by dsimp only [ell, k_ext]; linarith))
    (le_min (by dsimp only [r_len, r_ext]; linarith) (by dsimp only [r_len, ell]; linarith))
    B hw hT
  have hcardX : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ (n : ℝ) := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
      Real.rpow_natCast]
  rw [hcardX] at hsp
  have hterm2 : (2 : ℝ) ^ (50 * ell + 1) * ((2 : ℝ) ^ (n : ℝ))⁻¹ ≤
      (2 : ℝ) ^ (-(2 / 3 : ℝ) * ell) := by
    rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_add (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp only [ell]; linarith)
  calc B.successProb (parityMatrix n)
      ≤ (2 : ℝ) ^ (-(2 / 3 : ℝ) * ell) + (2 : ℝ) ^ (-(2 / 3 : ℝ) * ell) := by linarith
    _ = (2 : ℝ) ^ (-(2 / 3 : ℝ) * ell + 1) := by
        rw [Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]; ring
    _ ≤ (2 : ℝ) ^ (-((n : ℝ) / 1000)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp only [ell]; linarith)

/-- Unconditional non-degenerate joint-hypothesis witness for `theo_two_pass_main_result` and
`theo_two_pass_parity_lower_bound` on `n = 12000`, `T = 2`, and a non-trivial 2-state two-pass
branching program (`Fin 2`). -/
theorem two_pass_main_result_nonvacuous :
    ∃ (B : LearningBP 2 2 (Fin 2) (Fin 12000 → Bool) (Fin 12000 → Bool)),
      (Nat.card (Fin 2) : ℝ) ≤ (2 : ℝ) ^ (((12000 : ℝ) ^ 2) / 48000) ∧
      ((2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((12000 : ℝ) / 3000) ∧
      B.successProb (parityMatrix 12000) ≤ (2 : ℝ) ^ (-((12000 : ℝ) / 1000)) := by
  let B : LearningBP 2 2 (Fin 2) (Fin 12000 → Bool) (Fin 12000 → Bool) :=
    { start := 0
      step := fun _ _ v _ b => if b = 1 then v else 1 - v
      output := fun v i => decide (v = 1 ∧ i.val = 0) }
  have hw : (Nat.card (Fin 2) : ℝ) ≤ (2 : ℝ) ^ (((12000 : ℝ) ^ 2) / 48000) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fin]
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ (2 : ℝ) ^ (((12000 : ℝ) ^ 2) / 48000) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hT : ((2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((12000 : ℝ) / 3000) := by
    calc ((2 : ℕ) : ℝ) = (2 : ℝ) ^ (1 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ ((12000 : ℝ) / 3000) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  exact ⟨B, hw, hT, theo_two_pass_parity_lower_bound (by omega) B hw hT⟩

end

end Papers.arxiv_2310_08070
