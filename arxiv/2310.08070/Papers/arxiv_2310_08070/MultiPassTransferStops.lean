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

public import Papers.arxiv_2310_08070.MultiPassTransfer
public import Papers.arxiv_2310_08070.MultiPassStops
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Pass Transfer-Dependent Stopping Bounds (`arXiv:2310.08070`)

This module proves the two transfer-dependent stopping-rule bounds of Section 5.4
(`multi-pass-analysis.tex`) of Lyu–Tal–Wu–Yang (`arXiv:2310.08070`): significant-value stops
(`mp_stopSigVal_on_good_le`) and bias-counter (`cb`) overflow stops (`mp_stopCbOv_on_good_le`)
conditioned on a flat pass-`j` good suffix family `G`.

## Main results

- `mp_stopSigVal_on_good_le`: pass-`(j + 1)` significant-value stopping bound on `G`
  (`≤ (1 / 64) · 2^(-20 ℓ - j - 1)`).
- `mp_stopCbOv_on_good_le`: pass-`(j + 1)` bias-counter overflow bound on `G`
  (`≤ (1 / 64) · 2^(-20 ℓ - j - 1)`).
-/

namespace Papers.arxiv_2310_08070

public section

/-- Pass-`(j + 1)` significant-value stopping bound on a flat pass-`j` good suffix family `G`:
at most `(1 / 64) · 2^(-20 * ell - (j + 1))`. -/
theorem mp_stopSigVal_on_good_le {q T : ℕ} {V A X : Type*}
    [Finite V] [Fintype A] [Fintype X] [Nonempty A] [Nonempty X]
    (B : BridgedBP q T V A X) (M : A → X → ℤˣ)
    {k_ext r_ext ell ell_sigv r_len : ℝ}
    (hq : 2 ≤ q) (j : ℕ) (hj : j + 1 < q)
    (hr_ge1 : 1 ≤ r_len) (hr_ell : 3 * r_len + 12 ≤ ell)
    (hsigv_lo : ell * (100 : ℝ) ^ (3 ^ (q - 1)) ≤ ell_sigv)
    (hT : (T : ℝ) ≤ (2 : ℝ) ^ r_len)
    (G : ∀ i : Fin (T + 1), MPState V (mpChCap ell) (mpCbCap ell) j →
      X × (Fin (T - i.val) → A) → Prop)
    (hG_flat : ∀ i : Fin (T + 1), ∀ u' u : MPState V (mpChCap ell) (mpCbCap ell) j,
      0 < unifProb (fun p : X × (Fin T → A) =>
        mpUntruncSuffix B.step M k_ext r_ext ell ell_sigv j (by omega) i.val
          (Nat.le_of_lt_succ i.isLt) u' u p ∧
        G i u' (p.1, (streamSplitEquiv (Nat.le_of_lt_succ i.isLt) A p.2).2)) →
      linfNorm (condDistX (fun p : X × (Fin T → A) =>
        mpUntruncSuffix B.step M k_ext r_ext ell ell_sigv j (by omega) i.val
          (Nat.le_of_lt_succ i.isLt) u' u p ∧
        G i u' (p.1, (streamSplitEquiv (Nat.le_of_lt_succ i.isLt) A p.2).2))) ≤
        (2 : ℝ) ^ (mpEllGood ell j + 1) * (Fintype.card X : ℝ)⁻¹) :
    unifProb (fun p : X × (Fin T → A) =>
      ∃ i : Fin (T + 1), ∃ u : MPState V (mpChCap ell) (mpCbCap ell) (j + 1),
        mpReachFull B M k_ext r_ext ell ell_sigv (j + 1) hj i.val (Nat.le_of_lt_succ i.isLt) u p ∧
        l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j + 1) hj i.val
          (Nat.le_of_lt_succ i.isLt) u)) <
          (2 : ℝ) ^ (mpEllS ell (j + 1)) * (Fintype.card X : ℝ)⁻¹ ∧
        (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ≤
          condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j + 1) hj i.val
            (Nat.le_of_lt_succ i.isLt) u) p.1 ∧
        G i u.prevCur (p.1, (streamSplitEquiv (Nat.le_of_lt_succ i.isLt) A p.2).2)) ≤
      (1 / 64 : ℝ) * (2 : ℝ) ^ (-20 * ell - ((j + 1 : ℕ) : ℝ)) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hell_ge15 : 15 ≤ ell := by linarith
  have hT1_le : (T : ℝ) + 1 ≤ (2 : ℝ) ^ (r_len + 1) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one]
    have : (1 : ℝ) ≤ (2 : ℝ) ^ r_len := Real.one_le_rpow (by norm_num) (by linarith)
    linarith
  have hdom_sigv : 2 * mpEllS ell (j + 1) + mpEllGood ell j + 100 * ell + ((j + 1 : ℕ) : ℝ) + 10 ≤
      ell_sigv := by
    have h1 := mpEllFlat_dom hell_ge15 (j := j + 1) (by omega)
    simp only [Nat.add_sub_cancel] at h1
    have hflat_le : mpEllFlat ell (j + 1) ≤ ell_sigv := by
      refine le_trans ?_ hsigv_lo
      rw [mpEllFlat_eq]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      exact pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right (by omega) (by omega))
    linarith
  have hlayer : ∀ i : Fin (T + 1),
      unifProb (fun p : X × (Fin T → A) =>
        ∃ u : MPState V (mpChCap ell) (mpCbCap ell) (j + 1),
          mpReachFull B M k_ext r_ext ell ell_sigv (j + 1) hj i.val (Nat.le_of_lt_succ i.isLt) u p ∧
          l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j + 1) hj i.val
            (Nat.le_of_lt_succ i.isLt) u)) <
            (2 : ℝ) ^ (mpEllS ell (j + 1)) * (Fintype.card X : ℝ)⁻¹ ∧
          (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ≤
            condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j + 1) hj i.val
              (Nat.le_of_lt_succ i.isLt) u) p.1 ∧
          G i u.prevCur (p.1, (streamSplitEquiv (Nat.le_of_lt_succ i.isLt) A p.2).2)) ≤
        (2 : ℝ) ^ (-(ell_sigv - 2 * mpEllS ell (j + 1)) + mpEllGood ell j + 1) := by
    intro i
    let hi := Nat.le_of_lt_succ i.isLt
    let eSplit := streamSplitEquiv hi A
    let F : MPState V (mpChCap ell) (mpCbCap ell) j →
            MPState V (mpChCap ell) (mpCbCap ell) j → X × (Fin T → A) → Prop :=
      fun u' u p =>
        ∃ w' : MPState V (mpChCap ell) (mpCbCap ell) (j + 1),
          MPState.BridgeCompat B hj w' ∧ w'.prevCur = u' ∧ w'.prevFinal = u ∧
          mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j + 1) hj i.val hi w' p ∧
          l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j + 1) hj i.val
            hi w')) < (2 : ℝ) ^ (mpEllS ell (j + 1)) * (Fintype.card X : ℝ)⁻¹ ∧
          (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ≤
            condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j + 1) hj i.val
              hi w') p.1
    have hF_pref : ∀ u' u x a₁ a₂, (∀ t : Fin T, t.val < i.val → a₁ t = a₂ t) →
        (F u' u (x, a₁) ↔ F u' u (x, a₂)) := fun u' u x a₁ a₂ ha =>
      exists_congr fun w' => and_congr_right fun _ => and_congr_right fun _ =>
        and_congr_right fun _ => and_congr_left fun _ =>
          mpReachPassCore_prefix B.step M k_ext r_ext ell ell_sigv (j + 1) hj i.val hi w' x
            a₁ a₂ ha
    have hF_impl : ∀ u' u p, F u' u p →
        MPState.SameHistory u' u ∧
        mpUntruncPrefix B.step M k_ext r_ext ell ell_sigv j (by omega) i.val hi u' p := by
      rintro u' u p ⟨w', _, rfl, rfl, hrw, _, _⟩
      exact ⟨⟨rfl, rfl, rfl, rfl⟩,
        mpReachPassCore_implies_untruncPrefix B.step M k_ext r_ext ell ell_sigv j (by omega)
          i.val hi w'.prevCur p (mpReachPassCore_implies_prevCur B.step M k_ext r_ext ell ell_sigv
            j hj i.val hi w' p hrw)⟩
    have hF_bound : ∀ u' u : MPState V (mpChCap ell) (mpCbCap ell) j,
        MPState.BridgeCompat B (by omega) u' → u.IsFinalConsistent →
        unifProb (F u' u) ≤
          (2 : ℝ) ^ (-(ell_sigv - 2 * mpEllS ell (j + 1))) *
            unifProb (mpUntruncPrefix B.step M k_ext r_ext ell ell_sigv j (by omega)
              i.val hi u') := by
      intro u' u _ _
      set W := (Finset.univ : Finset (MPState V (mpChCap ell) (mpCbCap ell) (j + 1))).filter
        (fun w' => MPState.BridgeCompat B hj w' ∧ w'.prevCur = u' ∧ w'.prevFinal = u ∧
          l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j + 1) hj i.val
            hi w')) < (2 : ℝ) ^ (mpEllS ell (j + 1)) * (Fintype.card X : ℝ)⁻¹)
      have hW_sh : ∀ w₁ ∈ W, ∀ w₂ ∈ W, MPState.SameHistory w₁ w₂ := by
        intro w₁ hw₁ w₂ hw₂
        rcases (Finset.mem_filter.mp hw₁).2 with ⟨hb1, _, hpf1, _⟩
        rcases (Finset.mem_filter.mp hw₂).2 with ⟨hb2, _, hpf2, _⟩
        have hpf : w₁.prevFinal = w₂.prevFinal := hpf1.trans hpf2.symm
        have he : w₁.ends = w₂.ends := congrArg (·.curV) hpf
        have hech : w₁.endCh = w₂.endCh := congrArg (·.curCh) hpf
        have hecb : w₁.endCb = w₂.endCb := congrArg (·.curCb) hpf
        have hs : w₁.starts = w₂.starts := by
          funext t
          refine Fin.cases ?_ (fun t' => ?_) t
          · exact hb1.1.trans hb2.1.symm
          · rw [hb1.2 t', hb2.2 t', he]
        exact ⟨hs, he, hech, hecb⟩
      have hper_w : ∀ w' ∈ W,
          unifProb (fun p =>
            mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j + 1) hj i.val hi w' p ∧
            (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ≤
              condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j + 1) hj i.val
                hi w') p.1) ≤
          (2 : ℝ) ^ (-(ell_sigv - 2 * mpEllS ell (j + 1))) *
            unifProb (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j + 1) hj i.val
              hi w') := by
        intro w' hw'
        have hl2 := (Finset.mem_filter.mp hw').2.2.2.2
        set Rw := mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j + 1) hj i.val hi w'
        rw [unifProb_and_of_X_pred_massOf Rw
          (fun x => (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ≤ condDistX Rw x), mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (unifProb_nonneg _)
        have h1 := claim_v1_sig_value_stop (X := X) (j := 1) (ell_s := mpEllS ell (j + 1))
          (ell_sigv := ell_sigv) le_rfl (condDistX_nonneg _) (fun t => Fin.elim0 t)
          (fun t => Fin.elim0 t) (le_of_lt hl2) (fun t => Fin.elim0 t)
        have h1' : massOf (fun x : X =>
            (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ≤ condDistX Rw x ∨
            ∃ t : Fin (1 - 1),
              (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ≤ (Fin.elim0 t : X → ℝ) x)
            (condDistX Rw) ≤ (2 : ℝ) ^ (-(ell_sigv - 2 * mpEllS ell (j + 1))) := by
          have he : 2 * mpEllS ell (j + 1) - ell_sigv = -(ell_sigv - 2 * mpEllS ell (j + 1)) := by
            ring
          simpa only [Nat.cast_one, one_mul, he] using h1
        exact (massOf_mono (fun _ h => Or.inl h) (condDistX_nonneg _)).trans h1'
      have hsum_W : ∑ w' ∈ W,
          unifProb (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j + 1) hj i.val hi w') ≤
          unifProb (mpUntruncPrefix B.step M k_ext r_ext ell ell_sigv j (by omega)
            i.val hi u') := by
        rw [← unifProb_sum_disjoint W _ (fun w₁ hw₁ w₂ hw₂ hne p ⟨h1, h2⟩ =>
          hne (mpReachPassCore_disjoint B.step M k_ext r_ext ell ell_sigv (j + 1) hj
            i.val hi w₁ w₂ p (hW_sh w₁ hw₁ w₂ hw₂) h1 h2))]
        refine unifProb_mono fun p ⟨w', hw', hrw⟩ => ?_
        rw [← (Finset.mem_filter.mp hw').2.2.1]
        exact mpReachPassCore_implies_untruncPrefix B.step M k_ext r_ext ell ell_sigv j (by omega)
          i.val hi w'.prevCur p (mpReachPassCore_implies_prevCur B.step M k_ext r_ext ell ell_sigv
            j hj i.val hi w' p hrw)
      calc unifProb (F u' u)
          = unifProb (fun p => ∃ w' ∈ W,
              mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j + 1) hj i.val hi w' p ∧
              (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ≤
                condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j + 1) hj i.val
                  hi w') p.1) := by
            refine unifProb_congr fun p => ?_
            simp only [F, W, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨w', h1, h2, h3, h4, h5, h6⟩; exact ⟨w', ⟨h1, h2, h3, h5⟩, h4, h6⟩
            · rintro ⟨w', ⟨h1, h2, h3, h5⟩, h4, h6⟩; exact ⟨w', h1, h2, h3, h4, h5, h6⟩
        _ ≤ ∑ w' ∈ W, unifProb (fun p =>
              mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j + 1) hj i.val hi w' p ∧
              (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ≤
                condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j + 1) hj i.val
                  hi w') p.1) := unifProb_exists_le W _
        _ ≤ ∑ w' ∈ W, (2 : ℝ) ^ (-(ell_sigv - 2 * mpEllS ell (j + 1))) *
              unifProb (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j + 1) hj i.val hi w') :=
            Finset.sum_le_sum hper_w
        _ = (2 : ℝ) ^ (-(ell_sigv - 2 * mpEllS ell (j + 1))) * ∑ w' ∈ W,
              unifProb (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j + 1) hj i.val hi w') :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (2 : ℝ) ^ (-(ell_sigv - 2 * mpEllS ell (j + 1))) *
              unifProb (mpUntruncPrefix B.step M k_ext r_ext ell ell_sigv j (by omega)
                i.val hi u') :=
            mul_le_mul_of_nonneg_left hsum_W (Real.rpow_nonneg (by norm_num) _)
    set S₁ := @Finset.filter (MPState V (mpChCap ell) (mpCbCap ell) j)
      (fun u' => MPState.BridgeCompat B (by omega) u') (Classical.decPred _) Finset.univ
    set S₂ := @Finset.filter (MPState V (mpChCap ell) (mpCbCap ell) j)
      (fun u => u.IsFinalConsistent) (Classical.decPred _) Finset.univ
    have hcov : ∀ p, (∃ u : MPState V (mpChCap ell) (mpCbCap ell) (j + 1),
          mpReachFull B M k_ext r_ext ell ell_sigv (j + 1) hj i.val hi u p ∧
          l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j + 1) hj i.val
            hi u)) < (2 : ℝ) ^ (mpEllS ell (j + 1)) * (Fintype.card X : ℝ)⁻¹ ∧
          (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ≤
            condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j + 1) hj i.val
              hi u) p.1 ∧
          G i u.prevCur (p.1, (eSplit p.2).2)) →
        ∃ u' ∈ S₁, ∃ u ∈ S₂,
          mpReachFull B M k_ext r_ext ell ell_sigv j (by omega) T le_rfl u p ∧
          F u' u p ∧ G i u' (p.1, (eSplit p.2).2) := by
      rintro p ⟨w', ⟨hb, hf⟩, hns, hval, hG⟩
      rw [mpReachFullCore_succ_pass] at hf
      exact ⟨w'.prevCur, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb.prevCur⟩,
        w'.prevFinal, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨fun _ => rfl, fun _ => rfl,
          fun _ => rfl⟩⟩,
        ⟨hb.prevFinal, hf.1⟩, ⟨w', hb, rfl, rfl, hf.2, hns, hval⟩, hG⟩
    calc _ ≤ unifProb (fun p => ∃ u' ∈ S₁, ∃ u ∈ S₂,
              mpReachFull B M k_ext r_ext ell ell_sigv j (by omega) T le_rfl u p ∧
              F u' u p ∧ G i u' (p.1, (eSplit p.2).2)) := unifProb_mono hcov
      _ ≤ ∑ u' ∈ S₁, ∑ u ∈ S₂, unifProb (fun p =>
            mpReachFull B M k_ext r_ext ell ell_sigv j (by omega) T le_rfl u p ∧
            F u' u p ∧ G i u' (p.1, (eSplit p.2).2)) :=
          (unifProb_exists_le S₁ _).trans (Finset.sum_le_sum fun u' _ => unifProb_exists_le S₂ _)
      _ ≤ (2 : ℝ) ^ (-(ell_sigv - 2 * mpEllS ell (j + 1)) + mpEllGood ell j + 1) :=
          mpTransfer_on_good B M (k := ell_sigv - 2 * mpEllS ell (j + 1)) (ell_g := mpEllGood ell j)
            j (by omega) i.val hi (G i) (hG_flat i) F hF_pref hF_impl hF_bound
  calc _ = unifProb (fun p => ∃ i ∈ (Finset.univ : Finset (Fin (T + 1))),
            ∃ u : MPState V (mpChCap ell) (mpCbCap ell) (j + 1),
              mpReachFull B M k_ext r_ext ell ell_sigv (j + 1) hj i.val
                (Nat.le_of_lt_succ i.isLt) u p ∧
              l2Norm (condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j + 1) hj i.val
                (Nat.le_of_lt_succ i.isLt) u)) <
                (2 : ℝ) ^ (mpEllS ell (j + 1)) * (Fintype.card X : ℝ)⁻¹ ∧
              (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ≤
                condDistX (mpReachPassCore B.step M k_ext r_ext ell ell_sigv (j + 1) hj i.val
                  (Nat.le_of_lt_succ i.isLt) u) p.1 ∧
              G i u.prevCur (p.1, (streamSplitEquiv (Nat.le_of_lt_succ i.isLt) A p.2).2)) :=
          unifProb_congr fun _ => by simp
    _ ≤ ∑ _i : Fin (T + 1),
          (2 : ℝ) ^ (-(ell_sigv - 2 * mpEllS ell (j + 1)) + mpEllGood ell j + 1) :=
        (unifProb_exists_le Finset.univ _).trans (Finset.sum_le_sum fun i _ => hlayer i)
    _ = ((T : ℝ) + 1) *
          (2 : ℝ) ^ (-(ell_sigv - 2 * mpEllS ell (j + 1)) + mpEllGood ell j + 1) := by
        simp [Nat.cast_add, Nat.cast_one]
    _ ≤ (2 : ℝ) ^ (r_len + 1) *
          (2 : ℝ) ^ (-(ell_sigv - 2 * mpEllS ell (j + 1)) + mpEllGood ell j + 1) :=
        mul_le_mul_of_nonneg_right hT1_le (Real.rpow_nonneg (by norm_num) _)
    _ = (2 : ℝ) ^ (r_len + 1 - (ell_sigv - 2 * mpEllS ell (j + 1)) + mpEllGood ell j + 1) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    _ ≤ (2 : ℝ) ^ (-20 * ell - ((j + 1 : ℕ) : ℝ) - 6) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = (1 / 64 : ℝ) * (2 : ℝ) ^ (-20 * ell - ((j + 1 : ℕ) : ℝ)) := by
        rw [Real.rpow_sub (by norm_num)]; norm_num; ring

/-- Helper: coupling error bounds `hη_nh` and `hη_hi` for `mpCoupledPasses` at
`η₁ = (9 / 8) · 2^(-2 * r_len)`. -/
theorem mp_coupled_eta_bounds {q : ℕ} {r_ext ell ell_sigv r_len : ℝ}
    (hq : 2 ≤ q) (j : ℕ) (hj : j + 1 < q)
    (hr_ge1 : 1 ≤ r_len) (hr_rext : 4 * r_len ≤ r_ext) (hr_ell : 3 * r_len + 12 ≤ ell)
    (hsigv_lo : ell * (100 : ℝ) ^ (3 ^ (q - 1)) ≤ ell_sigv) :
    let η₁ := (9 / 8 : ℝ) * (2 : ℝ) ^ (-2 * r_len)
    (2 : ℝ) ^ (-r_ext) +
      ((j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * mpEllS ell j - ell_sigv) ≤ η₁ ∧
    ((j + 1 : ℕ) : ℝ) *
      (2 : ℝ) ^ (mpEllBias ell j + 2 * mpEllS ell j - ell_sigv) ≤ η₁ := by
  dsimp only
  have hell_ge15 : 15 ≤ ell := by linarith
  have hqR : ((j + 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast le_of_lt hj
  have hq_pow : (q : ℝ) ≤ (2 : ℝ) ^ (q : ℝ) := by
    calc (q : ℝ) ≤ ((2 ^ q : ℕ) : ℝ) := by exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
      _ = (2 : ℝ) ^ (q : ℝ) := by rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
  have h100_ge : (1000000 : ℝ) ≤ (100 : ℝ) ^ (3 ^ (q - 1)) := by
    calc (1000000 : ℝ) = (100 : ℝ) ^ 3 := by norm_num
      _ ≤ (100 : ℝ) ^ (3 ^ (q - 1)) :=
          pow_le_pow_right₀ (by norm_num) (by
            calc 3 = 3 ^ 1 := by norm_num
              _ ≤ 3 ^ (q - 1) := Nat.pow_le_pow_right (by omega) (by omega))
  have hsigv_big : 1000000 * ell ≤ ell_sigv := by nlinarith
  have hq_le_sigv : (q : ℝ) ≤ (1 / 4 : ℝ) * ell_sigv := by
    have htower := sixtyfour_q_pow_le_hundred_tower q hq
    have hq4 : (q : ℝ) ≤ 64 * (q : ℝ) ^ (4 * q) * (3 : ℝ) ^ (q - 1) := by
      have h2 : (1 : ℝ) ≤ (3 : ℝ) ^ (q - 1) := one_le_pow₀ (by norm_num)
      have h3 : (q : ℝ) ≤ (q : ℝ) ^ (4 * q) := by exact_mod_cast Nat.le_self_pow (by omega) q
      nlinarith
    nlinarith
  have hS_le : mpEllS ell j ≤ (1 / 100 : ℝ) * ell_sigv := by
    have h1 : mpEllS ell j ≤ mpEllS ell (q - 1) := mpEllS_mono (by linarith) (by omega)
    have h2 := mpEllS_eq_flat_div_100 ell (q - 1)
    rw [mpEllFlat_eq] at h2; linarith
  have hB_le := mpEllBias_le_half_S (by linarith : 0 ≤ ell) j
  constructor
  · have h1 : (2 : ℝ) ^ (-r_ext) ≤ (2 : ℝ) ^ (-2 * r_len) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h2 : ((j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * mpEllS ell j - ell_sigv) ≤
        (1 / 8 : ℝ) * (2 : ℝ) ^ (-2 * r_len) := by
      calc ((j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * mpEllS ell j - ell_sigv)
          ≤ (2 : ℝ) ^ (q : ℝ) * (2 : ℝ) ^ (2 * mpEllS ell j - ell_sigv) :=
            mul_le_mul_of_nonneg_right (hqR.trans hq_pow) (Real.rpow_nonneg (by norm_num) _)
        _ = (2 : ℝ) ^ ((q : ℝ) + 2 * mpEllS ell j - ell_sigv) := by
            rw [← Real.rpow_add (by norm_num)]; congr 1; ring
        _ ≤ (2 : ℝ) ^ (-2 * r_len - 3) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = (1 / 8 : ℝ) * (2 : ℝ) ^ (-2 * r_len) := by
            rw [Real.rpow_sub (by norm_num)]; norm_num; ring
    linarith
  · have h2nn : (0 : ℝ) ≤ (2 : ℝ) ^ (-2 * r_len) := Real.rpow_nonneg (by norm_num) _
    calc ((j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (mpEllBias ell j + 2 * mpEllS ell j - ell_sigv)
        ≤ (2 : ℝ) ^ (q : ℝ) * (2 : ℝ) ^ (mpEllBias ell j + 2 * mpEllS ell j - ell_sigv) :=
          mul_le_mul_of_nonneg_right (hqR.trans hq_pow) (Real.rpow_nonneg (by norm_num) _)
      _ = (2 : ℝ) ^ ((q : ℝ) + mpEllBias ell j + 2 * mpEllS ell j - ell_sigv) := by
          rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      _ ≤ (2 : ℝ) ^ (-2 * r_len) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ ≤ (9 / 8 : ℝ) * (2 : ℝ) ^ (-2 * r_len) := by linarith

/-- Pass-`(j + 1)` bias-counter (`cb`) overflow stopping bound on a flat pass-`j` good suffix
family `G` (`multi-pass-analysis.tex`, Section 5.4.4): at most
`(1 / 64) · 2^(-20 * ell - (j + 1))`. -/
theorem mp_stopCbOv_on_good_le {q T : ℕ} {V A X : Type*}
    [Fintype V] [Fintype A] [Fintype X] [Nonempty A] [Nonempty X]
    (B : BridgedBP q T V A X) (M : A → X → ℤˣ)
    {k_ext r_ext ell ell_sigv r_len : ℝ}
    (hq : 2 ≤ q) (j : ℕ) (hj : j + 1 < q)
    (hr_ge1 : 1 ≤ r_len) (hr_rext : 4 * r_len ≤ r_ext) (hr_ell : 3 * r_len + 12 ≤ ell)
    (hsigv_lo : ell * (100 : ℝ) ^ (3 ^ (q - 1)) ≤ ell_sigv)
    (hT : (T : ℝ) ≤ (2 : ℝ) ^ r_len)
    (G : ∀ i : Fin (T + 1), MPState V (mpChCap ell) (mpCbCap ell) j →
      X × (Fin (T - i.val) → A) → Prop)
    (hG_flat : ∀ i : Fin (T + 1), ∀ u' u : MPState V (mpChCap ell) (mpCbCap ell) j,
      0 < unifProb (fun p : X × (Fin T → A) =>
        mpUntruncSuffix B.step M k_ext r_ext ell ell_sigv j (by omega) i.val
          (Nat.le_of_lt_succ i.isLt) u' u p ∧
        G i u' (p.1, (streamSplitEquiv (Nat.le_of_lt_succ i.isLt) A p.2).2)) →
      linfNorm (condDistX (fun p : X × (Fin T → A) =>
        mpUntruncSuffix B.step M k_ext r_ext ell ell_sigv j (by omega) i.val
          (Nat.le_of_lt_succ i.isLt) u' u p ∧
        G i u' (p.1, (streamSplitEquiv (Nat.le_of_lt_succ i.isLt) A p.2).2))) ≤
        (2 : ℝ) ^ (mpEllGood ell j + 1) * (Fintype.card X : ℝ)⁻¹) :
    let hη := mp_coupled_eta_bounds hq j hj hr_ge1 hr_rext hr_ell hsigv_lo
    unifProb (fun p : X × (Fin T → A) =>
      ∃ i : Fin T, ∃ v' v_prev : MPState V (mpChCap ell) (mpCbCap ell) j,
        v_prev.IsFinalConsistent ∧
        mpReachFull B M k_ext r_ext ell ell_sigv j (by omega) T le_rfl v_prev p ∧
        (mpCoupledPasses B.step M (k_ext := k_ext) (r_ext := r_ext) (ell_sigv := ell_sigv)
          (by linarith) j hj hη.1 hη.2
          (MPState.liftStart v_prev (B.bridge ⟨j + 1, hj⟩ (v_prev.curV (Fin.last j))))
          (MPState.liftStart_isLayerZero _ _)).biasOverflowAt i v' p ∧
        G i.succ v' (p.1, (streamSplitEquiv (Nat.le_of_lt_succ i.succ.isLt) A p.2).2)) ≤
      (1 / 64 : ℝ) * (2 : ℝ) ^ (-20 * ell - ((j + 1 : ℕ) : ℝ)) := by
  classical
  dsimp only
  set η₁ : ℝ := (9 / 8 : ℝ) * (2 : ℝ) ^ (-2 * r_len)
  have hη := mp_coupled_eta_bounds hq j hj hr_ge1 hr_rext hr_ell hsigv_lo
  have hell_ge15 : 15 ≤ ell := by linarith
  rcases two_pass_pot_growth_bound hr_ge1 hT (by linarith : 2 * r_len ≤ r_ext) le_rfl with
    ⟨hη_lt, hRT_le16⟩
  set R : ℝ := ((1 / 2 : ℝ) + (2 : ℝ) ^ (-r_ext)) / ((1 / 2 : ℝ) - η₁)
  have hR_ge1 : 1 ≤ R := by
    dsimp only [R]; rw [one_le_div (sub_pos.mpr hη_lt)]
    have h1 : (0 : ℝ) ≤ (9 / 8 : ℝ) * (2 : ℝ) ^ (-2 * r_len) := by positivity
    have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (-r_ext) := Real.rpow_nonneg (by norm_num) _
    linarith
  let COf : MPState V (mpChCap ell) (mpCbCap ell) j →
      CoupledPasses T (MPState V (mpChCap ell) (mpCbCap ell) j)
        (MPState V (mpChCap ell) (mpCbCap ell) (j + 1)) A X M r_ext η₁ ell
        (mpEllBias ell (j + 1)) :=
    fun v_prev => mpCoupledPasses B.step M (k_ext := k_ext) (r_ext := r_ext)
      (ell_sigv := ell_sigv) (by linarith) j hj hη.1 hη.2
      (MPState.liftStart v_prev (B.bridge ⟨j + 1, hj⟩ (v_prev.curV (Fin.last j))))
      (MPState.liftStart_isLayerZero _ _)
  set k_cb : ℝ := mpEllBias ell (j + 1) - mpEllBias ell j - ell - 5
  have hstep : ∀ i : Fin T,
      unifProb (fun p : X × (Fin T → A) =>
        ∃ v' v_prev : MPState V (mpChCap ell) (mpCbCap ell) j,
          v_prev.IsFinalConsistent ∧
          mpReachFull B M k_ext r_ext ell ell_sigv j (by omega) T le_rfl v_prev p ∧
          (COf v_prev).biasOverflowAt i v' p ∧
          G i.succ v' (p.1, (streamSplitEquiv (Nat.le_of_lt_succ i.succ.isLt) A p.2).2)) ≤
        (2 : ℝ) ^ (-k_cb + mpEllGood ell j + 1) := by
    intro i
    let hi := Nat.le_of_lt_succ i.succ.isLt
    let eSplit := streamSplitEquiv hi A
    let F : MPState V (mpChCap ell) (mpCbCap ell) j →
            MPState V (mpChCap ell) (mpCbCap ell) j → X × (Fin T → A) → Prop :=
      fun v' v_prev p => v_prev.IsFinalConsistent ∧ (COf v_prev).biasOverflowAt i v' p
    have hF_pref : ∀ v' v_prev x a₁ a₂, (∀ t : Fin T, t.val < i.succ.val → a₁ t = a₂ t) →
        (F v' v_prev (x, a₁) ↔ F v' v_prev (x, a₂)) := by
      intro v' v_prev x a₁ a₂ ha
      have hai : a₁ i = a₂ i := ha i (Nat.lt_succ_self i.val)
      have hprev : ∀ t : Fin T, t.val < i.val → a₁ t = a₂ t :=
        fun t ht => ha t (Nat.lt_succ_of_lt ht)
      refine and_congr_right fun _ => ?_
      rw [CoupledPasses.biasOverflowAt_iff, CoupledPasses.biasOverflowAt_iff]
      refine exists_congr fun u => ?_
      have hr2 := (COf v_prev).reach₂_prefix i u x a₁ a₂ hprev
      have he1 : (COf v_prev).edgeReach₁ i ((COf v_prev).proj i.castSucc u) (a₁ i) (M (a₁ i) x)
            (x, a₁) ↔
          (COf v_prev).edgeReach₁ i ((COf v_prev).proj i.castSucc u) (a₂ i) (M (a₂ i) x)
            (x, a₂) := by
        rw [hai, mpCoupledPasses_edgeReach₁_iff, mpCoupledPasses_edgeReach₁_iff]
        refine and_congr_right fun _ => and_congr ?_ (by simp [hai])
        exact mpReachPassCore_prefix B.step M k_ext r_ext ell ell_sigv j (by omega) i.val
          (Nat.le_of_lt i.isLt) _ x a₁ a₂ hprev
      rw [hr2, he1]
      simp only [hai]
    have hF_impl : ∀ v' v_prev p, F v' v_prev p →
        MPState.SameHistory v' v_prev ∧
        mpUntruncPrefix B.step M k_ext r_ext ell ell_sigv j (by omega) i.succ.val hi v' p := by
      rintro v' v_prev p ⟨hc, hov⟩
      rw [CoupledPasses.biasOverflowAt_iff] at hov
      rcases hov with ⟨u, _, he1, hst, _, _, _⟩
      have hr1 : (COf v_prev).reach₁ i.succ v' p :=
        ((COf v_prev).reach₁_succ i v' p).mpr ⟨_, p.2 i, M (p.2 i) p.1, he1, hst⟩
      rw [mpCoupledPasses_reach₁_iff] at hr1
      rcases hr1 with ⟨hsh0, hrpass⟩
      have hsh_vp : MPState.SameHistory
          (MPState.liftStart v_prev (B.bridge ⟨j + 1, hj⟩ (v_prev.curV (Fin.last j)))).prevCur
          v_prev := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · funext t
          rw [MPState.prevCur_starts, MPState.liftStart_starts, Fin.snoc_castSucc]
        · funext t; exact hc.1 t
        · funext t; exact hc.2.1 t
        · funext t; exact hc.2.2 t
      exact ⟨mpSameHistory_trans (mpSameHistory_symm hsh0) hsh_vp,
        mpReachPassCore_implies_untruncPrefix B.step M k_ext r_ext ell ell_sigv j (by omega)
          i.succ.val hi v' p hrpass⟩
    have hF_bound : ∀ v' v_prev : MPState V (mpChCap ell) (mpCbCap ell) j,
        MPState.BridgeCompat B (by omega) v' → v_prev.IsFinalConsistent →
        unifProb (F v' v_prev) ≤
          (2 : ℝ) ^ (-k_cb) *
            unifProb (mpUntruncPrefix B.step M k_ext r_ext ell ell_sigv j (by omega)
              i.succ.val hi v') := by
      intro v' v_prev _ _
      have hcov := (COf v_prev).coro_multi_counter_overflow hη_lt le_rfl i v'
      have hRi : R ^ (i.val + 1) ≤ (2 : ℝ) ^ (4 : ℝ) := by
        calc R ^ (i.val + 1) ≤ R ^ T := pow_le_pow_right₀ hR_ge1 (Nat.succ_le_of_lt i.isLt)
          _ ≤ 16 := hRT_le16
          _ = (2 : ℝ) ^ (4 : ℝ) := by norm_num
      have hcb1 : ((COf v_prev).cb₁ i.succ v' : ℝ) ≤ mpEllBias ell j := by
        rw [mpCoupledPasses_cb₁_eq]
        exact (Nat.cast_le.mpr (Nat.le_of_lt_succ (v'.curCb (Fin.last j)).isLt)).trans
          (mpCbCap_le (by linarith) j)
      have hreach_le : unifProb ((COf v_prev).reach₁ i.succ v') ≤
          unifProb (mpUntruncPrefix B.step M k_ext r_ext ell ell_sigv j (by omega)
            i.succ.val hi v') :=
        unifProb_mono fun p hp => by
          rw [mpCoupledPasses_reach₁_iff] at hp
          exact mpReachPassCore_implies_untruncPrefix B.step M k_ext r_ext ell ell_sigv j (by omega)
            i.succ.val hi v' p hp.2
      calc unifProb (F v' v_prev)
          ≤ unifProb ((COf v_prev).biasOverflowAt i v') := unifProb_mono fun _ h => h.2
        _ ≤ R ^ (i.val + 1) *
              (2 : ℝ) ^ (((COf v_prev).cb₁ i.succ v' : ℝ) - mpEllBias ell (j + 1) + ell + 1) *
              unifProb ((COf v_prev).reach₁ i.succ v') := hcov
        _ ≤ (2 : ℝ) ^ (4 : ℝ) *
              (2 : ℝ) ^ (mpEllBias ell j - mpEllBias ell (j + 1) + ell + 1) *
              unifProb (mpUntruncPrefix B.step M k_ext r_ext ell ell_sigv j (by omega)
                i.succ.val hi v') := by
            refine mul_le_mul (mul_le_mul hRi
              (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
              (Real.rpow_nonneg (by norm_num) _) (by positivity))
              hreach_le (unifProb_nonneg _) (by positivity)
        _ = (2 : ℝ) ^ (-k_cb) *
              unifProb (mpUntruncPrefix B.step M k_ext r_ext ell ell_sigv j (by omega)
                i.succ.val hi v') := by
            rw [← Real.rpow_add (by norm_num)]; congr 2; dsimp only [k_cb]; ring
    set S₁ := @Finset.filter (MPState V (mpChCap ell) (mpCbCap ell) j)
      (fun u' => MPState.BridgeCompat B (by omega) u') (Classical.decPred _) Finset.univ
    set S₂ := @Finset.filter (MPState V (mpChCap ell) (mpCbCap ell) j)
      (fun u => u.IsFinalConsistent) (Classical.decPred _) Finset.univ
    have hcov : ∀ p, (∃ v' v_prev : MPState V (mpChCap ell) (mpCbCap ell) j,
          v_prev.IsFinalConsistent ∧
          mpReachFull B M k_ext r_ext ell ell_sigv j (by omega) T le_rfl v_prev p ∧
          (COf v_prev).biasOverflowAt i v' p ∧ G i.succ v' (p.1, (eSplit p.2).2)) →
        ∃ v' ∈ S₁, ∃ v_prev ∈ S₂,
          mpReachFull B M k_ext r_ext ell ell_sigv j (by omega) T le_rfl v_prev p ∧
          F v' v_prev p ∧ G i.succ v' (p.1, (eSplit p.2).2) := by
      rintro p ⟨v', v_prev, hc, hrf, hov, hG⟩
      have hsh := (hF_impl v' v_prev p ⟨hc, hov⟩).1
      exact ⟨v', Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hrf.1.of_sameHistory (mpSameHistory_symm hsh)⟩,
        v_prev, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, hrf, ⟨hc, hov⟩, hG⟩
    calc _ ≤ unifProb (fun p => ∃ v' ∈ S₁, ∃ v_prev ∈ S₂,
              mpReachFull B M k_ext r_ext ell ell_sigv j (by omega) T le_rfl v_prev p ∧
              F v' v_prev p ∧ G i.succ v' (p.1, (eSplit p.2).2)) := unifProb_mono hcov
      _ ≤ ∑ v' ∈ S₁, ∑ v_prev ∈ S₂, unifProb (fun p =>
            mpReachFull B M k_ext r_ext ell ell_sigv j (by omega) T le_rfl v_prev p ∧
            F v' v_prev p ∧ G i.succ v' (p.1, (eSplit p.2).2)) :=
          (unifProb_exists_le S₁ _).trans (Finset.sum_le_sum fun v' _ => unifProb_exists_le S₂ _)
      _ ≤ (2 : ℝ) ^ (-k_cb + mpEllGood ell j + 1) :=
          mpTransfer_on_good B M (k := k_cb) (ell_g := mpEllGood ell j) j (by omega) i.succ.val hi
            (G i.succ) (hG_flat i.succ) F hF_pref hF_impl hF_bound
  have hS_big : 10000 * ell ≤ mpEllS ell (j + 1) := by
    rw [mpEllS_eq]
    have hge : (10000 : ℝ) ≤ (100 : ℝ) ^ (3 ^ (j + 1) - 1) := by
      calc (10000 : ℝ) = (100 : ℝ) ^ 2 := by norm_num
        _ ≤ (100 : ℝ) ^ (3 ^ (j + 1) - 1) := pow_le_pow_right₀ (by norm_num) (by
            have : 3 ≤ 3 ^ (j + 1) := by
              calc 3 = 3 ^ 1 := by norm_num
                _ ≤ 3 ^ (j + 1) := Nat.pow_le_pow_right (by omega) (by omega)
            omega)
    nlinarith
  have hj_le_S : ((j + 1 : ℕ) : ℝ) ≤ (1 / 10 : ℝ) * mpEllS ell (j + 1) := by
    have hnat : j + 1 ≤ 3 ^ (j + 1) - 1 := by
      have hstep' : ∀ n : ℕ, n + 1 ≤ 3 ^ n := by
        intro n; induction n with
        | zero => norm_num
        | succ k ihk => rw [pow_succ]; omega
      have := hstep' (j + 1); omega
    have hpow : j + 1 ≤ 100 ^ (3 ^ (j + 1) - 1) :=
      hnat.trans (Nat.le_of_lt (Nat.lt_pow_self (by omega : 1 < 100)))
    have hR : ((j + 1 : ℕ) : ℝ) ≤ (100 : ℝ) ^ (3 ^ (j + 1) - 1) := by exact_mod_cast hpow
    rw [mpEllS_eq]
    nlinarith
  have hgood_dom := mpEllBias_succ_sub_good_ge hell_ge15 j
  calc _ = unifProb (fun p => ∃ i ∈ (Finset.univ : Finset (Fin T)),
            ∃ v' v_prev : MPState V (mpChCap ell) (mpCbCap ell) j,
              v_prev.IsFinalConsistent ∧
              mpReachFull B M k_ext r_ext ell ell_sigv j (by omega) T le_rfl v_prev p ∧
              (COf v_prev).biasOverflowAt i v' p ∧
              G i.succ v' (p.1, (streamSplitEquiv (Nat.le_of_lt_succ i.succ.isLt) A p.2).2)) :=
          unifProb_congr fun _ => by simp only [Finset.mem_univ, true_and, COf]
    _ ≤ ∑ _i : Fin T, (2 : ℝ) ^ (-k_cb + mpEllGood ell j + 1) :=
        (unifProb_exists_le Finset.univ _).trans (Finset.sum_le_sum fun i _ => hstep i)
    _ = (T : ℝ) * (2 : ℝ) ^ (-k_cb + mpEllGood ell j + 1) := by simp
    _ ≤ (2 : ℝ) ^ r_len * (2 : ℝ) ^ (-k_cb + mpEllGood ell j + 1) :=
        mul_le_mul_of_nonneg_right hT (Real.rpow_nonneg (by norm_num) _)
    _ = (2 : ℝ) ^ (r_len - k_cb + mpEllGood ell j + 1) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    _ ≤ (2 : ℝ) ^ (-20 * ell - ((j + 1 : ℕ) : ℝ) - 6) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        dsimp only [k_cb]
        linarith
    _ = (1 / 64 : ℝ) * (2 : ℝ) ^ (-20 * ell - ((j + 1 : ℕ) : ℝ)) := by
        rw [Real.rpow_sub (by norm_num)]; norm_num; ring

end

end Papers.arxiv_2310_08070
