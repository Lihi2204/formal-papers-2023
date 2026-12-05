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

public import Papers.arxiv_2310_08070.MultiPassMain
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Pass Main Result and Constant-Pass Parity Lower Bound (`arXiv:2310.08070`)

This module exports the main `q`-pass learning lower bound for `L₂`-extractors
(`multi-pass-stop-rules.tex`, Theorem 6 / `theo:multi-pass-main-result`), its success-probability
corollary, the unconditional tight constant-pass parity learning lower bound (`intro.tex`,
Theorem 2) with explicit constant `C = 2000`, and an unconditional non-degenerate joint-hypothesis
witness.

## Main results

- `theo_multi_pass_main_result`: main `q`-pass learning lower bound for any `L₂`-extractor
  (`multi-pass-stop-rules.tex`, Theorem 6 / `theo:multi-pass-main-result`).
- `theo_multi_pass_successProb`: success-probability upper bound corollary.
- `theo_multi_pass_parity_lower_bound_explicit`: explicit `C = 2000` constant-pass parity lower
  bound (`intro.tex`, Theorem 2).
- `theo_multi_pass_parity_lower_bound`: existential-constant form of Theorem 2 (`intro.tex`).
- `multi_pass_main_result_nonvacuous`: unconditional non-degenerate joint-hypothesis witness.
-/

namespace Papers.arxiv_2310_08070

public section

/-- **Theorem 6 (`multi-pass-stop-rules.tex:46-68`, `theo:multi-pass-main-result`)**:
For any `q ≥ 1` and any `(k_ext, ℓ_ext, r_ext)`-`L₂`-extractor `M`, every `q`-pass learning
branching program of width `≤ 2^(k_ext · ℓ / (8 · q^(4 q)))` and pass length `T ≤ 2^r_len`
admits a good event `G` failing with probability `≤ 2^(-(ℓ / 2^q))` such that every reachable
final vertex conditioned on `G` satisfies
`‖ℙ_{x | (v₀ ⇝ v) ∧ G}‖_∞ ≤ 2^(100^(3^(q-1)) · ℓ + 1) · |X|⁻¹` and
`‖ℙ_{x | (v₀ ⇝ v) ∧ G}‖₂ ≤ 2^(100^(3^(q-1)-1) · ℓ + 1) · |X|⁻¹`. -/
theorem theo_multi_pass_main_result {q T : ℕ} {V A X : Type*}
    [Finite V] [Fintype A] [Fintype X] [Nonempty A] [Nonempty X]
    (hq : 1 ≤ q) (M : A → X → ℤˣ) {k_ext ell_ext r_ext ell r_len : ℝ}
    (hM : IsL2Extractor M k_ext ell_ext r_ext)
    (hr_ge1 : 1 ≤ r_len)
    (hell_le : ell ≤ min ell_ext k_ext / (10 * (100 : ℝ) ^ (3 ^ (q - 1)) * (q : ℝ)))
    (hr_le : r_len ≤ min ((1 / 4 : ℝ) * r_ext) (ell / 3 - 4))
    (B : LearningBP q T V A X)
    (hwidth : (Nat.card V : ℝ) ≤ (2 : ℝ) ^ (k_ext * ell / (8 * (q : ℝ) ^ (4 * q))))
    (hT : (T : ℝ) ≤ (2 : ℝ) ^ r_len) :
    ∃ G : X × (Fin T → A) → Prop,
      unifProb (fun p => ¬ G p) ≤ (2 : ℝ) ^ (-(ell / (2 : ℝ) ^ q)) ∧
      ∀ v : V,
        0 < unifProb (fun p : X × (Fin T → A) => B.finalVertex M p.1 p.2 = v ∧ G p) →
        linfNorm (condDistX (fun p : X × (Fin T → A) => B.finalVertex M p.1 p.2 = v ∧ G p)) ≤
          (2 : ℝ) ^ ((100 : ℝ) ^ (3 ^ (q - 1)) * ell + 1) * (Fintype.card X : ℝ)⁻¹ ∧
        l2Norm (condDistX (fun p : X × (Fin T → A) => B.finalVertex M p.1 p.2 = v ∧ G p)) ≤
          (2 : ℝ) ^ ((100 : ℝ) ^ (3 ^ (q - 1) - 1) * ell + 1) * (Fintype.card X : ℝ)⁻¹ := by
  have hr_ell : 3 * r_len + 12 ≤ ell := by
    have : r_len ≤ ell / 3 - 4 := hr_le.trans (min_le_right _ _)
    linarith
  have hr_rext : 4 * r_len ≤ r_ext := by
    have : r_len ≤ (1 / 4 : ℝ) * r_ext := hr_le.trans (min_le_left _ _)
    linarith
  have hden_pos : (0 : ℝ) < 10 * (100 : ℝ) ^ (3 ^ (q - 1)) * (q : ℝ) := by positivity
  have hprod_le : 10 * (q : ℝ) * (100 : ℝ) ^ (3 ^ (q - 1)) * ell ≤ min ell_ext k_ext := by
    have h1 := (le_div_iff₀ hden_pos).mp hell_le
    linarith
  have hellext_ge : 10 * (q : ℝ) * (100 : ℝ) ^ (3 ^ (q - 1)) * ell ≤ ell_ext :=
    hprod_le.trans (min_le_left _ _)
  have hk_ext : 10 * (q : ℝ) * (100 : ℝ) ^ (3 ^ (q - 1)) * ell ≤ k_ext :=
    hprod_le.trans (min_le_right _ _)
  by_cases hq1 : q = 1
  · subst hq1
    simp only [Nat.sub_self, pow_zero, pow_one, Nat.cast_one, mul_one] at *
    have hwidth1 : (Nat.card V : ℝ) ≤ (2 : ℝ) ^ ((1 / 8 : ℝ) * k_ext * ell) := by
      refine hwidth.trans (le_of_eq ?_)
      congr 1; ring
    rcases theo_GRT_extractor_general M hM (by linarith : 1 ≤ ell) (by linarith)
        (Or.inl (by linarith)) (by linarith)
        (max_le (by linarith) (max_le (by linarith) (by linarith))) B hwidth1 hT with
      ⟨G, hG, hflat⟩
    refine ⟨G, hG.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)),
      fun v hv => ?_⟩
    rcases hflat v hv with ⟨hl2, hlinf⟩
    refine ⟨hlinf.trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
        (inv_nonneg.mpr (Nat.cast_nonneg _))), ?_⟩
    simpa only [one_mul] using hl2
  · have hq2 : 2 ≤ q := by omega
    let _ : Fintype V := Fintype.ofFinite V
    have hcardV : (Fintype.card V : ℝ) ≤ (2 : ℝ) ^ (k_ext * ell / (8 * (q : ℝ) ^ (4 * q))) := by
      rwa [Nat.card_eq_fintype_card] at hwidth
    set ell_sigv : ℝ := ell * (100 : ℝ) ^ (3 ^ (q - 1))
    set Bb := BridgedBP.ofLearningBP B
    have hsigv_hi : 10 * (q : ℝ) * ell_sigv ≤ ell_ext := by
      dsimp only [ell_sigv]; linarith
    have hfail := theo_multi_pass_bridged M hM q T V Bb ell ell_sigv r_len hq2 hr_ge1 hr_rext
      hr_ell le_rfl hsigv_hi hk_ext hcardV hT
    refine ⟨mpGoodEvent Bb M k_ext r_ext ell ell_sigv hq, hfail, fun v hv => ?_⟩
    have hv_b : 0 < unifProb (fun p : X × (Fin T → A) =>
        Bb.finalVertex M p.1 p.2 = v ∧ mpGoodEvent Bb M k_ext r_ext ell ell_sigv hq p) := by
      have hc : unifProb (fun p : X × (Fin T → A) =>
            Bb.finalVertex M p.1 p.2 = v ∧ mpGoodEvent Bb M k_ext r_ext ell ell_sigv hq p) =
          unifProb (fun p : X × (Fin T → A) =>
            B.finalVertex M p.1 p.2 = v ∧ mpGoodEvent Bb M k_ext r_ext ell ell_sigv hq p) :=
        unifProb_congr fun p => by rw [BridgedBP.ofLearningBP_finalVertex]
      rwa [hc]
    have hfb := mpGoodEvent_flat_bounds Bb M hq2 (by linarith) le_rfl v hv_b
    have hcd_eq : condDistX (fun p : X × (Fin T → A) =>
          Bb.finalVertex M p.1 p.2 = v ∧ mpGoodEvent Bb M k_ext r_ext ell ell_sigv hq p) =
        condDistX (fun p : X × (Fin T → A) =>
          B.finalVertex M p.1 p.2 = v ∧ mpGoodEvent Bb M k_ext r_ext ell ell_sigv hq p) :=
      condDistX_congr fun p => by rw [BridgedBP.ofLearningBP_finalVertex]
    rw [hcd_eq] at hfb
    refine ⟨?_, ?_⟩
    · refine hfb.2.trans (le_of_eq ?_)
      congr 2; ring
    · refine hfb.1.trans (le_of_eq ?_)
      congr 2; rw [mpEllS_eq]; ring

/-- Success-probability corollary of `theo_multi_pass_main_result`. -/
theorem theo_multi_pass_successProb {q T : ℕ} {V A X : Type*}
    [Finite V] [Fintype A] [Fintype X] [Nonempty A] [Nonempty X]
    (hq : 1 ≤ q) (M : A → X → ℤˣ) {k_ext ell_ext r_ext ell r_len : ℝ}
    (hM : IsL2Extractor M k_ext ell_ext r_ext)
    (hr_ge1 : 1 ≤ r_len)
    (hell_le : ell ≤ min ell_ext k_ext / (10 * (100 : ℝ) ^ (3 ^ (q - 1)) * (q : ℝ)))
    (hr_le : r_len ≤ min ((1 / 4 : ℝ) * r_ext) (ell / 3 - 4))
    (B : LearningBP q T V A X)
    (hwidth : (Nat.card V : ℝ) ≤ (2 : ℝ) ^ (k_ext * ell / (8 * (q : ℝ) ^ (4 * q))))
    (hT : (T : ℝ) ≤ (2 : ℝ) ^ r_len) :
    B.successProb M ≤
      (2 : ℝ) ^ (-(ell / (2 : ℝ) ^ q)) +
        (2 : ℝ) ^ ((100 : ℝ) ^ (3 ^ (q - 1)) * ell + 1) * (Fintype.card X : ℝ)⁻¹ := by
  rcases theo_multi_pass_main_result hq M hM hr_ge1 hell_le hr_le B hwidth hT with ⟨G, hG, hflat⟩
  exact B.successProb_le_of_goodEvent M (by positivity) hG fun v hv => (hflat v hv).1

/-- Explicit-constant form of Theorem 2 (`intro.tex:37-39`) with universal constant `C = 2000`:
for every `q ≥ 2` and every `n : ℕ`, letting `c_q = 2000 · 100^(3^q)`, any `q`-pass branching
program for `n`-bit parity learning of width at most `2^(n² / c_q)` and length `T ≤ exp(n / c_q)`
succeeds with probability at most `2^(-(n / c_q))`. -/
theorem theo_multi_pass_parity_lower_bound_explicit (q : ℕ) (hq : 2 ≤ q) :
    let c_q : ℝ := 2000 * (100 : ℝ) ^ (3 ^ q)
    ∀ {n T : ℕ} {V : Type*} [Finite V]
      (B : LearningBP q T V (Fin n → Bool) (Fin n → Bool)),
      (Nat.card V : ℝ) ≤ (2 : ℝ) ^ (((n : ℝ) ^ 2) / c_q) →
      (T : ℝ) ≤ Real.exp ((n : ℝ) / c_q) →
      B.successProb (parityMatrix n) ≤ (2 : ℝ) ^ (-((n : ℝ) / c_q)) := by
  dsimp only
  set c_q : ℝ := 2000 * (100 : ℝ) ^ (3 ^ q)
  have hcq_pos : 0 < c_q := by positivity
  have h3pow : 3 ^ q = 3 * 3 ^ (q - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have h100_cube : (100 : ℝ) ^ (3 ^ q) =
      (100 : ℝ) ^ (3 ^ (q - 1)) * (100 : ℝ) ^ (3 ^ (q - 1)) * (100 : ℝ) ^ (3 ^ (q - 1)) := by
    rw [← pow_add, ← pow_add, h3pow]; congr 1; omega
  have h100_ge : (1000000 : ℝ) ≤ (100 : ℝ) ^ (3 ^ (q - 1)) := by
    calc (1000000 : ℝ) = (100 : ℝ) ^ 3 := by norm_num
      _ ≤ (100 : ℝ) ^ (3 ^ (q - 1)) :=
          pow_le_pow_right₀ (by norm_num) (by
            calc 3 = 3 ^ 1 := by norm_num
              _ ≤ 3 ^ (q - 1) := Nat.pow_le_pow_right (by omega) (by omega))
  have hcq_ge4 : 4 ≤ c_q := by
    have : (1 : ℝ) ≤ (100 : ℝ) ^ (3 ^ q) := one_le_pow₀ (by norm_num)
    dsimp only [c_q]; linarith
  intro n T V _ B hwidth hT
  have hcardX : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ (n : ℝ) := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
      Real.rpow_natCast]
  by_cases hT1 : T ≤ 1
  · by_cases hn0 : n = 0
    · subst hn0
      simp only [Nat.cast_zero, zero_div, neg_zero, Real.rpow_zero]
      rw [LearningBP.successProb_eq]
      exact unifProb_le_one _
    · by_cases hn1 : n = 1
      · subst hn1
        have hw_lt2 : (Nat.card V : ℝ) < 2 := by
          refine hwidth.trans_lt ?_
          calc (2 : ℝ) ^ (((1 : ℕ) : ℝ) ^ 2 / c_q)
              < (2 : ℝ) ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
                (by rw [Nat.cast_one, one_pow, div_lt_one hcq_pos]; linarith)
            _ = 2 := Real.rpow_one 2
        have hcard_le1 : Nat.card V ≤ 1 := by
          have hlt2 : Nat.card V < 2 := by exact_mod_cast hw_lt2
          omega
        have hsub : Subsingleton V := Finite.card_le_one_iff_subsingleton.mp hcard_le1
        have hconst : ∀ p₁ p₂ : (Fin 1 → Bool) × (Fin T → Fin 1 → Bool),
            B.output (B.finalVertex (parityMatrix 1) p₁.1 p₁.2) =
              B.output (B.finalVertex (parityMatrix 1) p₂.1 p₂.2) := fun _ _ =>
          congrArg B.output (hsub.elim _ _)
        let x₀ : Fin 1 → Bool := B.output (B.finalVertex (parityMatrix 1) (fun _ => false)
          (fun _ _ => false))
        have hsp_le : B.successProb (parityMatrix 1) ≤ (2 : ℝ) ^ (-1 : ℝ) := by
          rw [LearningBP.successProb_eq]
          have hc : unifProb (fun p : (Fin 1 → Bool) × (Fin T → Fin 1 → Bool) =>
                B.eval (parityMatrix 1) p.1 p.2 = p.1) =
              unifProb (fun p : (Fin 1 → Bool) × (Fin T → Fin 1 → Bool) => x₀ = p.1) :=
            unifProb_congr fun p => by
              rw [LearningBP.eval_eq, hconst p (fun _ => false, fun _ _ => false)]
          rw [hc, unifProb_fst (E₁ := fun x : Fin 1 → Bool => x₀ = x), unifProb_eq_card_div]
          have hfilt : (Finset.univ.filter (fun x : Fin 1 → Bool => x₀ = x)).card = 1 := by
            have heq : Finset.univ.filter (fun x : Fin 1 → Bool => x₀ = x) = {x₀} := by
              ext x; simp [eq_comm]
            rw [heq, Finset.card_singleton]
          rw [hfilt, hcardX]; norm_num
        exact hsp_le.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
          rw [Nat.cast_one, neg_le_neg_iff, div_le_one hcq_pos]; linarith))
      · have hn2 : 2 ≤ n := by omega
        have hsp_le : B.successProb (parityMatrix n) ≤ (2 : ℝ) ^ (-(n : ℝ) + 1) := by
          classical
          let _ : Fintype V := Fintype.ofFinite V
          by_cases hT0 : T = 0
          · subst hT0
            have hconst : ∀ p₁ p₂ : (Fin n → Bool) × (Fin 0 → Fin n → Bool),
                B.finalVertex (parityMatrix n) p₁.1 p₁.2 =
                  B.finalVertex (parityMatrix n) p₂.1 p₂.2 := fun p₁ p₂ => by
              rw [← BridgedBP.ofLearningBP_finalVertex, ← BridgedBP.ofLearningBP_finalVertex]
              have h := (BridgedBP.ofLearningBP B).finalVertex_congr_label (parityMatrix n)
                p₁.1 p₂.1 p₁.2 (fun t => Fin.elim0 t)
              exact h.trans (by congr 1; funext t; exact Fin.elim0 t)
            let x₀ := B.output (B.finalVertex (parityMatrix n) (fun _ => false)
              (fun t => Fin.elim0 t))
            rw [LearningBP.successProb_eq]
            have hc : unifProb (fun p : (Fin n → Bool) × (Fin 0 → Fin n → Bool) =>
                  B.eval (parityMatrix n) p.1 p.2 = p.1) =
                unifProb (fun p : (Fin n → Bool) × (Fin 0 → Fin n → Bool) => x₀ = p.1) :=
              unifProb_congr fun p => by
                rw [LearningBP.eval_eq, hconst p (fun _ => false, fun t => Fin.elim0 t)]
            rw [hc, unifProb_fst (E₁ := fun x : Fin n → Bool => x₀ = x), unifProb_eq_card_div]
            have hfilt : (Finset.univ.filter (fun x : Fin n → Bool => x₀ = x)).card = 1 := by
              have heq : Finset.univ.filter (fun x : Fin n → Bool => x₀ = x) = {x₀} := by
                ext x; simp [eq_comm]
              rw [heq, Finset.card_singleton]
            rw [hfilt, Nat.cast_one, hcardX, one_div, ← Real.rpow_neg (by norm_num)]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          · have hT1' : T = 1 := by omega
            subst hT1'
            rw [LearningBP.successProb_eq]
            have heval_eq : unifProb (fun p : (Fin n → Bool) × (Fin 1 → Fin n → Bool) =>
                  B.eval (parityMatrix n) p.1 p.2 = p.1) =
                unifProb (fun p : (Fin n → Bool) × (Fin 1 → Fin n → Bool) =>
                  B.output (B.finalVertex (parityMatrix n) p.1 p.2) = p.1) :=
              unifProb_congr fun _ => by rw [LearningBP.eval_eq]
            rw [heval_eq, ← unifProb_equiv (Equiv.prodComm _ _), unifProb_prod]
            refine (unifExpect_mono fun as => ?_).trans (le_of_eq (unifExpect_const _))
            have hcard_le2 : ((Finset.univ.filter (fun x : Fin n → Bool =>
                  B.output (B.finalVertex (parityMatrix n) x as) = x)).card : ℝ) ≤ 2 := by
              have hsub : Finset.univ.filter (fun x : Fin n → Bool =>
                    B.output (B.finalVertex (parityMatrix n) x as) = x) ⊆
                  (Finset.univ.filter (fun x : Fin n → Bool =>
                    B.output (B.finalVertex (parityMatrix n) x as) = x ∧
                    parityMatrix n (as 0) x = (1 : ℤˣ))) ∪
                  (Finset.univ.filter (fun x : Fin n → Bool =>
                    B.output (B.finalVertex (parityMatrix n) x as) = x ∧
                    parityMatrix n (as 0) x = (-1 : ℤˣ))) := by
                intro x hx
                have hxp := (Finset.mem_filter.mp hx).2
                rcases Int.units_eq_one_or (parityMatrix n (as 0) x) with h1 | h1
                · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxp, h1⟩)
                · exact Finset.mem_union_right _
                    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxp, h1⟩)
              have hc1 : ∀ b : ℤˣ, (Finset.univ.filter (fun x : Fin n → Bool =>
                    B.output (B.finalVertex (parityMatrix n) x as) = x ∧
                    parityMatrix n (as 0) x = b)).card ≤ 1 := by
                intro b
                refine Finset.card_le_one.mpr fun x₁ hx₁ x₂ hx₂ => ?_
                rcases (Finset.mem_filter.mp hx₁).2 with ⟨ho1, hb1⟩
                rcases (Finset.mem_filter.mp hx₂).2 with ⟨ho2, hb2⟩
                rw [← ho1, ← ho2]
                congr 1
                rw [← BridgedBP.ofLearningBP_finalVertex, ← BridgedBP.ofLearningBP_finalVertex]
                refine (BridgedBP.ofLearningBP B).finalVertex_congr_label (parityMatrix n)
                  x₁ x₂ as fun t => ?_
                rw [Fin.eq_zero t, hb1, hb2]
              have hnat : (Finset.univ.filter (fun x : Fin n → Bool =>
                    B.output (B.finalVertex (parityMatrix n) x as) = x)).card ≤ 2 :=
                (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by
                  have := hc1 1; have := hc1 (-1); omega))
              exact_mod_cast hnat
            rw [unifProb_eq_card_div, hcardX]
            calc ((Finset.univ.filter (fun x : Fin n → Bool =>
                    B.output (B.finalVertex (parityMatrix n) x as) = x)).card : ℝ) /
                  (2 : ℝ) ^ (n : ℝ)
                ≤ 2 / (2 : ℝ) ^ (n : ℝ) :=
                  div_le_div_of_nonneg_right hcard_le2 (by positivity)
              _ = (2 : ℝ) ^ (-(n : ℝ) + 1) := by
                  rw [div_eq_mul_inv, ← Real.rpow_neg (by norm_num),
                    Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]; ring
        refine hsp_le.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
        have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        have hdiv : (n : ℝ) / c_q ≤ (n : ℝ) / 4 :=
          div_le_div_of_nonneg_left (by linarith) (by norm_num) hcq_ge4
        linarith
  · -- Case `2 ≤ T`: `2 ≤ T ≤ exp(n / c_q)` forces `n ≥ (log 2) * c_q`, so Theorem 6 applies!
    have hTge2 : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (show 2 ≤ T by omega)
    have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have hn_div_cq : (0.69 : ℝ) ≤ (n : ℝ) / c_q := by
      have h1 : Real.log 2 ≤ (n : ℝ) / c_q := by
        have hexp : Real.exp (Real.log 2) ≤ Real.exp ((n : ℝ) / c_q) := by
          rw [Real.exp_log (by norm_num)]; linarith
        exact Real.exp_le_exp.mp hexp
      linarith
    have htower := sixtyfour_q_pow_le_hundred_tower q hq
    have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hq_le_q4q : (q : ℝ) ≤ (q : ℝ) ^ (4 * q) := by exact_mod_cast Nat.le_self_pow (by omega) q
    have h3_ge1 : (1 : ℝ) ≤ (3 : ℝ) ^ (q - 1) := one_le_pow₀ (by norm_num)
    have hq4q_le_100 : 64 * (q : ℝ) ^ (4 * q) ≤ (100 : ℝ) ^ (3 ^ (q - 1)) := by
      have hpos : (0 : ℝ) ≤ 64 * (q : ℝ) ^ (4 * q) := by positivity
      nlinarith only [htower, h3_ge1, hpos]
    have hq_le_100 : (q : ℝ) ≤ (100 : ℝ) ^ (3 ^ (q - 1)) := by
      nlinarith only [hq_le_q4q, hq4q_le_100, hqR]
    have h2q_le_100 : (2 : ℝ) ^ q ≤ (100 : ℝ) ^ (3 ^ (q - 1)) := by
      have hnat : 2 ^ q ≤ 64 * q ^ (4 * q) := by
        have h1 : 2 ^ q ≤ q ^ q := Nat.pow_le_pow_left hq q
        have h2 : q ^ q ≤ q ^ (4 * q) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hR : (2 : ℝ) ^ q ≤ 64 * (q : ℝ) ^ (4 * q) := by exact_mod_cast hnat
      linarith
    set k_ext : ℝ := (n : ℝ) / 3
    set ell_ext : ℝ := (n : ℝ) / 4
    set r_ext : ℝ := (n : ℝ) / 12
    set ell : ℝ := (n : ℝ) / (60 * (q : ℝ) * (100 : ℝ) ^ (3 ^ (q - 1)))
    set r_len : ℝ := ell / 4
    have hM : IsL2Extractor (parityMatrix n) k_ext ell_ext r_ext :=
      parityMatrix_isL2Extractor n (by dsimp only [k_ext, ell_ext, r_ext]; linarith)
    have h60_le_cq : 60 * (q : ℝ) * (100 : ℝ) ^ (3 ^ (q - 1)) * 1000 ≤ c_q := by
      rw [show c_q = 2000 * (100 : ℝ) ^ (3 ^ q) from rfl, h100_cube]
      have hp1 : (60 : ℝ) * (q : ℝ) * 1000 ≤ 2000 * (100 : ℝ) ^ (3 ^ (q - 1)) *
          (100 : ℝ) ^ (3 ^ (q - 1)) := by nlinarith only [hq_le_100, h100_ge, hqR]
      calc 60 * (q : ℝ) * (100 : ℝ) ^ (3 ^ (q - 1)) * 1000
          = (60 * (q : ℝ) * 1000) * (100 : ℝ) ^ (3 ^ (q - 1)) := by ring
        _ ≤ (2000 * (100 : ℝ) ^ (3 ^ (q - 1)) * (100 : ℝ) ^ (3 ^ (q - 1))) *
              (100 : ℝ) ^ (3 ^ (q - 1)) :=
            mul_le_mul_of_nonneg_right hp1 (by positivity)
        _ = 2000 * ((100 : ℝ) ^ (3 ^ (q - 1)) * (100 : ℝ) ^ (3 ^ (q - 1)) *
              (100 : ℝ) ^ (3 ^ (q - 1))) := by ring
    have hell_ge : 48 ≤ ell := by
      have h1 : (690 : ℝ) ≤ (n : ℝ) / (60 * (q : ℝ) * (100 : ℝ) ^ (3 ^ (q - 1))) := by
        rw [le_div_iff₀ (by positivity)]
        have hn_ge : (0.69 : ℝ) * c_q ≤ (n : ℝ) := (le_div_iff₀ hcq_pos).mp hn_div_cq
        linarith only [h60_le_cq, hn_ge]
      dsimp only [ell]; linarith
    have hr_ge1 : 1 ≤ r_len := by dsimp only [r_len]; linarith
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hell_le : ell ≤ min ell_ext k_ext / (10 * (100 : ℝ) ^ (3 ^ (q - 1)) * (q : ℝ)) := by
      have hmin : min ell_ext k_ext = (n : ℝ) / 4 :=
        min_eq_left (by dsimp only [ell_ext, k_ext]; linarith only [hn_nn])
      rw [hmin, le_div_iff₀ (by positivity)]
      dsimp only [ell]
      have hne : (60 * (q : ℝ) * (100 : ℝ) ^ (3 ^ (q - 1))) ≠ 0 := by positivity
      have heq : (n : ℝ) / (60 * (q : ℝ) * (100 : ℝ) ^ (3 ^ (q - 1))) *
          (10 * (100 : ℝ) ^ (3 ^ (q - 1)) * (q : ℝ)) = (n : ℝ) / 6 := by field_simp [hne]; ring
      rw [heq]; linarith only [hn_nn]
    have hr_le : r_len ≤ min ((1 / 4 : ℝ) * r_ext) (ell / 3 - 4) := by
      refine le_min ?_ (by dsimp only [r_len]; linarith)
      dsimp only [r_len, ell, r_ext]
      have hden : (48 : ℝ) ≤ 4 * (60 * (q : ℝ) * (100 : ℝ) ^ (3 ^ (q - 1))) := by
        nlinarith only [hqR, h100_ge]
      calc (n : ℝ) / (60 * (q : ℝ) * (100 : ℝ) ^ (3 ^ (q - 1))) / 4
          = (n : ℝ) / (4 * (60 * (q : ℝ) * (100 : ℝ) ^ (3 ^ (q - 1)))) := by ring
        _ ≤ (n : ℝ) / 48 := div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) hden
        _ = (1 / 4 : ℝ) * ((n : ℝ) / 12) := by ring
    have hw_exp : ((n : ℝ) ^ 2) / c_q ≤ k_ext * ell / (8 * (q : ℝ) ^ (4 * q)) := by
      have heq : k_ext * ell / (8 * (q : ℝ) ^ (4 * q)) =
          ((n : ℝ) ^ 2) / (1440 * (q : ℝ) * (q : ℝ) ^ (4 * q) * (100 : ℝ) ^ (3 ^ (q - 1))) := by
        dsimp only [k_ext, ell]; ring
      rw [heq]
      refine div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_
      rw [show c_q = 2000 * (100 : ℝ) ^ (3 ^ q) from rfl, h100_cube]
      have hq4q_nn : (0 : ℝ) ≤ (q : ℝ) ^ (4 * q) := by positivity
      have h1 : 1440 * (q : ℝ) * (q : ℝ) ^ (4 * q) ≤
          2000 * (100 : ℝ) ^ (3 ^ (q - 1)) * (100 : ℝ) ^ (3 ^ (q - 1)) := by
        nlinarith only [hq_le_100, hq4q_le_100, hqR, hq4q_nn]
      calc 1440 * (q : ℝ) * (q : ℝ) ^ (4 * q) * (100 : ℝ) ^ (3 ^ (q - 1))
          ≤ (2000 * (100 : ℝ) ^ (3 ^ (q - 1)) * (100 : ℝ) ^ (3 ^ (q - 1))) *
              (100 : ℝ) ^ (3 ^ (q - 1)) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 2000 * ((100 : ℝ) ^ (3 ^ (q - 1)) * (100 : ℝ) ^ (3 ^ (q - 1)) *
              (100 : ℝ) ^ (3 ^ (q - 1))) := by ring
    have hwidth' : (Nat.card V : ℝ) ≤ (2 : ℝ) ^ (k_ext * ell / (8 * (q : ℝ) ^ (4 * q))) :=
      hwidth.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hw_exp)
    have hT' : (T : ℝ) ≤ (2 : ℝ) ^ r_len := by
      have hexp_le : Real.exp ((n : ℝ) / c_q) ≤ (2 : ℝ) ^ (2 * ((n : ℝ) / c_q)) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        refine Real.exp_le_exp.mpr ?_
        have hnn : (0 : ℝ) ≤ (n : ℝ) / c_q := by positivity
        nlinarith only [hlog2, hnn]
      refine hT.trans (hexp_le.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_))
      dsimp only [r_len, ell]
      have h60_nn : (0 : ℝ) ≤ 60 * (q : ℝ) * (100 : ℝ) ^ (3 ^ (q - 1)) := by positivity
      have h1 : 2 * (4 * (60 * (q : ℝ) * (100 : ℝ) ^ (3 ^ (q - 1)))) ≤ c_q := by
        linarith only [h60_le_cq, h60_nn]
      calc 2 * ((n : ℝ) / c_q)
          = (n : ℝ) / (c_q / 2) := by ring
        _ ≤ (n : ℝ) / (4 * (60 * (q : ℝ) * (100 : ℝ) ^ (3 ^ (q - 1)))) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by linarith only [h1])
        _ = (n : ℝ) / (60 * (q : ℝ) * (100 : ℝ) ^ (3 ^ (q - 1))) / 4 := by ring
    have hsp := theo_multi_pass_successProb (by omega : 1 ≤ q) (parityMatrix n) hM hr_ge1 hell_le
      hr_le B hwidth' hT'
    rw [hcardX] at hsp
    have hell_div_ge : 30 * ((n : ℝ) / c_q) ≤ ell / (2 : ℝ) ^ q := by
      have heq : ell / (2 : ℝ) ^ q =
          (n : ℝ) / (60 * (q : ℝ) * (2 : ℝ) ^ q * (100 : ℝ) ^ (3 ^ (q - 1))) := by
        dsimp only [ell]; ring
      rw [heq]
      have hden_le : 30 * (60 * (q : ℝ) * (2 : ℝ) ^ q * (100 : ℝ) ^ (3 ^ (q - 1))) ≤ c_q := by
        rw [show c_q = 2000 * (100 : ℝ) ^ (3 ^ q) from rfl, h100_cube]
        have h2q_nn : (0 : ℝ) ≤ (2 : ℝ) ^ q := by positivity
        have h1 : 1800 * (q : ℝ) * (2 : ℝ) ^ q ≤
            2000 * (100 : ℝ) ^ (3 ^ (q - 1)) * (100 : ℝ) ^ (3 ^ (q - 1)) := by
          nlinarith only [hq_le_100, h2q_le_100, hqR, h2q_nn]
        calc 30 * (60 * (q : ℝ) * (2 : ℝ) ^ q * (100 : ℝ) ^ (3 ^ (q - 1)))
            = (1800 * (q : ℝ) * (2 : ℝ) ^ q) * (100 : ℝ) ^ (3 ^ (q - 1)) := by ring
          _ ≤ (2000 * (100 : ℝ) ^ (3 ^ (q - 1)) * (100 : ℝ) ^ (3 ^ (q - 1))) *
                (100 : ℝ) ^ (3 ^ (q - 1)) := mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = 2000 * ((100 : ℝ) ^ (3 ^ (q - 1)) * (100 : ℝ) ^ (3 ^ (q - 1)) *
                (100 : ℝ) ^ (3 ^ (q - 1))) := by ring
      calc 30 * ((n : ℝ) / c_q) = (n : ℝ) / (c_q / 30) := by ring
        _ ≤ (n : ℝ) / (60 * (q : ℝ) * (2 : ℝ) ^ q * (100 : ℝ) ^ (3 ^ (q - 1))) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
              (by linarith only [hden_le])
    have hterm2 : (2 : ℝ) ^ ((100 : ℝ) ^ (3 ^ (q - 1)) * ell + 1) * ((2 : ℝ) ^ (n : ℝ))⁻¹ ≤
        (2 : ℝ) ^ (-(ell / (2 : ℝ) ^ q)) := by
      rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_add (by norm_num)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have h100_ell : (100 : ℝ) ^ (3 ^ (q - 1)) * ell = (n : ℝ) / (60 * (q : ℝ)) := by
        dsimp only [ell]
        have hne : (100 : ℝ) ^ (3 ^ (q - 1)) ≠ 0 := by positivity
        field_simp [hne]
      have h100_le : (100 : ℝ) ^ (3 ^ (q - 1)) * ell ≤ (n : ℝ) / 120 := by
        rw [h100_ell]
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) (by linarith only [hqR])
      have hdiv_le : ell / (2 : ℝ) ^ q ≤ (n : ℝ) / 120 := by
        have h1 : ell ≤ (n : ℝ) / 120 := by
          have h100_ge1 : (1 : ℝ) ≤ (100 : ℝ) ^ (3 ^ (q - 1)) := one_le_pow₀ (by norm_num)
          have : ell ≤ (100 : ℝ) ^ (3 ^ (q - 1)) * ell := by nlinarith only [h100_ge1, hell_ge]
          linarith only [this, h100_le]
        have h2 : ell / (2 : ℝ) ^ q ≤ ell :=
          div_le_self (by linarith only [hell_ge]) (one_le_pow₀ (by norm_num))
        linarith only [h1, h2]
      have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by
        have : (0.69 : ℝ) * c_q ≤ (n : ℝ) := (le_div_iff₀ hcq_pos).mp hn_div_cq
        linarith only [this, hcq_ge4]
      linarith only [h100_le, hdiv_le, hn_ge2]
    calc B.successProb (parityMatrix n)
        ≤ (2 : ℝ) ^ (-(ell / (2 : ℝ) ^ q)) + (2 : ℝ) ^ (-(ell / (2 : ℝ) ^ q)) := by
          linarith only [hsp, hterm2]
      _ = (2 : ℝ) ^ (-(ell / (2 : ℝ) ^ q) + 1) := by
          rw [Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]; ring
      _ ≤ (2 : ℝ) ^ (-((n : ℝ) / c_q)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hell_div_ge, hn_div_cq])

/-- **Theorem 2 (`intro.tex:37-39`)**: Tight time-space lower bound for constant-pass `n`-bit
parity learning. With the universal constant `C = 2000`, for every `q ≥ 2` and every `n : ℕ`,
letting `c_q = C · 100^(3^q)`, any `q`-pass branching program for `n`-bit parity learning of width
at most `2^(n² / c_q)` and length `T ≤ exp(n / c_q)` succeeds with probability at most
`2^(-(n / c_q))`. -/
theorem theo_multi_pass_parity_lower_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ (q : ℕ), 2 ≤ q →
        let c_q : ℝ := C * (100 : ℝ) ^ (3 ^ q)
        ∀ {n T : ℕ} {V : Type*} [Finite V]
          (B : LearningBP q T V (Fin n → Bool) (Fin n → Bool)),
          (Nat.card V : ℝ) ≤ (2 : ℝ) ^ (((n : ℝ) ^ 2) / c_q) →
          (T : ℝ) ≤ Real.exp ((n : ℝ) / c_q) →
          B.successProb (parityMatrix n) ≤ (2 : ℝ) ^ (-((n : ℝ) / c_q)) :=
  ⟨2000, by norm_num, theo_multi_pass_parity_lower_bound_explicit⟩

/-- Unconditional non-degenerate joint-hypothesis witness for
`theo_multi_pass_parity_lower_bound_explicit` at `q = 3`, `n = 2000 · 100^(3^3)`, `T = 2`, on a
concrete non-trivial 2-state branching program (`Fin 2`). -/
theorem multi_pass_main_result_nonvacuous :
    ∃ (q n T : ℕ) (V : Type) (_ : Finite V)
      (B : LearningBP q T V (Fin n → Bool) (Fin n → Bool)),
      2 ≤ q ∧ 2 ≤ Nat.card V ∧ 2 ≤ T ∧
      (Nat.card V : ℝ) ≤ (2 : ℝ) ^ (((n : ℝ) ^ 2) / (2000 * (100 : ℝ) ^ (3 ^ q))) ∧
      (T : ℝ) ≤ Real.exp ((n : ℝ) / (2000 * (100 : ℝ) ^ (3 ^ q))) ∧
      B.successProb (parityMatrix n) ≤
        (2 : ℝ) ^ (-((n : ℝ) / (2000 * (100 : ℝ) ^ (3 ^ q)))) := by
  let n : ℕ := 2000 * 100 ^ (3 ^ 3)
  let c₃ : ℝ := 2000 * (100 : ℝ) ^ (3 ^ 3)
  have hn_eq : (n : ℝ) = c₃ := by
    dsimp only [n, c₃]
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]
  have hc₃_pos : 0 < c₃ := by positivity
  have hc₃_ge1 : 1 ≤ c₃ := by
    have h1 : (1 : ℝ) ≤ (100 : ℝ) ^ (3 ^ 3) := one_le_pow₀ (by norm_num)
    dsimp only [c₃]; linarith only [h1]
  let B : LearningBP 3 2 (Fin 2) (Fin n → Bool) (Fin n → Bool) :=
    { start := 0
      step := fun _ _ v _ b => if b = 1 then v else 1 - v
      output := fun v i => decide (v = 1 ∧ i.val = 0) }
  have hw : (Nat.card (Fin 2) : ℝ) ≤ (2 : ℝ) ^ (((n : ℝ) ^ 2) / c₃) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.cast_ofNat, hn_eq, sq,
      mul_div_cancel_right₀ _ (ne_of_gt hc₃_pos)]
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ (2 : ℝ) ^ c₃ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hc₃_ge1
  have hT : ((2 : ℕ) : ℝ) ≤ Real.exp ((n : ℝ) / c₃) := by
    rw [Nat.cast_ofNat, hn_eq, div_self (ne_of_gt hc₃_pos)]
    have h1 := Real.add_one_le_exp (1 : ℝ)
    linarith only [h1]
  refine ⟨3, n, 2, Fin 2, inferInstance, B, by omega, ?_, by omega, hw, hT,
    theo_multi_pass_parity_lower_bound_explicit 3 (by omega) B hw hT⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_fin]

end

end Papers.arxiv_2310_08070
