module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kristóf Bérczi, Lydia Mirabel Mendoza-Cadena, and Kitti Varga, "Newton-type algorithms for
inverse optimization II: weighted span objective", arXiv:2302.13414 (2023-02-26),
https://arxiv.org/abs/2302.13414. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2302_13414.Algorithm

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Runtime Key Claims and Iteration Progress Lemmas (Section 3.4 & Appendix A)

Formalization of Claims 17–19 (`claim_inv_min_cost_span_forgetting`,
`claim_inv_min_cost_span_notsamesize`, `claim_inv_min_cost_span_pairs_corrected_once`) and
Lemmas 5–7 (`lemma_step1`, `lemma_step2`, `lemma_step3`) for Algorithm 1 from Section 3.4 and
Appendix A of Kristóf Bérczi, Lydia Mirabel Mendoza-Cadena, and Kitti Varga, *Newton-type
algorithms for inverse optimization II: weighted span objective* (`arXiv:2302.13414`, 2023-02-26).

## Main declarations

- `Papers.arxiv_2302_13414.algoTrace_setCost_sub`: exact two-index telescoping identity for
  `setCost (curCost ... stj.d stj.D) A - setCost (curCost ... stj.d stj.D) B`.
- `Papers.arxiv_2302_13414.claim_inv_min_cost_span_forgetting`: Claim 17 (`δ_{i+1} ≥ f7` when
  a cached set `Z_i` or `X_i` is used).
- `Papers.arxiv_2302_13414.claim_inv_min_cost_span_notsamesize`: Claim 18 (monotonicity of
  intersection measure `μ(· ∩ F*)` when cached sets share the same `μ`-value, with equality
  implying `c(X_{i₁+1}) = c(X_{i₂+1})` / `c(Z_{i₁+1}) = c(Z_{i₂+1})`).
- `Papers.arxiv_2302_13414.claim_inv_min_cost_span_pairs_corrected_once`: Claim 19 (impossibility
  of simultaneous cost-inversion across `(F', F*, F''')` once `δ ≥ f7` inside the `(SPEC-LU)`
  parameter intervals).
- `Papers.arxiv_2302_13414.lemma_step1`: strict `μ(Y_{i+1} ∩ F*)` progress across Case 1
  iterations (Lemma 5).
- `Papers.arxiv_2302_13414.lemma_step2`: uniqueness of each `(μ(F_i), μ(Z_i), μ(F_i ∩ F*),
  μ(Z_i ∩ F*))` and `(μ(X_i), μ(F_i), μ(X_i ∩ F*), μ(F_i ∩ F*))` tuple along non-optimal steps
  (Lemma 6).
- `Papers.arxiv_2302_13414.lemma_step3`: strict `μ`-pair progress between consecutive `Z = *`
  or `X = *` iterations while continuing (`c_{i+1}(F_{i+1}) < c_{i+1}(F*)`, Lemma 7).

## Source correspondence

- `main_part_2.tex`: Section 3.4 (, line 812;
  , line 816; , line 824), Appendix A.2
  (, line 1705;
  , line 1845;
  , line 1930), and Appendices A.3–A.5
  (Proofs of Lemmas 5–7, lines 1979–2046).

## Formalization Notes

- Claim 18 (, lines 1848–1857) prints
  `c(F_{i₁}) = c(F_{i₂})` in the equality case; this holds when `X_{iₖ+1} = F_{iₖ}` /
  `Z_{iₖ+1} = F_{iₖ}`, whereas in general the equality proved in lines 1914–1925 is
  `c(X_{i₁+1}) = c(X_{i₂+1})` (resp. `c(Z_{i₁+1}) = c(Z_{i₂+1})`).
- Claim 19 (, lines 1930–1941) omits the
  `(SPEC-LU)` parameter-interval hypotheses `lin ≤ δ + Δ ≤ uin` and `lout ≤ Δ ≤ uout` needed to
  avoid bound clamping in `curCost` (which hold along Algorithm 1 by Lemma 9).
- Lemma 7 (, lines 824–830) requires that step `i + 1` is also non-optimal
  (`c_{i+1}(F_{i+1}) < c_{i+1}(F*)`), since if `F*` becomes `c_{i+1}`-optimal then
  `F_{i+1} = F_i` can occur when the oracle breaks ties for `F_i` on `c_{i+1}`.
- See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2302_13414

section ClaimsAndStepLemmas

variable {S : Type*} [DecidableEq S]

/-! ### Telescoping identities and cache characterizations along `algoTrace` -/

/-- Cost-difference telescoping identity between any two running states `sti` and `stj` along
`algoTrace`. -/
theorem algoTrace_setCost_sub {ℱ : Set (Finset S)} {oracle : (S → ℝ) → Finset S}
    {b : SpecLUBounds S} {FStar : Finset S} {c w : S → ℝ}
    (hb : IsSpecInterval b) (hw : ∀ s, 0 < w s) (hor : IsMinOracle ℱ oracle)
    {i j : ℕ} {sti stj : AlgoState S}
    (hi : algoTrace oracle b FStar c w i = .running sti)
    (hj : algoTrace oracle b FStar c w j = .running stj) (A B : Finset S) :
    setCost (curCost b FStar c w stj.d stj.D) A -
        setCost (curCost b FStar c w stj.d stj.D) B =
      setCost (curCost b FStar c w sti.d sti.D) A -
        setCost (curCost b FStar c w sti.d sti.D) B -
        (stj.d - sti.d) * (mu w b.S₀ (A ∩ FStar) - mu w b.S₀ (B ∩ FStar)) -
        (stj.D - sti.D) * (mu w b.S₀ A - mu w b.S₀ B) := by
  have hinvi := (algoTrace_invariant hb hw hor i).1 sti hi
  have hinvj := (algoTrace_invariant hb hw hor j).1 stj hj
  have expand : ∀ (st : AlgoState S),
      inBound b.lin b.uin (st.d + st.D) → inBound b.lout b.uout st.D →
      setCost (curCost b FStar c w st.d st.D) A -
        setCost (curCost b FStar c w st.d st.D) B =
      setCost c A - setCost c B -
        st.d * (mu w b.S₀ (A ∩ FStar) - mu w b.S₀ (B ∩ FStar)) -
        st.D * (mu w b.S₀ A - mu w b.S₀ B) := fun st hin hout ↦ by
    have hA := setCost_curCost_sub FStar A c hw hin hout (b := b)
    have hB := setCost_curCost_sub FStar B c hw hin hout (b := b)
    have hmuA : mu w b.S₀ (A ∩ FStar) + mu w b.S₀ (FStar \ A) = mu w b.S₀ FStar := by
      rw [Finset.inter_comm]
      exact mu_inter_add_sdiff w b.S₀ FStar A
    have hmuB : mu w b.S₀ (B ∩ FStar) + mu w b.S₀ (FStar \ B) = mu w b.S₀ FStar := by
      rw [Finset.inter_comm]
      exact mu_inter_add_sdiff w b.S₀ FStar B
    have hdA : mu w b.S₀ (FStar \ A) = mu w b.S₀ FStar - mu w b.S₀ (A ∩ FStar) :=
      eq_sub_of_add_eq' hmuA
    have hdB : mu w b.S₀ (FStar \ B) = mu w b.S₀ FStar - mu w b.S₀ (B ∩ FStar) :=
      eq_sub_of_add_eq' hmuB
    rw [hdA] at hA
    rw [hdB] at hB
    rw [show setCost (curCost b FStar c w st.d st.D) A -
        setCost (curCost b FStar c w st.d st.D) B =
        (setCost (curCost b FStar c w st.d st.D) FStar -
          setCost (curCost b FStar c w st.d st.D) B) -
        (setCost (curCost b FStar c w st.d st.D) FStar -
          setCost (curCost b FStar c w st.d st.D) A) by ring, hB, hA]
    ring
  have h1 := expand sti hinvi.1 hinvi.2.1
  have h2 := expand stj hinvj.1 hinvj.2.1
  rw [h2, h1]
  ring

private lemma algoTrace_step_running {oracle : (S → ℝ) → Finset S} {b : SpecLUBounds S}
    {FStar : Finset S} {c w : S → ℝ} {i : ℕ} {sti stnext : AlgoState S}
    (hi : algoTrace oracle b FStar c w i = .running sti)
    (hi1 : algoTrace oracle b FStar c w (i + 1) = .running stnext) :
    ∃ case δ Δ, algoStep oracle b FStar c w sti = .cont case δ Δ stnext := by
  rw [algoTrace_succ_running hi] at hi1
  cases hs : algoStep oracle b FStar c w sti with
  | optimal _ _ => rw [hs] at hi1; simp at hi1
  | infeasible _ => rw [hs] at hi1; simp at hi1
  | cont case δ Δ next =>
    rw [hs] at hi1; dsimp only at hi1; rw [AlgoRunState.running.injEq] at hi1; subst hi1
    exact ⟨case, δ, Δ, rfl⟩

private lemma algoTrace_running_of_lt {oracle : (S → ℝ) → Finset S} {b : SpecLUBounds S}
    {FStar : Finset S} {c w : S → ℝ} :
    ∀ {k j : ℕ}, k ≤ j → ∀ {stj : AlgoState S},
      algoTrace oracle b FStar c w j = .running stj →
      ∃ stk : AlgoState S, algoTrace oracle b FStar c w k = .running stk
  | k, 0, hk, stj, hj => by
    obtain rfl : k = 0 := Nat.le_zero.mp hk
    exact ⟨stj, hj⟩
  | k, j + 1, hk, stj, hj => by
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · exact ⟨stj, hj⟩
    · rw [algoTrace_succ] at hj
      cases ht : algoTrace oracle b FStar c w j with
      | optimal _ _ => rw [ht] at hj; simp at hj
      | infeasible => rw [ht] at hj; simp at hj
      | running _ => exact algoTrace_running_of_lt (Nat.lt_succ_iff.mp hlt) ht

private lemma step_X_some_cases {oracle : (S → ℝ) → Finset S} {b : SpecLUBounds S}
    {FStar : Finset S} {c w : S → ℝ} {st next : AlgoState S} {case : AlgoCase} {δ Δ : ℝ}
    (hstep : algoStep oracle b FStar c w st = .cont case δ Δ next) {X : Finset S}
    (hnX : next.X = some X) :
    (X = st.F ∧ mu w b.S₀ st.F < mu w b.S₀ FStar) ∨
      (case = .c5_1_1 ∧ mu w b.S₀ FStar < mu w b.S₀ st.F ∧ st.X = some X) := by
  rcases algoStep_cont_X_mem hstep with hnone | ⟨hmu, hXF⟩ | ⟨rfl, hmu, hXX⟩
  · rw [hnone] at hnX; cases hnX
  · rw [hXF, Option.some.injEq] at hnX; exact Or.inl ⟨hnX.symm, hmu⟩
  · exact Or.inr ⟨rfl, hmu, by rw [← hXX, hnX]⟩

private lemma step_Z_some_cases {oracle : (S → ℝ) → Finset S} {b : SpecLUBounds S}
    {FStar : Finset S} {c w : S → ℝ} {st next : AlgoState S} {case : AlgoCase} {δ Δ : ℝ}
    (hstep : algoStep oracle b FStar c w st = .cont case δ Δ next) {Z : Finset S}
    (hnZ : next.Z = some Z) :
    (Z = st.F ∧ mu w b.S₀ FStar < mu w b.S₀ st.F) ∨
      (case = .c3_1_1 ∧ mu w b.S₀ st.F < mu w b.S₀ FStar ∧ st.Z = some Z) := by
  rcases algoStep_cont_Z_mem hstep with hnone | ⟨hmu, hZF⟩ | ⟨rfl, hmu, hZZ⟩
  · rw [hnone] at hnZ; cases hnZ
  · rw [hZF, Option.some.injEq] at hnZ; exact Or.inl ⟨hnZ.symm, hmu⟩
  · exact Or.inr ⟨rfl, hmu, by rw [← hZZ, hnZ]⟩

private lemma algoTrace_X_origin_or_eq {oracle : (S → ℝ) → Finset S} {b : SpecLUBounds S}
    {FStar : Finset S} {c w : S → ℝ} :
    ∀ {k j : ℕ}, k ≤ j → ∀ {stk stj : AlgoState S} {X₁ X₂ : Finset S},
      algoTrace oracle b FStar c w k = .running stk →
      algoTrace oracle b FStar c w j = .running stj →
      stk.X = some X₁ → stj.X = some X₂ →
      X₁ = X₂ ∨
        ∃ m < j, k ≤ m ∧ ∃ stm : AlgoState S,
          algoTrace oracle b FStar c w m = .running stm ∧
            stm.F = X₂ ∧ mu w b.S₀ stm.F < mu w b.S₀ FStar
  | k, 0, hkj, stk, stj, _, X₂, hk, hj, _, hX₂ => by
    obtain rfl : k = 0 := Nat.le_zero.mp hkj
    rw [algoTrace_zero, AlgoRunState.running.injEq] at hj; subst hj; simp at hX₂
  | k, j + 1, hkj, stk, stj1, X₁, X₂, hk, hj1, hX₁, hX₂ => by
    rcases Nat.eq_or_lt_of_le hkj with rfl | hlt
    · rw [hk, AlgoRunState.running.injEq] at hj1; subst hj1
      rw [hX₁, Option.some.injEq] at hX₂; exact Or.inl hX₂
    · have hle : k ≤ j := Nat.lt_succ_iff.mp hlt
      obtain ⟨stj, hj⟩ := algoTrace_running_of_lt (Nat.le_succ j) hj1
      obtain ⟨case, δ, Δ, hstep⟩ := algoTrace_step_running hj hj1
      rcases step_X_some_cases hstep hX₂ with ⟨rfl, hmu⟩ | ⟨_, _, hstjX⟩
      · exact Or.inr ⟨j, Nat.lt_succ_self j, hle, stj, hj, rfl, hmu⟩
      · rcases algoTrace_X_origin_or_eq hle hk hj hX₁ hstjX with hEq |
            ⟨m, hm, hkm, stm, hstm, hF, hmu'⟩
        · exact Or.inl hEq
        · exact Or.inr ⟨m, hm.trans (Nat.lt_succ_self j), hkm, stm, hstm, hF, hmu'⟩

private lemma algoTrace_Z_origin_or_eq {oracle : (S → ℝ) → Finset S} {b : SpecLUBounds S}
    {FStar : Finset S} {c w : S → ℝ} :
    ∀ {k j : ℕ}, k ≤ j → ∀ {stk stj : AlgoState S} {Z₁ Z₂ : Finset S},
      algoTrace oracle b FStar c w k = .running stk →
      algoTrace oracle b FStar c w j = .running stj →
      stk.Z = some Z₁ → stj.Z = some Z₂ →
      Z₁ = Z₂ ∨
        ∃ m < j, k ≤ m ∧ ∃ stm : AlgoState S,
          algoTrace oracle b FStar c w m = .running stm ∧
            stm.F = Z₂ ∧ mu w b.S₀ FStar < mu w b.S₀ stm.F
  | k, 0, hkj, stk, stj, _, Z₂, hk, hj, _, hZ₂ => by
    obtain rfl : k = 0 := Nat.le_zero.mp hkj
    rw [algoTrace_zero, AlgoRunState.running.injEq] at hj; subst hj; simp at hZ₂
  | k, j + 1, hkj, stk, stj1, Z₁, Z₂, hk, hj1, hZ₁, hZ₂ => by
    rcases Nat.eq_or_lt_of_le hkj with rfl | hlt
    · rw [hk, AlgoRunState.running.injEq] at hj1; subst hj1
      rw [hZ₁, Option.some.injEq] at hZ₂; exact Or.inl hZ₂
    · have hle : k ≤ j := Nat.lt_succ_iff.mp hlt
      obtain ⟨stj, hj⟩ := algoTrace_running_of_lt (Nat.le_succ j) hj1
      obtain ⟨case, δ, Δ, hstep⟩ := algoTrace_step_running hj hj1
      rcases step_Z_some_cases hstep hZ₂ with ⟨rfl, hmu⟩ | ⟨_, _, hstjZ⟩
      · exact Or.inr ⟨j, Nat.lt_succ_self j, hle, stj, hj, rfl, hmu⟩
      · rcases algoTrace_Z_origin_or_eq hle hk hj hZ₁ hstjZ with hEq |
            ⟨m, hm, hkm, stm, hstm, hF, hmu'⟩
        · exact Or.inl hEq
        · exact Or.inr ⟨m, hm.trans (Nat.lt_succ_self j), hkm, stm, hstm, hF, hmu'⟩

/-! ### Claim 17 (`claim:inv_min_cost_span_forgetting`) -/

private lemma claim17_f8_case32 {S₀ FStar F Z : Finset S} {w : S → ℝ} (hw : ∀ s, 0 < w s)
    {ci : S → ℝ} {uout D : ℝ} (hF : mu w S₀ F < mu w S₀ FStar)
    (hltOut : uout < D + f8 w S₀ FStar ci F Z) :
    f7 w S₀ FStar ci F Z < f6 w S₀ FStar uout ci D F := by
  have hpos : 0 < mu w S₀ (FStar \ F) := mu_sdiff_pos_of_mu_lt hw hF
  have hdiff : f6 w S₀ FStar uout ci D F - f7 w S₀ FStar ci F Z =
      (f8 w S₀ FStar ci F Z - (uout - D)) * (mu w S₀ FStar - mu w S₀ F) /
        mu w S₀ (FStar \ F) := by
    have h8 := f8_mul ci hF (F''' := Z)
    rw [f6_def]
    field_simp [hpos.ne']
    linarith [h8]
  rw [← sub_pos, hdiff]
  exact div_pos (mul_pos (by linarith) (sub_pos.mpr hF)) hpos

private lemma claim17_f12_case512 {S₀ FStar X F : Finset S} {w : S → ℝ} (hw : ∀ s, 0 < w s)
    {ci : S → ℝ} {lout D : ℝ} (hF : mu w S₀ FStar < mu w S₀ F)
    (hsub : ¬ (FStar \ S₀ ⊆ F \ S₀)) (hltOut : D + f12 w S₀ FStar ci X F < lout) :
    f7 w S₀ FStar ci X F < f9 w S₀ FStar lout ci D F := by
  have hpos : 0 < mu w S₀ (FStar \ F) := mu_sdiff_pos_of_not_subset hw hsub
  have hB : mu w S₀ FStar - mu w S₀ F < 0 := sub_neg.mpr hF
  have hdiff : f9 w S₀ FStar lout ci D F - f7 w S₀ FStar ci X F =
      (f12 w S₀ FStar ci X F - (lout - D)) * (mu w S₀ FStar - mu w S₀ F) /
        mu w S₀ (FStar \ F) := by
    have h12 := f12_mul ci hF (F' := X)
    rw [f9_def]
    field_simp [hpos.ne']
    linarith [h12]
  rw [← sub_pos, hdiff]
  exact div_pos (mul_pos_of_neg_of_neg (by linarith) hB) hpos

private lemma claim17_f7_lt_f5_of_lt {S₀ FStar F Z : Finset S} {w : S → ℝ} (hw : ∀ s, 0 < w s)
    {ci : S → ℝ} {uin d D : ℝ} (hF : mu w S₀ F < mu w S₀ FStar)
    (hsub : ¬ (F \ S₀ ⊆ FStar \ S₀))
    (hlt : uin - d - D < f7 w S₀ FStar ci F Z + f8 w S₀ FStar ci F Z) :
    f7 w S₀ FStar ci F Z < f5 w S₀ FStar uin ci d D F := by
  have hden : 0 < mu w S₀ (F \ FStar) := mu_sdiff_pos_of_not_subset hw hsub
  have hA : 0 < mu w S₀ FStar - mu w S₀ F := sub_pos.mpr hF
  have h8 := f8_mul ci hF (F''' := Z)
  have hmu := mu_sub_mu w S₀ FStar F
  have hdiff : f5 w S₀ FStar uin ci d D F - f7 w S₀ FStar ci F Z =
      (f7 w S₀ FStar ci F Z + f8 w S₀ FStar ci F Z - (uin - d - D)) *
        (mu w S₀ FStar - mu w S₀ F) / mu w S₀ (F \ FStar) := by
    have hc8 : setCost ci FStar - setCost ci F =
        f8 w S₀ FStar ci F Z * (mu w S₀ FStar - mu w S₀ F) +
          f7 w S₀ FStar ci F Z * mu w S₀ (FStar \ F) := by linarith [h8]
    rw [f5_def]
    field_simp [hden.ne']
    rw [hc8, hmu]
    ring
  rw [← sub_pos, hdiff]
  exact div_pos (mul_pos (sub_pos.mpr hlt) hA) hden

private lemma claim17_f6_add_lt_f7_add_f8 {S₀ FStar F Z : Finset S} {w : S → ℝ}
    (hw : ∀ s, 0 < w s) {ci : S → ℝ} {uout D : ℝ} (hF : mu w S₀ F < mu w S₀ FStar)
    (hsub : ¬ (F \ S₀ ⊆ FStar \ S₀)) (hltOut : uout < D + f8 w S₀ FStar ci F Z) :
    f6 w S₀ FStar uout ci D F + (uout - D) <
      f7 w S₀ FStar ci F Z + f8 w S₀ FStar ci F Z := by
  have hpos : 0 < mu w S₀ (FStar \ F) := mu_sdiff_pos_of_mu_lt hw hF
  have hden : 0 < mu w S₀ (F \ FStar) := mu_sdiff_pos_of_not_subset hw hsub
  have h6 := f6_mul hw hF uout ci D
  have h8 := f8_mul ci hF (F''' := Z)
  have hmu := mu_sub_mu w S₀ FStar F
  have hc8 : setCost ci FStar - setCost ci F =
      f8 w S₀ FStar ci F Z * (mu w S₀ FStar - mu w S₀ F) +
        f7 w S₀ FStar ci F Z * mu w S₀ (FStar \ F) := by linarith [h8]
  have hdiff : (f7 w S₀ FStar ci F Z + f8 w S₀ FStar ci F Z) -
      (f6 w S₀ FStar uout ci D F + (uout - D)) =
      (f8 w S₀ FStar ci F Z - (uout - D)) * mu w S₀ (F \ FStar) / mu w S₀ (FStar \ F) := by
    field_simp [hpos.ne']
    rw [sub_mul, add_mul, add_mul, h6, hc8, hmu]
    ring
  rw [← sub_pos, hdiff]
  exact div_pos (mul_pos (by linarith) hden) hpos

private lemma claim17_f7_lt_f9_of_lin {S₀ FStar X F : Finset S} {w : S → ℝ} (hw : ∀ s, 0 < w s)
    {ci : S → ℝ} {lin lout d D : ℝ} (hF : mu w S₀ FStar < mu w S₀ F)
    (hsub : ¬ (FStar \ S₀ ⊆ F \ S₀))
    (hltIn : f7 w S₀ FStar ci X F + f12 w S₀ FStar ci X F < lin - d - D)
    (hltOut : D + f10 w S₀ FStar lin ci d D F < lout) :
    f7 w S₀ FStar ci X F < f9 w S₀ FStar lout ci D F := by
  have hpos1 : 0 < mu w S₀ (FStar \ F) := mu_sdiff_pos_of_not_subset hw hsub
  have hpos2 : 0 < mu w S₀ (F \ FStar) := mu_sdiff_pos_of_mu_gt hw hF
  have hB : mu w S₀ FStar - mu w S₀ F < 0 := sub_neg.mpr hF
  have hmu := mu_sub_mu w S₀ FStar F
  have h12 := f12_mul ci hF (F' := X)
  have hf10 : f10 w S₀ FStar lin ci d D F * mu w S₀ (F \ FStar) =
      setCost ci F - setCost ci FStar + (lin - d - D) * mu w S₀ (FStar \ F) := by
    rw [f10_def, div_mul_cancel₀ _ hpos2.ne']
  have hf11 : f7 w S₀ FStar ci X F < f11 w S₀ FStar lin ci d D F := by
    have hc12 : setCost ci FStar - setCost ci F =
        f12 w S₀ FStar ci X F * (mu w S₀ FStar - mu w S₀ F) +
          f7 w S₀ FStar ci X F * mu w S₀ (FStar \ F) := by linarith [h12]
    have hdiff : f11 w S₀ FStar lin ci d D F - f7 w S₀ FStar ci X F =
        ((f7 w S₀ FStar ci X F + f12 w S₀ FStar ci X F - (lin - d - D)) *
          (mu w S₀ FStar - mu w S₀ F)) / mu w S₀ (F \ FStar) := by
      rw [f11_def]
      field_simp [hpos2.ne']
      rw [hc12, hmu]
      ring
    rw [← sub_pos, hdiff]
    exact div_pos (mul_pos_of_neg_of_neg (sub_neg.mpr hltIn) hB) hpos2
  have hc10 : setCost ci FStar - setCost ci F =
      (lin - d - D) * mu w S₀ (FStar \ F) -
        f10 w S₀ FStar lin ci d D F * mu w S₀ (F \ FStar) := by linarith [hf10]
  have hdiff : f9 w S₀ FStar lout ci D F - f7 w S₀ FStar ci X F =
      ((f11 w S₀ FStar lin ci d D F - f7 w S₀ FStar ci X F) * mu w S₀ (FStar \ F) +
        (f10 w S₀ FStar lin ci d D F - (lout - D)) * (mu w S₀ FStar - mu w S₀ F)) /
        mu w S₀ (FStar \ F) := by
    rw [f9_def]
    field_simp [hpos1.ne']
    rw [hc10, ← f10_add_f11 hw hF lin ci d D, hmu]
    ring
  rw [← sub_pos, hdiff]
  exact div_pos
    (add_pos (mul_pos (sub_pos.mpr hf11) hpos1) (mul_pos_of_neg_of_neg (by linarith) hB)) hpos1

/-- Whenever a continuing `algoStep` transition uses a cached set `Z` (with `μ(st.F) < μ(F*)`) or
a cached set `X` (with `μ(F*) < μ(st.F)`), the step-size increment `δ` is at least `f7`. -/
theorem claim_inv_min_cost_span_forgetting {oracle : (S → ℝ) → Finset S}
    {b : SpecLUBounds S} {FStar : Finset S} {c w : S → ℝ}
    (hw : ∀ s, 0 < w s) {st next : AlgoState S} {case : AlgoCase} {δ Δ : ℝ}
    (hstep : algoStep oracle b FStar c w st = .cont case δ Δ next) :
    (mu w b.S₀ st.F < mu w b.S₀ FStar → ∀ Z, st.Z = some Z →
      f7 w b.S₀ FStar (curCost b FStar c w st.d st.D) st.F Z ≤ δ) ∧
    (mu w b.S₀ FStar < mu w b.S₀ st.F → ∀ X, st.X = some X →
      f7 w b.S₀ FStar (curCost b FStar c w st.d st.D) X st.F ≤ δ) := by
  have hspec := algoStep_cont_spec hstep
  let ci := curCost b FStar c w st.d st.D
  constructor
  · intro hmu Z hz
    cases case with
    | c1_eq_infeasible | c1_2_2 | c2_1_2_2 | c2_2_2_2 | c3_1_2_2 | c3_2_2_2
    | c4_1_2_2 | c4_2_2_2 | c5_1_2_2 | c5_2_2_2 => exact False.elim hspec
    | c1_1 | c1_2_1 => linarith [hspec.1]
    | c2_1_1 | c2_1_2_1 | c2_2_1 | c2_2_2_1 => rw [hspec.2.1] at hz; cases hz
    | c4_1_1 | c4_1_2_1 | c4_2_1 | c4_2_2_1 | c5_1_1 | c5_1_2_1 | c5_2_1 | c5_2_2_1 =>
      linarith [hspec.1]
    | c3_1_1 =>
      rcases hspec with ⟨_, Z', hz', rfl, _⟩
      rw [hz] at hz'; cases hz'; exact le_rfl
    | c3_1_2_1 =>
      rcases hspec with ⟨_, Z', hz', _, uin, _, hltIn, hsub, rfl, _⟩
      rw [hz] at hz'; cases hz'
      exact (claim17_f7_lt_f5_of_lt hw hmu hsub (by linarith)).le
    | c3_2_1 =>
      rcases hspec with ⟨_, Z', hz', uout, _, hltOut, rfl, _⟩
      rw [hz] at hz'; cases hz'
      exact (claim17_f8_case32 hw hmu hltOut).le
    | c3_2_2_1 =>
      rcases hspec with ⟨_, Z', hz', uout, uin, _, _, hltOut, hltIn, hsub, rfl, _⟩
      rw [hz] at hz'; cases hz'
      have hsum := claim17_f6_add_lt_f7_add_f8 hw hmu hsub hltOut
      exact (claim17_f7_lt_f5_of_lt hw hmu hsub (by linarith)).le
  · intro hmu X hx
    cases case with
    | c1_eq_infeasible | c1_2_2 | c2_1_2_2 | c2_2_2_2 | c3_1_2_2 | c3_2_2_2
    | c4_1_2_2 | c4_2_2_2 | c5_1_2_2 | c5_2_2_2 => exact False.elim hspec
    | c1_1 | c1_2_1 | c2_1_1 | c2_1_2_1 | c2_2_1 | c2_2_2_1 | c3_1_1 | c3_1_2_1
    | c3_2_1 | c3_2_2_1 => linarith [hspec.1]
    | c4_1_1 | c4_1_2_1 | c4_2_1 | c4_2_2_1 => rw [hspec.2.1] at hx; cases hx
    | c5_1_1 =>
      rcases hspec with ⟨_, X', hx', rfl, _⟩
      rw [hx] at hx'; cases hx'; exact le_rfl
    | c5_1_2_1 =>
      rcases hspec with ⟨_, X', hx', _, lout, _, hltOut, hsub, rfl, _⟩
      rw [hx] at hx'; cases hx'
      exact (claim17_f12_case512 hw hmu hsub hltOut).le
    | c5_2_1 =>
      rcases hspec with ⟨_, X', hx', lin, _, hltIn, rfl, _⟩
      rw [hx] at hx'; cases hx'
      have hpos : 0 < mu w b.S₀ (st.F \ FStar) := mu_sdiff_pos_of_mu_gt hw hmu
      have hB : mu w b.S₀ FStar - mu w b.S₀ st.F < 0 := sub_neg.mpr hmu
      have hmu_sub := mu_sub_mu w b.S₀ FStar st.F
      have h12 := f12_mul ci hmu (F' := X)
      have hc12 : setCost ci FStar - setCost ci st.F =
          f12 w b.S₀ FStar ci X st.F * (mu w b.S₀ FStar - mu w b.S₀ st.F) +
            f7 w b.S₀ FStar ci X st.F * mu w b.S₀ (FStar \ st.F) := by linarith [h12]
      have hdiff : f11 w b.S₀ FStar lin ci st.d st.D st.F - f7 w b.S₀ FStar ci X st.F =
          ((f7 w b.S₀ FStar ci X st.F + f12 w b.S₀ FStar ci X st.F - (lin - st.d - st.D)) *
            (mu w b.S₀ FStar - mu w b.S₀ st.F)) / mu w b.S₀ (st.F \ FStar) := by
        rw [f11_def]
        field_simp [hpos.ne']
        rw [hc12, hmu_sub]
        ring
      rw [← sub_nonneg, hdiff]
      exact (div_pos (mul_pos_of_neg_of_neg (sub_neg.mpr (by linarith)) hB) hpos).le
    | c5_2_2_1 =>
      rcases hspec with ⟨_, X', hx', lin, lout, _, _, hltIn, hltOut, hsub, rfl, _⟩
      rw [hx] at hx'; cases hx'
      exact (claim17_f7_lt_f9_of_lin hw hmu hsub (by linarith) hltOut).le

/-! ### Claim 18 (`claim:inv_min_cost_span_notsamesize`) -/

private lemma step_d_zero_of_all_le {ℱ : Set (Finset S)} {oracle : (S → ℝ) → Finset S}
    {b : SpecLUBounds S} {FStar : Finset S} {c w : S → ℝ}
    (hb : IsSpecInterval b) (hw : ∀ s, 0 < w s) (hor : IsMinOracle ℱ oracle) :
    ∀ {k j : ℕ}, k ≤ j → ∀ {stk stj : AlgoState S},
      algoTrace oracle b FStar c w k = .running stk →
      algoTrace oracle b FStar c w j = .running stj →
      stj.d = stk.d →
      ∀ m, k ≤ m → m < j → ∀ {stm next : AlgoState S} {case : AlgoCase} {δ Δ : ℝ},
        algoTrace oracle b FStar c w m = .running stm →
        algoStep oracle b FStar c w stm = .cont case δ Δ next →
        δ = 0 ∧ (case = .c2_1_1 ∨ case = .c4_1_1) ∧
          (case = .c2_1_1 → 0 < Δ) ∧ (case = .c4_1_1 → Δ < 0) := by
  intro k j _ stk stj hk hj hd m hkm hmj stm next case δ Δ hm hstep
  have hclaim := (claim_inv_min_cost_span_nonneg_of_delta hb hw hor hm hstep).2
  have hnext : algoTrace oracle b FStar c w (m + 1) = .running next := by
    rw [algoTrace_succ_running hm, hstep]
  have hdm : stk.d ≤ stm.d := algoTrace_mono_d hb hw hor hkm hk hm
  have hdnj : next.d ≤ stj.d := algoTrace_mono_d hb hw hor hmj hnext hj
  have hδ0 : δ = 0 := by
    have hnd := (algoStep_cont_next_eq hstep).2.1
    linarith [hclaim.1]
  exact ⟨hδ0, hclaim.2.1.mp hδ0, hclaim.2.2.1, hclaim.2.2.2⟩

private lemma algoTrace_cost_diff_bounds {ℱ : Set (Finset S)} {oracle : (S → ℝ) → Finset S}
    {b : SpecLUBounds S} {FStar : Finset S} {c w : S → ℝ}
    (hb : IsSpecInterval b) (hw : ∀ s, 0 < w s) (hor : IsMinOracle ℱ oracle)
    {k j : ℕ} (hkj : k ≤ j) {stk stj : AlgoState S}
    (hk : algoTrace oracle b FStar c w k = .running stk)
    (hj : algoTrace oracle b FStar c w j = .running stj) :
    inBound b.lin b.uin (stj.d + stj.D) ∧ inBound b.lout b.uout stj.D ∧
    stk.d ≤ stj.d ∧
    0 ≤ setCost (curCost b FStar c w stj.d stj.D) stk.F -
      setCost (curCost b FStar c w stj.d stj.D) stj.F ∧
    setCost (curCost b FStar c w stk.d stk.D) stk.F -
      setCost (curCost b FStar c w stk.d stk.D) stj.F ≤ 0 := by
  have hinvk := (algoTrace_invariant hb hw hor k).1 stk hk
  have hinvj := (algoTrace_invariant hb hw hor j).1 stj hj
  have hstkF : stk.F ∈ ℱ := by rw [hinvk.2.2.2.1]; exact (hor _).1
  have hstjF : stj.F ∈ ℱ := by rw [hinvj.2.2.2.1]; exact (hor _).1
  refine ⟨hinvj.1, hinvj.2.1, algoTrace_mono_d hb hw hor hkj hk hj, ?_, ?_⟩
  · rw [sub_nonneg, hinvj.2.2.2.1]; exact (hor _).2 _ hstkF
  · rw [sub_nonpos, hinvk.2.2.2.1]; exact (hor _).2 _ hstjF

private lemma algoTrace_d_eq_of_mu_eq_int_gt {ℱ : Set (Finset S)}
    {oracle : (S → ℝ) → Finset S} {b : SpecLUBounds S} {FStar : Finset S} {c w : S → ℝ}
    (hb : IsSpecInterval b) (hw : ∀ s, 0 < w s) (hor : IsMinOracle ℱ oracle)
    {k j : ℕ} (hkj : k ≤ j) {stk stj : AlgoState S}
    (hk : algoTrace oracle b FStar c w k = .running stk)
    (hj : algoTrace oracle b FStar c w j = .running stj)
    (hmuEq : mu w b.S₀ stk.F = mu w b.S₀ stj.F)
    (hltInt : mu w b.S₀ (stj.F ∩ FStar) < mu w b.S₀ (stk.F ∩ FStar)) :
    stj.d = stk.d := by
  obtain ⟨_, _, hd_mono, h_le, hk_opt⟩ := algoTrace_cost_diff_bounds hb hw hor hkj hk hj
  have h_tel := algoTrace_setCost_sub hb hw hor hk hj stk.F stj.F
  rw [hmuEq, sub_self, mul_zero, sub_zero] at h_tel
  by_contra hne
  have hlt : stk.d < stj.d := lt_of_le_of_ne hd_mono (Ne.symm hne)
  have hpos : 0 < (stj.d - stk.d) *
      (mu w b.S₀ (stk.F ∩ FStar) - mu w b.S₀ (stj.F ∩ FStar)) :=
    mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hltInt)
  linarith

private lemma algoTrace_setCost_eq_of_F_mu_eq {ℱ : Set (Finset S)}
    {oracle : (S → ℝ) → Finset S} {b : SpecLUBounds S} {FStar : Finset S} {c w : S → ℝ}
    (hb : IsSpecInterval b) (hw : ∀ s, 0 < w s) (hor : IsMinOracle ℱ oracle)
    {k j : ℕ} (hkj : k ≤ j) {stk stj : AlgoState S}
    (hk : algoTrace oracle b FStar c w k = .running stk)
    (hj : algoTrace oracle b FStar c w j = .running stj)
    (hmuEq : mu w b.S₀ stk.F = mu w b.S₀ stj.F)
    (hIntEq : mu w b.S₀ (stk.F ∩ FStar) = mu w b.S₀ (stj.F ∩ FStar)) :
    setCost c stk.F = setCost c stj.F := by
  obtain ⟨hinj, houtj, _, h_le, hk_opt⟩ := algoTrace_cost_diff_bounds hb hw hor hkj hk hj
  have h_tel := algoTrace_setCost_sub hb hw hor hk hj stk.F stj.F
  rw [hmuEq, hIntEq, sub_self, mul_zero, sub_self, mul_zero, sub_zero, sub_zero] at h_tel
  have hcur_eq : setCost (curCost b FStar c w stj.d stj.D) stk.F =
      setCost (curCost b FStar c w stj.d stj.D) stj.F := by linarith
  have hA := setCost_curCost_sub FStar stk.F c hw hinj houtj (b := b)
  have hB := setCost_curCost_sub FStar stj.F c hw hinj houtj (b := b)
  have hmuA : mu w b.S₀ (stk.F ∩ FStar) + mu w b.S₀ (FStar \ stk.F) = mu w b.S₀ FStar := by
    rw [Finset.inter_comm]; exact mu_inter_add_sdiff w b.S₀ FStar stk.F
  have hmuB : mu w b.S₀ (stj.F ∩ FStar) + mu w b.S₀ (FStar \ stj.F) = mu w b.S₀ FStar := by
    rw [Finset.inter_comm]; exact mu_inter_add_sdiff w b.S₀ FStar stj.F
  have hdA : mu w b.S₀ (FStar \ stk.F) = mu w b.S₀ FStar - mu w b.S₀ (stk.F ∩ FStar) :=
    eq_sub_of_add_eq' hmuA
  have hdB : mu w b.S₀ (FStar \ stj.F) = mu w b.S₀ FStar - mu w b.S₀ (stj.F ∩ FStar) :=
    eq_sub_of_add_eq' hmuB
  rw [hdA] at hA
  rw [hdB, ← hIntEq] at hB
  rw [← hmuEq] at hB
  linarith [hA, hB, hcur_eq]

private lemma all_c211_of_d_eq {ℱ : Set (Finset S)} {oracle : (S → ℝ) → Finset S}
    {b : SpecLUBounds S} {FStar : Finset S} {c w : S → ℝ}
    (hb : IsSpecInterval b) (hw : ∀ s, 0 < w s) (hor : IsMinOracle ℱ oracle)
    {k j : ℕ} (hkj : k < j) {stk stj : AlgoState S}
    (hk : algoTrace oracle b FStar c w k = .running stk)
    (hj : algoTrace oracle b FStar c w j = .running stj)
    (hdEq : stj.d = stk.d) (hmuLt : mu w b.S₀ stk.F < mu w b.S₀ FStar) :
    ∃ stk1 : AlgoState S, algoTrace oracle b FStar c w (k + 1) = .running stk1 ∧
      stk1.d = stj.d ∧ (k + 1 < j → stk1.D < stj.D) := by
  have hk1_le : k + 1 ≤ j := hkj
  obtain ⟨stk1, hk1⟩ := algoTrace_running_of_lt hk1_le hj
  obtain ⟨case0, δ0, Δ0, hstep0⟩ := algoTrace_step_running hk hk1
  have hd0 := step_d_zero_of_all_le hb hw hor hkj.le hk hj hdEq k le_rfl hkj hk hstep0
  have hspec0 := algoStep_cont_spec hstep0
  have hcase0 : case0 = .c2_1_1 := by
    rcases hd0.2.1 with rfl | rfl
    · rfl
    · exact absurd hspec0.1 (not_lt_of_gt hmuLt)
  subst hcase0
  rcases hspec0 with ⟨_, _, _, _, _, _, hk1X_eq, _, _⟩
  have hk1X : stk1.X ≠ none := by rw [hk1X_eq]; simp
  have hk1d : stk1.d = stj.d := by
    have h1 := algoTrace_mono_d hb hw hor (Nat.le_succ k) hk hk1
    have h2 := algoTrace_mono_d hb hw hor hk1_le hk1 hj
    linarith
  have hinv : ∀ t : ℕ, k + 1 + t ≤ j →
      ∃ stm : AlgoState S, algoTrace oracle b FStar c w (k + 1 + t) = .running stm ∧
        stm.X ≠ none ∧ (0 < t → stk1.D < stm.D) := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨stk1, hk1, hk1X, fun h ↦ absurd h (Nat.not_lt_zero 0)⟩
    | succ t ih =>
      intro htj
      have htj' : k + 1 + t ≤ j := (Nat.le_succ _).trans htj
      obtain ⟨stm, htm, htmX, htmD⟩ := ih htj'
      obtain ⟨stm1, htm1⟩ := algoTrace_running_of_lt htj hj
      obtain ⟨casem, δm, Δm, hstepm⟩ := algoTrace_step_running htm htm1
      have hdm := step_d_zero_of_all_le hb hw hor hkj.le hk hj hdEq (k + 1 + t)
        (by omega) (by omega) htm hstepm
      have hspecm := algoStep_cont_spec hstepm
      have hcasem : casem = .c2_1_1 := by
        rcases hdm.2.1 with rfl | rfl
        · rfl
        · exact absurd hspecm.2.1 htmX
      subst hcasem
      rcases hspecm with ⟨_, _, _, _, _, _, hstm1X_eq, _, _⟩
      have hΔm : 0 < Δm := hdm.2.2.1 rfl
      have hnextD : stm1.D = stm.D + Δm := (algoStep_cont_next_eq hstepm).2.2.1
      have hstm1X : stm1.X ≠ none := by rw [hstm1X_eq]; simp
      refine ⟨stm1, htm1, hstm1X, fun _ ↦ ?_⟩
      by_cases ht0 : t = 0
      · subst ht0
        have : stm = stk1 := by
          rw [Nat.add_zero] at htm
          rw [hk1, AlgoRunState.running.injEq] at htm
          exact htm.symm
        subst this
        linarith
      · have hpos : 0 < t := Nat.pos_of_ne_zero ht0
        linarith [htmD hpos]
  refine ⟨stk1, hk1, hk1d, fun hk1j ↦ ?_⟩
  have hsub : k + 1 + (j - (k + 1)) = j := by omega
  obtain ⟨stj', hj', _, hD⟩ := hinv (j - (k + 1)) (by omega)
  rw [hsub, hj, AlgoRunState.running.injEq] at hj'
  subst hj'
  exact hD (Nat.sub_pos_of_lt hk1j)

private lemma all_c411_of_d_eq {ℱ : Set (Finset S)} {oracle : (S → ℝ) → Finset S}
    {b : SpecLUBounds S} {FStar : Finset S} {c w : S → ℝ}
    (hb : IsSpecInterval b) (hw : ∀ s, 0 < w s) (hor : IsMinOracle ℱ oracle)
    {k j : ℕ} (hkj : k < j) {stk stj : AlgoState S}
    (hk : algoTrace oracle b FStar c w k = .running stk)
    (hj : algoTrace oracle b FStar c w j = .running stj)
    (hdEq : stj.d = stk.d) (hmuGt : mu w b.S₀ FStar < mu w b.S₀ stk.F) :
    ∃ stk1 : AlgoState S, algoTrace oracle b FStar c w (k + 1) = .running stk1 ∧
      stk1.d = stj.d ∧ (k + 1 < j → stj.D < stk1.D) := by
  have hk1_le : k + 1 ≤ j := hkj
  obtain ⟨stk1, hk1⟩ := algoTrace_running_of_lt hk1_le hj
  obtain ⟨case0, δ0, Δ0, hstep0⟩ := algoTrace_step_running hk hk1
  have hd0 := step_d_zero_of_all_le hb hw hor hkj.le hk hj hdEq k le_rfl hkj hk hstep0
  have hspec0 := algoStep_cont_spec hstep0
  have hcase0 : case0 = .c4_1_1 := by
    rcases hd0.2.1 with rfl | rfl
    · exact absurd hspec0.1 (not_lt_of_gt hmuGt)
    · rfl
  subst hcase0
  rcases hspec0 with ⟨_, _, _, _, _, _, _, _, hk1Z_eq⟩
  have hk1Z : stk1.Z ≠ none := by rw [hk1Z_eq]; simp
  have hk1d : stk1.d = stj.d := by
    have h1 := algoTrace_mono_d hb hw hor (Nat.le_succ k) hk hk1
    have h2 := algoTrace_mono_d hb hw hor hk1_le hk1 hj
    linarith
  have hinv : ∀ t : ℕ, k + 1 + t ≤ j →
      ∃ stm : AlgoState S, algoTrace oracle b FStar c w (k + 1 + t) = .running stm ∧
        stm.Z ≠ none ∧ (0 < t → stm.D < stk1.D) := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨stk1, hk1, hk1Z, fun h ↦ absurd h (Nat.not_lt_zero 0)⟩
    | succ t ih =>
      intro htj
      have htj' : k + 1 + t ≤ j := (Nat.le_succ _).trans htj
      obtain ⟨stm, htm, htmZ, htmD⟩ := ih htj'
      obtain ⟨stm1, htm1⟩ := algoTrace_running_of_lt htj hj
      obtain ⟨casem, δm, Δm, hstepm⟩ := algoTrace_step_running htm htm1
      have hdm := step_d_zero_of_all_le hb hw hor hkj.le hk hj hdEq (k + 1 + t)
        (by omega) (by omega) htm hstepm
      have hspecm := algoStep_cont_spec hstepm
      have hcasem : casem = .c4_1_1 := by
        rcases hdm.2.1 with rfl | rfl
        · exact absurd hspecm.2.1 htmZ
        · rfl
      subst hcasem
      rcases hspecm with ⟨_, _, _, _, _, _, _, _, hstm1Z_eq⟩
      have hΔm : Δm < 0 := hdm.2.2.2 rfl
      have hnextD : stm1.D = stm.D + Δm := (algoStep_cont_next_eq hstepm).2.2.1
      have hstm1Z : stm1.Z ≠ none := by rw [hstm1Z_eq]; simp
      refine ⟨stm1, htm1, hstm1Z, fun _ ↦ ?_⟩
      by_cases ht0 : t = 0
      · subst ht0
        have : stm = stk1 := by
          rw [Nat.add_zero] at htm
          rw [hk1, AlgoRunState.running.injEq] at htm
          exact htm.symm
        subst this
        linarith
      · have hpos : 0 < t := Nat.pos_of_ne_zero ht0
        linarith [htmD hpos]
  refine ⟨stk1, hk1, hk1d, fun hk1j ↦ ?_⟩
  have hsub : k + 1 + (j - (k + 1)) = j := by omega
  obtain ⟨stj', hj', _, hD⟩ := hinv (j - (k + 1)) (by omega)
  rw [hsub, hj, AlgoRunState.running.injEq] at hj'
  subst hj'
  exact hD (Nat.sub_pos_of_lt hk1j)

private lemma claim18_X_strict_lt {ℱ : Set (Finset S)} {oracle : (S → ℝ) → Finset S}
    {b : SpecLUBounds S} {FStar : Finset S} {c w : S → ℝ}
    (hb : IsSpecInterval b) (hw : ∀ s, 0 < w s) (hor : IsMinOracle ℱ oracle)
    {k j : ℕ} (hkj : k < j) {stk stj : AlgoState S}
    (hk : algoTrace oracle b FStar c w k = .running stk)
    (hj : algoTrace oracle b FStar c w j = .running stj)
    (hmuEq : mu w b.S₀ stk.F = mu w b.S₀ stj.F)
    (hmuLt : mu w b.S₀ stj.F < mu w b.S₀ FStar)
    (hltStep : setCost (curCost b FStar c w stj.d stj.D) stj.F <
      setCost (curCost b FStar c w stj.d stj.D) FStar)
    (hltInt : mu w b.S₀ (stj.F ∩ FStar) < mu w b.S₀ (stk.F ∩ FStar)) : False := by
  obtain ⟨_, _, _, h_le, hk_opt⟩ := algoTrace_cost_diff_bounds hb hw hor hkj.le hk hj
  have hd_eq := algoTrace_d_eq_of_mu_eq_int_gt hb hw hor hkj.le hk hj hmuEq hltInt
  have h_tel := algoTrace_setCost_sub hb hw hor hk hj stk.F stj.F
  have hdz1 : (stj.d - stk.d) * (mu w b.S₀ (stk.F ∩ FStar) - mu w b.S₀ (stj.F ∩ FStar)) = 0 := by
    rw [hd_eq, sub_self, zero_mul]
  rw [hdz1, hmuEq, sub_self, mul_zero, sub_zero, sub_zero] at h_tel
  have hc_eq : setCost (curCost b FStar c w stj.d stj.D) stk.F =
      setCost (curCost b FStar c w stj.d stj.D) stj.F := by linarith
  obtain ⟨stk1, hk1, hk1d, hD⟩ := all_c211_of_d_eq hb hw hor hkj hk hj hd_eq (by linarith)
  obtain ⟨_, _, _, hstepk⟩ := algoTrace_step_running hk hk1
  have hcor := lemma_inv_min_cost_span_correction hb hw hor hk hstepk
  rcases Nat.lt_or_eq_of_le hkj with hk1j | hk1eq
  · have h_tel2 := algoTrace_setCost_sub hb hw hor hk1 hj FStar stk.F
    have hdz2 : (stj.d - stk1.d) * (mu w b.S₀ (FStar ∩ FStar) - mu w b.S₀ (stk.F ∩ FStar)) = 0 := by
      rw [hk1d, sub_self, zero_mul]
    rw [hcor, sub_self, hdz2, sub_zero, zero_sub] at h_tel2
    have hpos : 0 < (stj.D - stk1.D) * (mu w b.S₀ FStar - mu w b.S₀ stk.F) :=
      mul_pos (sub_pos.mpr (hD hk1j)) (by linarith)
    linarith
  · rw [← hk1eq, hk1, AlgoRunState.running.injEq] at hj
    subst hj
    linarith

private lemma claim18_Z_strict_lt {ℱ : Set (Finset S)} {oracle : (S → ℝ) → Finset S}
    {b : SpecLUBounds S} {FStar : Finset S} {c w : S → ℝ}
    (hb : IsSpecInterval b) (hw : ∀ s, 0 < w s) (hor : IsMinOracle ℱ oracle)
    {k j : ℕ} (hkj : k < j) {stk stj : AlgoState S}
    (hk : algoTrace oracle b FStar c w k = .running stk)
    (hj : algoTrace oracle b FStar c w j = .running stj)
    (hmuEq : mu w b.S₀ stk.F = mu w b.S₀ stj.F)
    (hmuGt : mu w b.S₀ FStar < mu w b.S₀ stj.F)
    (hltStep : setCost (curCost b FStar c w stj.d stj.D) stj.F <
      setCost (curCost b FStar c w stj.d stj.D) FStar)
    (hltInt : mu w b.S₀ (stj.F ∩ FStar) < mu w b.S₀ (stk.F ∩ FStar)) : False := by
  obtain ⟨_, _, _, h_le, hk_opt⟩ := algoTrace_cost_diff_bounds hb hw hor hkj.le hk hj
  have hd_eq := algoTrace_d_eq_of_mu_eq_int_gt hb hw hor hkj.le hk hj hmuEq hltInt
  have h_tel := algoTrace_setCost_sub hb hw hor hk hj stk.F stj.F
  have hdz1 : (stj.d - stk.d) * (mu w b.S₀ (stk.F ∩ FStar) - mu w b.S₀ (stj.F ∩ FStar)) = 0 := by
    rw [hd_eq, sub_self, zero_mul]
  rw [hdz1, hmuEq, sub_self, mul_zero, sub_zero, sub_zero] at h_tel
  have hc_eq : setCost (curCost b FStar c w stj.d stj.D) stk.F =
      setCost (curCost b FStar c w stj.d stj.D) stj.F := by linarith
  obtain ⟨stk1, hk1, hk1d, hD⟩ := all_c411_of_d_eq hb hw hor hkj hk hj hd_eq (by linarith)
  obtain ⟨_, _, _, hstepk⟩ := algoTrace_step_running hk hk1
  have hcor := lemma_inv_min_cost_span_correction hb hw hor hk hstepk
  rcases Nat.lt_or_eq_of_le hkj with hk1j | hk1eq
  · have h_tel2 := algoTrace_setCost_sub hb hw hor hk1 hj FStar stk.F
    have hdz2 : (stj.d - stk1.d) * (mu w b.S₀ (FStar ∩ FStar) - mu w b.S₀ (stk.F ∩ FStar)) = 0 := by
      rw [hk1d, sub_self, zero_mul]
    rw [hcor, sub_self, hdz2, sub_zero, zero_sub] at h_tel2
    have hpos : 0 < (stj.D - stk1.D) * (mu w b.S₀ FStar - mu w b.S₀ stk.F) :=
      mul_pos_of_neg_of_neg (sub_neg.mpr (hD hk1j)) (by linarith)
    linarith
  · rw [← hk1eq, hk1, AlgoRunState.running.injEq] at hj
    subst hj
    linarith

private lemma algoTrace_X_origin {oracle : (S → ℝ) → Finset S} {b : SpecLUBounds S}
    {FStar : Finset S} {c w : S → ℝ} :
    ∀ {r : ℕ} {str : AlgoState S} {X : Finset S},
      algoTrace oracle b FStar c w r = .running str →
      str.X = some X →
      ∃ k < r, ∃ stk : AlgoState S,
        algoTrace oracle b FStar c w k = .running stk ∧
          stk.F = X ∧ mu w b.S₀ stk.F < mu w b.S₀ FStar
  | 0, str, _, hr, hX => by
    rw [algoTrace_zero, AlgoRunState.running.injEq] at hr
    subst hr
    simp at hX
  | r + 1, str1, X, hr1, hX => by
    obtain ⟨str, hr⟩ := algoTrace_running_of_lt (Nat.le_succ r) hr1
    obtain ⟨_, _, _, hstep⟩ := algoTrace_step_running hr hr1
    rcases step_X_some_cases hstep hX with ⟨rfl, hmu⟩ | ⟨_, _, hstrX⟩
    · exact ⟨r, Nat.lt_succ_self r, str, hr, rfl, hmu⟩
    · obtain ⟨k, hk, stk, hstk, hF, hmu'⟩ := algoTrace_X_origin hr hstrX
      exact ⟨k, hk.trans (Nat.lt_succ_self r), stk, hstk, hF, hmu'⟩

private lemma algoTrace_Z_origin {oracle : (S → ℝ) → Finset S} {b : SpecLUBounds S}
    {FStar : Finset S} {c w : S → ℝ} :
    ∀ {r : ℕ} {str : AlgoState S} {Z : Finset S},
      algoTrace oracle b FStar c w r = .running str →
      str.Z = some Z →
      ∃ k < r, ∃ stk : AlgoState S,
        algoTrace oracle b FStar c w k = .running stk ∧
          stk.F = Z ∧ mu w b.S₀ FStar < mu w b.S₀ stk.F
  | 0, str, _, hr, hZ => by
    rw [algoTrace_zero, AlgoRunState.running.injEq] at hr
    subst hr
    simp at hZ
  | r + 1, str1, Z, hr1, hZ => by
    obtain ⟨str, hr⟩ := algoTrace_running_of_lt (Nat.le_succ r) hr1
    obtain ⟨_, _, _, hstep⟩ := algoTrace_step_running hr hr1
    rcases step_Z_some_cases hstep hZ with ⟨rfl, hmu⟩ | ⟨_, _, hstrZ⟩
    · exact ⟨r, Nat.lt_succ_self r, str, hr, rfl, hmu⟩
    · obtain ⟨k, hk, stk, hstk, hF, hmu'⟩ := algoTrace_Z_origin hr hstrZ
      exact ⟨k, hk.trans (Nat.lt_succ_self r), stk, hstk, hF, hmu'⟩

/-- If cached sets `X₁, X₂` (or `Z₁, Z₂`) at running states `i₁ + 1 < i₂ + 1` of `algoTrace`
have equal `μ`-measure, then `μ(· ∩ FStar)` is nondecreasing, with equality forcing equal `c`-cost
`setCost c X₁ = setCost c X₂` (resp. `setCost c Z₁ = setCost c Z₂`). -/
theorem claim_inv_min_cost_span_notsamesize {ℱ : Set (Finset S)} {oracle : (S → ℝ) → Finset S}
    {b : SpecLUBounds S} {FStar : Finset S} {c w : S → ℝ}
    (hb : IsSpecInterval b) (hw : ∀ s, 0 < w s) (hor : IsMinOracle ℱ oracle)
    {i₁ i₂ : ℕ} (hi : i₁ < i₂) {st1 st2 : AlgoState S}
    (h1 : algoTrace oracle b FStar c w (i₁ + 1) = .running st1)
    (h2 : algoTrace oracle b FStar c w (i₂ + 1) = .running st2) :
    (∀ X₁ X₂, st1.X = some X₁ → st2.X = some X₂ → mu w b.S₀ X₁ = mu w b.S₀ X₂ →
      mu w b.S₀ (X₁ ∩ FStar) ≤ mu w b.S₀ (X₂ ∩ FStar) ∧
        (mu w b.S₀ (X₁ ∩ FStar) = mu w b.S₀ (X₂ ∩ FStar) → setCost c X₁ = setCost c X₂)) ∧
    (∀ Z₁ Z₂, st1.Z = some Z₁ → st2.Z = some Z₂ → mu w b.S₀ Z₁ = mu w b.S₀ Z₂ →
      mu w b.S₀ (Z₁ ∩ FStar) ≤ mu w b.S₀ (Z₂ ∩ FStar) ∧
        (mu w b.S₀ (Z₁ ∩ FStar) = mu w b.S₀ (Z₂ ∩ FStar) → setCost c Z₁ = setCost c Z₂)) := by
  constructor
  · intro X₁ X₂ hX₁ hX₂ hmuEq
    rcases algoTrace_X_origin_or_eq (Nat.succ_le_succ hi.le) h1 h2 hX₁ hX₂ with
      rfl | ⟨k₂, hk₂, hi₁k₂, stk₂, hstk₂, rfl, hmu₂⟩
    · exact ⟨le_rfl, fun _ ↦ rfl⟩
    · obtain ⟨k₁, hk₁, stk₁, hstk₁, rfl, _⟩ := algoTrace_X_origin h1 hX₁
      have hk₁₂ : k₁ < k₂ := hk₁.trans_le hi₁k₂
      obtain ⟨stk₂1, hstk₂1⟩ := algoTrace_running_of_lt hk₂ h2
      obtain ⟨_, _, _, hstep₂⟩ := algoTrace_step_running hstk₂ hstk₂1
      have hltStep := (algoStep_cont_next_eq hstep₂).1
      refine ⟨?_, fun hIntEq ↦ algoTrace_setCost_eq_of_F_mu_eq hb hw hor hk₁₂.le
        hstk₁ hstk₂ hmuEq hIntEq⟩
      by_contra hltInt
      rw [not_le] at hltInt
      exact claim18_X_strict_lt hb hw hor hk₁₂ hstk₁ hstk₂ hmuEq hmu₂ hltStep hltInt
  · intro Z₁ Z₂ hZ₁ hZ₂ hmuEq
    rcases algoTrace_Z_origin_or_eq (Nat.succ_le_succ hi.le) h1 h2 hZ₁ hZ₂ with
      rfl | ⟨k₂, hk₂, hi₁k₂, stk₂, hstk₂, rfl, hmu₂⟩
    · exact ⟨le_rfl, fun _ ↦ rfl⟩
    · obtain ⟨k₁, hk₁, stk₁, hstk₁, rfl, _⟩ := algoTrace_Z_origin h1 hZ₁
      have hk₁₂ : k₁ < k₂ := hk₁.trans_le hi₁k₂
      obtain ⟨stk₂1, hstk₂1⟩ := algoTrace_running_of_lt hk₂ h2
      obtain ⟨_, _, _, hstep₂⟩ := algoTrace_step_running hstk₂ hstk₂1
      have hltStep := (algoStep_cont_next_eq hstep₂).1
      refine ⟨?_, fun hIntEq ↦ algoTrace_setCost_eq_of_F_mu_eq hb hw hor hk₁₂.le
        hstk₁ hstk₂ hmuEq hIntEq⟩
      by_contra hltInt
      rw [not_le] at hltInt
      exact claim18_Z_strict_lt hb hw hor hk₁₂ hstk₁ hstk₂ hmuEq hmu₂ hltStep hltInt

/-! ### Claim 19 (`claim:inv_min_cost_span_pairs_corrected_once`) and Lemmas 5–7 -/

/-- Exact affine shift law for `f7` under `(curCost b FStar c w d D)` inside the `(SPEC-LU)`
interval bounds: `f7(curCost(..., d, D)) = f7(c) - d`. -/
theorem f7_curCost_eq {b : SpecLUBounds S} {FStar F' F''' : Finset S} {c w : S → ℝ}
    (hw : ∀ s, 0 < w s) (hF' : mu w b.S₀ F' < mu w b.S₀ FStar)
    (hF''' : mu w b.S₀ FStar < mu w b.S₀ F''') {d D : ℝ}
    (hin : inBound b.lin b.uin (d + D)) (hout : inBound b.lout b.uout D) :
    f7 w b.S₀ FStar (curCost b FStar c w d D) F' F''' = f7 w b.S₀ FStar c F' F''' - d := by
  have hden := f7_denom_ne_zero hw hF' hF''' (S₀ := b.S₀)
  have hA := setCost_curCost_sub FStar F' c hw hin hout (b := b)
  have hB := setCost_curCost_sub FStar F''' c hw hin hout (b := b)
  have h1 : mu w b.S₀ FStar - mu w b.S₀ F' ≠ 0 := sub_ne_zero.mpr hF'.ne'
  have h2 : mu w b.S₀ FStar - mu w b.S₀ F''' ≠ 0 := sub_ne_zero.mpr hF'''.ne
  rw [f7_def, f7_def]
  apply eq_sub_of_add_eq
  rw [← mul_left_inj' hden]
  have hr :
      (setCost (curCost b FStar c w d D) FStar - setCost (curCost b FStar c w d D) F') /
          (mu w b.S₀ FStar - mu w b.S₀ F') -
        (setCost (curCost b FStar c w d D) FStar - setCost (curCost b FStar c w d D) F''') /
          (mu w b.S₀ FStar - mu w b.S₀ F''') =
      ((setCost c FStar - setCost c F') / (mu w b.S₀ FStar - mu w b.S₀ F') -
        (setCost c FStar - setCost c F''') / (mu w b.S₀ FStar - mu w b.S₀ F''')) -
        d * (mu w b.S₀ (FStar \ F') / (mu w b.S₀ FStar - mu w b.S₀ F') -
          mu w b.S₀ (FStar \ F''') / (mu w b.S₀ FStar - mu w b.S₀ F''')) := by
    rw [hA, hB]
    field_simp [h1, h2]
    ring
  rw [div_mul_cancel₀ _ hden, add_mul, div_mul_cancel₀ _ hden]
  linarith

/-- Whenever `μ(F') < μ(F*) < μ(F''')`, `δ + Δ ∈ [b.lin, b.uin]`, `Δ ∈ [b.lout, b.uout]`, and
`f7 w b.S₀ FStar c F' F''' ≤ δ`, the modified cost `c' = curCost b FStar c w δ Δ` satisfies
neither `c'(F') < c'(F*) = c'(F''')` nor `c'(F') = c'(F*) > c'(F''')`. -/
theorem claim_inv_min_cost_span_pairs_corrected_once {b : SpecLUBounds S}
    {FStar F' F''' : Finset S} {c w : S → ℝ} (hw : ∀ s, 0 < w s)
    (hF' : mu w b.S₀ F' < mu w b.S₀ FStar) (hF''' : mu w b.S₀ FStar < mu w b.S₀ F''')
    {δ Δ : ℝ} (hin : inBound b.lin b.uin (δ + Δ)) (hout : inBound b.lout b.uout Δ)
    (hδ : f7 w b.S₀ FStar c F' F''' ≤ δ) :
    let c' := curCost b FStar c w δ Δ
    ¬ (setCost c' F' < setCost c' FStar ∧ setCost c' FStar = setCost c' F''') ∧
    ¬ (setCost c' F' = setCost c' FStar ∧ setCost c' F''' < setCost c' FStar) := by
  intro c'
  have hden := f7_denom_pos hw hF' hF''' (S₀ := b.S₀)
  have hf7 : f7 w b.S₀ FStar c' F' F''' ≤ 0 := by
    dsimp only [c']
    rw [f7_curCost_eq hw hF' hF''' hin hout]
    linarith
  have hnum : (setCost c' FStar - setCost c' F') / (mu w b.S₀ FStar - mu w b.S₀ F') ≤
      (setCost c' FStar - setCost c' F''') / (mu w b.S₀ FStar - mu w b.S₀ F''') := by
    rw [f7_def] at hf7
    have := mul_nonpos_of_nonpos_of_nonneg hf7 hden.le
    rw [div_mul_cancel₀ _ hden.ne'] at this
    linarith
  constructor
  · rintro ⟨hlt, heq⟩
    have hlhs : 0 < (setCost c' FStar - setCost c' F') / (mu w b.S₀ FStar - mu w b.S₀ F') :=
      div_pos (sub_pos.mpr hlt) (sub_pos.mpr hF')
    have hrhs : (setCost c' FStar - setCost c' F''') / (mu w b.S₀ FStar - mu w b.S₀ F''') = 0 := by
      rw [heq, sub_self, zero_div]
    linarith
  · rintro ⟨heq, hlt⟩
    have hlhs : (setCost c' FStar - setCost c' F') / (mu w b.S₀ FStar - mu w b.S₀ F') = 0 := by
      rw [heq, sub_self, zero_div]
    have hrhs : (setCost c' FStar - setCost c' F''') / (mu w b.S₀ FStar - mu w b.S₀ F''') < 0 :=
      div_neg_of_pos_of_neg (sub_pos.mpr hlt) (sub_neg.mpr hF''')
    linarith

/-- Unconstrained specialization of `claim_inv_min_cost_span_pairs_corrected_once` for
`c - canonDev FStar w (fun _ ↦ ⊥) (fun _ ↦ ⊤) δ Δ` when `invWeightSum w F' < invWeightSum w FStar`
and `invWeightSum w FStar < invWeightSum w F'''`. -/
theorem claim_inv_min_cost_span_pairs_corrected_once_unconstrained
    {FStar F' F''' : Finset S} {c w : S → ℝ} (hw : ∀ s, 0 < w s)
    (hF' : invWeightSum w F' < invWeightSum w FStar)
    (hF''' : invWeightSum w FStar < invWeightSum w F''') {δ Δ : ℝ}
    (hδ : f7 w ∅ FStar c F' F''' ≤ δ) :
    let c' : S → ℝ := fun s ↦ c s - canonDev FStar w (fun _ ↦ ⊥) (fun _ ↦ ⊤) δ Δ s
    ¬ (setCost c' F' < setCost c' FStar ∧ setCost c' FStar = setCost c' F''') ∧
    ¬ (setCost c' F' = setCost c' FStar ∧ setCost c' F''' < setCost c' FStar) := by
  let b : SpecLUBounds S := ⟨∅, ⊥, ⊥, ⊤, ⊤⟩
  have hbF' : mu w b.S₀ F' < mu w b.S₀ FStar := by simpa [b, mu_def] using hF'
  have hbF''' : mu w b.S₀ FStar < mu w b.S₀ F''' := by simpa [b, mu_def] using hF'''
  have hlow : b.lower FStar w = fun _ ↦ ⊥ := by
    funext s
    by_cases hs : s ∈ FStar
    · rw [SpecLUBounds.lower_of_mem_FStar b FStar w (by simp [b]) hs]; exact scaleBot_bot _
    · rw [SpecLUBounds.lower_of_notMem b FStar w (by simp [b]) hs]; exact scaleBot_bot _
  have hupp : b.upper FStar w = fun _ ↦ ⊤ := by
    funext s
    by_cases hs : s ∈ FStar
    · rw [SpecLUBounds.upper_of_mem_FStar b FStar w (by simp [b]) hs]; exact scaleTop_top _
    · rw [SpecLUBounds.upper_of_notMem b FStar w (by simp [b]) hs]; exact scaleTop_top _
  have hcEq : curCost b FStar c w δ Δ =
      fun s ↦ c s - canonDev FStar w (fun _ ↦ ⊥) (fun _ ↦ ⊤) δ Δ s := by
    funext s
    rw [curCost_def, hlow, hupp]
  have hclaim := claim_inv_min_cost_span_pairs_corrected_once hw hbF' hbF'''
    (δ := δ) (Δ := Δ) (⟨botLe_bot _, leTop_top _⟩) (⟨botLe_bot _, leTop_top _⟩) hδ
  simpa [hcEq] using hclaim

/-- Across any two `.c1_1` or `.c1_2_1` steps at indices `i₁ < i₂` of `algoTrace`, the cached
equal-measure sets `Y₁` and `Y₂` satisfy `mu w b.S₀ (Y₁ ∩ FStar) < mu w b.S₀ (Y₂ ∩ FStar)`. -/
theorem lemma_step1 {ℱ : Set (Finset S)} {oracle : (S → ℝ) → Finset S}
    {b : SpecLUBounds S} {FStar : Finset S} {c w : S → ℝ}
    (hb : IsSpecInterval b) (hw : ∀ s, 0 < w s) (hor : IsMinOracle ℱ oracle)
    {i₁ i₂ : ℕ} (hi : i₁ < i₂) {st1 st2 next1 next2 : AlgoState S}
    {case1 case2 : AlgoCase} {δ1 Δ1 δ2 Δ2 : ℝ}
    (h1 : algoTrace oracle b FStar c w i₁ = .running st1)
    (h2 : algoTrace oracle b FStar c w i₂ = .running st2)
    (hstep1 : algoStep oracle b FStar c w st1 = .cont case1 δ1 Δ1 next1)
    (hstep2 : algoStep oracle b FStar c w st2 = .cont case2 δ2 Δ2 next2)
    (hc1 : case1 = .c1_1 ∨ case1 = .c1_2_1) (hc2 : case2 = .c1_1 ∨ case2 = .c1_2_1)
    {Y₁ Y₂ : Finset S} (hY₁ : next1.Y = some Y₁) (hY₂ : next2.Y = some Y₂) :
    mu w b.S₀ (Y₁ ∩ FStar) < mu w b.S₀ (Y₂ ∩ FStar) := by
  have hspec1 := algoStep_cont_spec hstep1
  have hspec2 := algoStep_cont_spec hstep2
  have hmu1 : mu w b.S₀ st1.F = mu w b.S₀ FStar := by
    rcases hc1 with rfl | rfl <;> exact hspec1.1
  have hY1_eq : Y₁ = st1.F := by
    rcases hc1 with rfl | rfl
    · rw [hspec1.2.2.2.2.2.2.1, Option.some.injEq] at hY₁; exact hY₁.symm
    · rcases hspec1 with ⟨_, _, _, _, _, _, _, _, _, hY, _⟩
      rw [hY, Option.some.injEq] at hY₁; exact hY₁.symm
  have hmu2 : mu w b.S₀ st2.F = mu w b.S₀ FStar := by
    rcases hc2 with rfl | rfl <;> exact hspec2.1
  have hY2_eq : Y₂ = st2.F := by
    rcases hc2 with rfl | rfl
    · rw [hspec2.2.2.2.2.2.2.1, Option.some.injEq] at hY₂; exact hY₂.symm
    · rcases hspec2 with ⟨_, _, _, _, _, _, _, _, _, hY, _⟩
      rw [hY, Option.some.injEq] at hY₂; exact hY₂.symm
  subst hY1_eq
  subst hY2_eq
  have hi12 : i₁ + 1 ≤ i₂ := hi
  obtain ⟨next1', hnext1'⟩ := algoTrace_running_of_lt hi12 h2
  have hnext1_eq : next1 = next1' := by
    have hs : algoTrace oracle b FStar c w (i₁ + 1) = .running next1 := by
      rw [algoTrace_succ_running h1, hstep1]
    rw [hs, AlgoRunState.running.injEq] at hnext1'
    exact hnext1'
  subst hnext1_eq
  have hcor1 := lemma_inv_min_cost_span_correction hb hw hor h1 hstep1
  have hd_mono := algoTrace_mono_d hb hw hor hi12 hnext1' h2
  have h_tel1 := algoTrace_setCost_sub hb hw hor hnext1' h2 FStar st1.F
  have hle_i2 : setCost (curCost b FStar c w st2.d st2.D) FStar ≤
      setCost (curCost b FStar c w st2.d st2.D) st1.F := by
    have hmupos : 0 ≤ mu w b.S₀ (FStar ∩ FStar) - mu w b.S₀ (st1.F ∩ FStar) := by
      rw [Finset.inter_self]
      exact sub_nonneg.mpr (mu_le_of_subset hw b.S₀ Finset.inter_subset_right)
    have hprod : 0 ≤ (st2.d - next1.d) *
        (mu w b.S₀ (FStar ∩ FStar) - mu w b.S₀ (st1.F ∩ FStar)) :=
      mul_nonneg (sub_nonneg.mpr hd_mono) hmupos
    rw [hcor1, sub_self, hmu1, sub_self, mul_zero, sub_zero] at h_tel1
    linarith
  by_contra hge
  rw [not_lt] at hge
  have hinv1 := (algoTrace_invariant hb hw hor i₁).1 st1 h1
  have hinv2 := (algoTrace_invariant hb hw hor i₂).1 st2 h2
  have hopt1 : setCost (curCost b FStar c w st1.d st1.D) st1.F ≤
      setCost (curCost b FStar c w st1.d st1.D) st2.F := by
    rw [hinv1.2.2.2.1]; exact (hor _).2 _ (by rw [hinv2.2.2.2.1]; exact (hor _).1)
  have hlt2 : setCost (curCost b FStar c w st2.d st2.D) st2.F <
      setCost (curCost b FStar c w st2.d st2.D) FStar := (algoStep_cont_next_eq hstep2).1
  have h_tel2 := algoTrace_setCost_sub hb hw hor h1 h2 st1.F st2.F
  have hd12 : st1.d ≤ st2.d := algoTrace_mono_d hb hw hor hi.le h1 h2
  have hprod2 : 0 ≤ (st2.d - st1.d) *
      (mu w b.S₀ (st1.F ∩ FStar) - mu w b.S₀ (st2.F ∩ FStar)) :=
    mul_nonneg (sub_nonneg.mpr hd12) (sub_nonneg.mpr hge)
  rw [hmu1, hmu2, sub_self, mul_zero, sub_zero] at h_tel2
  linarith

private lemma mu_sdiff_eq_of_inter_eq {w : S → ℝ} {S₀ FStar A B : Finset S}
    (h : mu w S₀ (A ∩ FStar) = mu w S₀ (B ∩ FStar)) :
    mu w S₀ (FStar \ A) = mu w S₀ (FStar \ B) := by
  have hA := mu_inter_add_sdiff w S₀ FStar A
  have hB := mu_inter_add_sdiff w S₀ FStar B
  rw [Finset.inter_comm] at hA hB
  linarith

private lemma algoTrace_pred_of_Z_some {oracle : (S → ℝ) → Finset S} {b : SpecLUBounds S}
    {FStar : Finset S} {c w : S → ℝ} {i : ℕ} {st : AlgoState S} {Z : Finset S}
    (hi : algoTrace oracle b FStar c w i = .running st) (hZ : st.Z = some Z) :
    ∃ k, i = k + 1 := by
  cases i with
  | zero => rw [algoTrace_zero, AlgoRunState.running.injEq] at hi; subst hi; simp at hZ
  | succ k => exact ⟨k, rfl⟩

private lemma algoTrace_pred_of_X_some {oracle : (S → ℝ) → Finset S} {b : SpecLUBounds S}
    {FStar : Finset S} {c w : S → ℝ} {i : ℕ} {st : AlgoState S} {X : Finset S}
    (hi : algoTrace oracle b FStar c w i = .running st) (hX : st.X = some X) :
    ∃ k, i = k + 1 := by
  cases i with
  | zero => rw [algoTrace_zero, AlgoRunState.running.injEq] at hi; subst hi; simp at hX
  | succ k => exact ⟨k, rfl⟩

private lemma lemma_step2a_lt {ℱ : Set (Finset S)} {oracle : (S → ℝ) → Finset S}
    {b : SpecLUBounds S} {FStar : Finset S} {c w : S → ℝ}
    (hb : IsSpecInterval b) (hw : ∀ s, 0 < w s) (hor : IsMinOracle ℱ oracle)
    {a₁ a₂ a₃ a₄ : ℝ} {i₁ i₂ : ℕ} (hi : i₁ < i₂) {st1 st2 : AlgoState S} {Z₁ Z₂ : Finset S}
    (h1 : algoTrace oracle b FStar c w i₁ = .running st1)
    (h2 : algoTrace oracle b FStar c w i₂ = .running st2)
    (hlt2 : setCost (curCost b FStar c w st2.d st2.D) st2.F <
      setCost (curCost b FStar c w st2.d st2.D) FStar)
    (hmu1 : mu w b.S₀ st1.F < mu w b.S₀ FStar) (hmu2 : mu w b.S₀ st2.F < mu w b.S₀ FStar)
    (hZ1 : st1.Z = some Z₁) (hZ2 : st2.Z = some Z₂)
    (ht1 : (mu w b.S₀ st1.F, mu w b.S₀ Z₁, mu w b.S₀ (st1.F ∩ FStar), mu w b.S₀ (Z₁ ∩ FStar)) =
      (a₁, a₂, a₃, a₄))
    (ht2 : (mu w b.S₀ st2.F, mu w b.S₀ Z₂, mu w b.S₀ (st2.F ∩ FStar), mu w b.S₀ (Z₂ ∩ FStar)) =
      (a₁, a₂, a₃, a₄)) : False := by
  simp only [Prod.mk.injEq] at ht1 ht2
  rcases ht1 with ⟨rfl, rfl, rfl, rfl⟩
  rcases ht2 with ⟨hF_eq', hZ_eq', hFi_eq', hZi_eq'⟩
  have hF_eq : mu w b.S₀ st1.F = mu w b.S₀ st2.F := hF_eq'.symm
  have hZ_eq : mu w b.S₀ Z₁ = mu w b.S₀ Z₂ := hZ_eq'.symm
  have hFi_eq : mu w b.S₀ (st1.F ∩ FStar) = mu w b.S₀ (st2.F ∩ FStar) := hFi_eq'.symm
  have hZi_eq : mu w b.S₀ (Z₁ ∩ FStar) = mu w b.S₀ (Z₂ ∩ FStar) := hZi_eq'.symm
  obtain ⟨k₁, rfl⟩ := algoTrace_pred_of_Z_some h1 hZ1
  obtain ⟨k₂, rfl⟩ := algoTrace_pred_of_Z_some h2 hZ2
  have hcZ : setCost c Z₁ = setCost c Z₂ :=
    ((claim_inv_min_cost_span_notsamesize hb hw hor (by omega) h1 h2).2
      Z₁ Z₂ hZ1 hZ2 hZ_eq).2 hZi_eq
  have hcF : setCost c st1.F = setCost c st2.F :=
    algoTrace_setCost_eq_of_F_mu_eq hb hw hor hi.le h1 h2 hF_eq hFi_eq
  have hinv1 := (algoTrace_invariant hb hw hor (k₁ + 1)).1 st1 h1
  have hinv2 := (algoTrace_invariant hb hw hor (k₂ + 1)).1 st2 h2
  have hZ1_mu : mu w b.S₀ FStar < mu w b.S₀ Z₁ := (hinv1.2.2.2.2.2.2 Z₁ hZ1).2.1
  have hZ2_mu : mu w b.S₀ FStar < mu w b.S₀ Z₂ := (hinv2.2.2.2.2.2.2 Z₂ hZ2).2.1
  have hf7_eq : f7 w b.S₀ FStar c st1.F Z₁ = f7 w b.S₀ FStar c st2.F Z₂ := by
    simp only [f7_def, hcF, hcZ, hF_eq, hZ_eq,
      mu_sdiff_eq_of_inter_eq hFi_eq, mu_sdiff_eq_of_inter_eq hZi_eq]
  obtain ⟨next1, hnext1⟩ := algoTrace_running_of_lt (show k₁ + 1 + 1 ≤ k₂ + 1 by omega) h2
  obtain ⟨_, _, _, hstep1⟩ := algoTrace_step_running h1 hnext1
  have hfor1 := (claim_inv_min_cost_span_forgetting hw hstep1).1 hmu1 Z₁ hZ1
  have hZ2_cost : setCost (curCost b FStar c w st2.d st2.D) FStar =
      setCost (curCost b FStar c w st2.d st2.D) Z₂ := (hinv2.2.2.2.2.2.2 Z₂ hZ2).2.2
  have hf7_le : f7 w b.S₀ FStar c st2.F Z₂ ≤ st2.d := by
    have hf7_1 := f7_curCost_eq hw hmu1 hZ1_mu hinv1.1 hinv1.2.1 (c := c)
    have hnd1 := (algoStep_cont_next_eq hstep1).2.1
    have hmono := algoTrace_mono_d hb hw hor (by omega) hnext1 h2
    linarith
  exact (claim_inv_min_cost_span_pairs_corrected_once hw hmu2 hZ2_mu hinv2.1 hinv2.2.1
    hf7_le).1 ⟨hlt2, hZ2_cost⟩

private lemma lemma_step2b_lt {ℱ : Set (Finset S)} {oracle : (S → ℝ) → Finset S}
    {b : SpecLUBounds S} {FStar : Finset S} {c w : S → ℝ}
    (hb : IsSpecInterval b) (hw : ∀ s, 0 < w s) (hor : IsMinOracle ℱ oracle)
    {a₁ a₂ a₃ a₄ : ℝ} {i₁ i₂ : ℕ} (hi : i₁ < i₂) {st1 st2 : AlgoState S} {X₁ X₂ : Finset S}
    (h1 : algoTrace oracle b FStar c w i₁ = .running st1)
    (h2 : algoTrace oracle b FStar c w i₂ = .running st2)
    (hlt2 : setCost (curCost b FStar c w st2.d st2.D) st2.F <
      setCost (curCost b FStar c w st2.d st2.D) FStar)
    (hmu1 : mu w b.S₀ FStar < mu w b.S₀ st1.F) (hmu2 : mu w b.S₀ FStar < mu w b.S₀ st2.F)
    (hX1 : st1.X = some X₁) (hX2 : st2.X = some X₂)
    (ht1 : (mu w b.S₀ X₁, mu w b.S₀ st1.F, mu w b.S₀ (X₁ ∩ FStar), mu w b.S₀ (st1.F ∩ FStar)) =
      (a₁, a₂, a₃, a₄))
    (ht2 : (mu w b.S₀ X₂, mu w b.S₀ st2.F, mu w b.S₀ (X₂ ∩ FStar), mu w b.S₀ (st2.F ∩ FStar)) =
      (a₁, a₂, a₃, a₄)) : False := by
  simp only [Prod.mk.injEq] at ht1 ht2
  rcases ht1 with ⟨rfl, rfl, rfl, rfl⟩
  rcases ht2 with ⟨hX_eq', hF_eq', hXi_eq', hFi_eq'⟩
  have hX_eq : mu w b.S₀ X₁ = mu w b.S₀ X₂ := hX_eq'.symm
  have hF_eq : mu w b.S₀ st1.F = mu w b.S₀ st2.F := hF_eq'.symm
  have hXi_eq : mu w b.S₀ (X₁ ∩ FStar) = mu w b.S₀ (X₂ ∩ FStar) := hXi_eq'.symm
  have hFi_eq : mu w b.S₀ (st1.F ∩ FStar) = mu w b.S₀ (st2.F ∩ FStar) := hFi_eq'.symm
  obtain ⟨k₁, rfl⟩ := algoTrace_pred_of_X_some h1 hX1
  obtain ⟨k₂, rfl⟩ := algoTrace_pred_of_X_some h2 hX2
  have hcX : setCost c X₁ = setCost c X₂ :=
    ((claim_inv_min_cost_span_notsamesize hb hw hor (by omega) h1 h2).1
      X₁ X₂ hX1 hX2 hX_eq).2 hXi_eq
  have hcF : setCost c st1.F = setCost c st2.F :=
    algoTrace_setCost_eq_of_F_mu_eq hb hw hor hi.le h1 h2 hF_eq hFi_eq
  have hinv1 := (algoTrace_invariant hb hw hor (k₁ + 1)).1 st1 h1
  have hinv2 := (algoTrace_invariant hb hw hor (k₂ + 1)).1 st2 h2
  have hX1_mu : mu w b.S₀ X₁ < mu w b.S₀ FStar := (hinv1.2.2.2.2.1 X₁ hX1).2.1
  have hX2_mu : mu w b.S₀ X₂ < mu w b.S₀ FStar := (hinv2.2.2.2.2.1 X₂ hX2).2.1
  have hf7_eq : f7 w b.S₀ FStar c X₁ st1.F = f7 w b.S₀ FStar c X₂ st2.F := by
    simp only [f7_def, hcX, hcF, hX_eq, hF_eq,
      mu_sdiff_eq_of_inter_eq hXi_eq, mu_sdiff_eq_of_inter_eq hFi_eq]
  obtain ⟨next1, hnext1⟩ := algoTrace_running_of_lt (show k₁ + 1 + 1 ≤ k₂ + 1 by omega) h2
  obtain ⟨_, _, _, hstep1⟩ := algoTrace_step_running h1 hnext1
  have hfor1 := (claim_inv_min_cost_span_forgetting hw hstep1).2 hmu1 X₁ hX1
  have hX2_cost : setCost (curCost b FStar c w st2.d st2.D) FStar =
      setCost (curCost b FStar c w st2.d st2.D) X₂ := (hinv2.2.2.2.2.1 X₂ hX2).2.2
  have hf7_le : f7 w b.S₀ FStar c X₂ st2.F ≤ st2.d := by
    have hf7_1 := f7_curCost_eq hw hX1_mu hmu1 hinv1.1 hinv1.2.1 (c := c)
    have hnd1 := (algoStep_cont_next_eq hstep1).2.1
    have hmono := algoTrace_mono_d hb hw hor (by omega) hnext1 h2
    linarith
  exact (claim_inv_min_cost_span_pairs_corrected_once hw hX2_mu hmu2 hinv2.1 hinv2.2.1
    hf7_le).2 ⟨hX2_cost.symm, hlt2⟩

/-- At most one non-optimal running index `i` of `algoTrace` can realize any given 4-tuple
`(μ(st.F), μ(Z), μ(st.F ∩ FStar), μ(Z ∩ FStar))` with `μ(st.F) < μ(FStar)` and `st.Z = some Z`,
or any given 4-tuple `(μ(X), μ(st.F), μ(X ∩ FStar), μ(st.F ∩ FStar))` with `μ(FStar) < μ(st.F)`
and `st.X = some X`. -/
theorem lemma_step2 {ℱ : Set (Finset S)} {oracle : (S → ℝ) → Finset S}
    {b : SpecLUBounds S} {FStar : Finset S} {c w : S → ℝ}
    (hb : IsSpecInterval b) (hw : ∀ s, 0 < w s) (hor : IsMinOracle ℱ oracle)
    (a₁ a₂ a₃ a₄ : ℝ) :
    (∀ {i₁ i₂ : ℕ} {st1 st2 : AlgoState S} {Z₁ Z₂ : Finset S},
      algoTrace oracle b FStar c w i₁ = .running st1 →
      algoTrace oracle b FStar c w i₂ = .running st2 →
      setCost (curCost b FStar c w st1.d st1.D) st1.F <
        setCost (curCost b FStar c w st1.d st1.D) FStar →
      setCost (curCost b FStar c w st2.d st2.D) st2.F <
        setCost (curCost b FStar c w st2.d st2.D) FStar →
      mu w b.S₀ st1.F < mu w b.S₀ FStar → mu w b.S₀ st2.F < mu w b.S₀ FStar →
      st1.Z = some Z₁ → st2.Z = some Z₂ →
      (mu w b.S₀ st1.F, mu w b.S₀ Z₁, mu w b.S₀ (st1.F ∩ FStar), mu w b.S₀ (Z₁ ∩ FStar)) =
        (a₁, a₂, a₃, a₄) →
      (mu w b.S₀ st2.F, mu w b.S₀ Z₂, mu w b.S₀ (st2.F ∩ FStar), mu w b.S₀ (Z₂ ∩ FStar)) =
        (a₁, a₂, a₃, a₄) → i₁ = i₂) ∧
    (∀ {i₁ i₂ : ℕ} {st1 st2 : AlgoState S} {X₁ X₂ : Finset S},
      algoTrace oracle b FStar c w i₁ = .running st1 →
      algoTrace oracle b FStar c w i₂ = .running st2 →
      setCost (curCost b FStar c w st1.d st1.D) st1.F <
        setCost (curCost b FStar c w st1.d st1.D) FStar →
      setCost (curCost b FStar c w st2.d st2.D) st2.F <
        setCost (curCost b FStar c w st2.d st2.D) FStar →
      mu w b.S₀ FStar < mu w b.S₀ st1.F → mu w b.S₀ FStar < mu w b.S₀ st2.F →
      st1.X = some X₁ → st2.X = some X₂ →
      (mu w b.S₀ X₁, mu w b.S₀ st1.F, mu w b.S₀ (X₁ ∩ FStar), mu w b.S₀ (st1.F ∩ FStar)) =
        (a₁, a₂, a₃, a₄) →
      (mu w b.S₀ X₂, mu w b.S₀ st2.F, mu w b.S₀ (X₂ ∩ FStar), mu w b.S₀ (st2.F ∩ FStar)) =
        (a₁, a₂, a₃, a₄) → i₁ = i₂) := by
  constructor
  · intro i₁ i₂ st1 st2 Z₁ Z₂ h1 h2 hlt1 hlt2 hmu1 hmu2 hZ1 hZ2 ht1 ht2
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · exact absurd (lemma_step2a_lt hb hw hor hlt h1 h2 hlt2 hmu1 hmu2 hZ1 hZ2 ht1 ht2)
        False.elim
    · rfl
    · exact absurd (lemma_step2a_lt hb hw hor hgt h2 h1 hlt1 hmu2 hmu1 hZ2 hZ1 ht2 ht1)
        False.elim
  · intro i₁ i₂ st1 st2 X₁ X₂ h1 h2 hlt1 hlt2 hmu1 hmu2 hX1 hX2 ht1 ht2
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · exact absurd (lemma_step2b_lt hb hw hor hlt h1 h2 hlt2 hmu1 hmu2 hX1 hX2 ht1 ht2)
        False.elim
    · rfl
    · exact absurd (lemma_step2b_lt hb hw hor hgt h2 h1 hlt1 hmu2 hmu1 hX2 hX1 ht2 ht1)
        False.elim

/-- Whenever consecutive indices `i` and `i + 1` of `algoTrace` are running and step `i + 1` is
non-optimal (`setCost c_{i+1} st1.F < setCost c_{i+1} FStar`), either `mu w b.S₀ sti.F ≠
mu w b.S₀ st1.F` or `mu w b.S₀ (sti.F ∩ FStar) < mu w b.S₀ (st1.F ∩ FStar)`. -/
theorem lemma_step3 {ℱ : Set (Finset S)} {oracle : (S → ℝ) → Finset S}
    {b : SpecLUBounds S} {FStar : Finset S} {c w : S → ℝ}
    (hb : IsSpecInterval b) (hw : ∀ s, 0 < w s) (hor : IsMinOracle ℱ oracle)
    {i : ℕ} {sti st1 : AlgoState S}
    (hi : algoTrace oracle b FStar c w i = .running sti)
    (hi1 : algoTrace oracle b FStar c w (i + 1) = .running st1)
    (hlt1 : setCost (curCost b FStar c w st1.d st1.D) st1.F <
      setCost (curCost b FStar c w st1.d st1.D) FStar) :
    mu w b.S₀ sti.F ≠ mu w b.S₀ st1.F ∨ mu w b.S₀ (sti.F ∩ FStar) < mu w b.S₀ (st1.F ∩ FStar) := by
  by_contra hcon
  rw [not_or, not_ne_iff, not_lt] at hcon
  rcases hcon with ⟨hmuEq, hIntLe⟩
  obtain ⟨_, _, _, hstep⟩ := algoTrace_step_running hi hi1
  have hcor := lemma_inv_min_cost_span_correction hb hw hor hi hstep
  have hinvi := (algoTrace_invariant hb hw hor i).1 sti hi
  have hinvi1 := (algoTrace_invariant hb hw hor (i + 1)).1 st1 hi1
  have hst1F : st1.F ∈ ℱ := by rw [hinvi1.2.2.2.1]; exact (hor _).1
  have hopt_i : setCost (curCost b FStar c w sti.d sti.D) sti.F -
      setCost (curCost b FStar c w sti.d sti.D) st1.F ≤ 0 := by
    rw [sub_nonpos, hinvi.2.2.2.1]
    exact (hor _).2 _ hst1F
  have hd_mono : sti.d ≤ st1.d := algoTrace_mono_d hb hw hor (Nat.le_succ i) hi hi1
  have h_tel := algoTrace_setCost_sub hb hw hor hi hi1 sti.F st1.F
  have hprod : 0 ≤ (st1.d - sti.d) *
      (mu w b.S₀ (sti.F ∩ FStar) - mu w b.S₀ (st1.F ∩ FStar)) :=
    mul_nonneg (sub_nonneg.mpr hd_mono) (sub_nonneg.mpr hIntLe)
  rw [hmuEq, sub_self, mul_zero, sub_zero] at h_tel
  linarith

end ClaimsAndStepLemmas

end Papers.arxiv_2302_13414
