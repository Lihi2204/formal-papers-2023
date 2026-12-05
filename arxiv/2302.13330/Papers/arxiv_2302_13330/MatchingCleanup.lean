module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Prałat, Harjas Singh, "Power of $k$
   Choices in the Semi-Random Graph Process", arXiv:2302.13330,
   https://arxiv.org/abs/2302.13330, DOI: https://doi.org/10.37236/11909. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13330.MatchingCleanupCore

import Papers.arxiv_2302_13330.PathCleanup

/-!
# Star-Arming Matching Clean-Up Algorithm and Asymptotic Reductions

Adaptive dyadic 3-edge augmenting-path star-arming clean-up schedule saturating at most
$\varepsilon n$ remaining unsaturated vertices in $O(\sqrt{\varepsilon}\, n) + o(n)$ rounds and
asymptotic threshold reduction theorems under standard Lean axioms for *Power of $k$ Choices in the
Semi-Random Graph Process* by Paweł Prałat and Harjas Singh (`arXiv:2302.13330`).

## Main declarations

* `semiRandomTau_nearPerfectMatchingProp_le_of_hasMatchingSizeGe`,
  `evenSemiRandomTau_perfectMatchingProp_le_of_hasMatchingSizeGe`: adaptive dyadic 3-edge
  augmenting-path clean-up reductions with constant $30\sqrt{\varepsilon}$ (giving
  $30\sqrt{10^{-14}} = 3 \times 10^{-6} \le 10^{-5}$).

## Source correspondence

Source file: `main.tex`:
* Section 4.1 clean-up reduction (`\label{sec:pm_upperbound}`, lines 444--449, 495):
  `semiRandomTau_nearPerfectMatchingProp_le_of_hasMatchingSizeGe`,
  `evenSemiRandomTau_perfectMatchingProp_le_of_hasMatchingSizeGe`.

## Formalization Notes

* See `Papers.arxiv_2302_13330.Properties` regarding even-order parity for `perfectMatchingProp`
  (`evenSemiRandomTau perfectMatchingProp`) versus `nearPerfectMatchingProp` on all orders.
-/

public section

namespace Papers.arxiv_2302_13330

open Filter Graph MeasureTheory ProbabilityTheory Set
open scoped ENNReal Graph NNReal Sym2 Topology

/-! ### Section 1: Schedule Continuation Bridge and Two-Window Star-Arming Batch Engine -/

section BatchEngine

private noncomputable def cleanupCont (t₁ : ℕ) {n k : ℕ} [NeZero n] [NeZero k]
    (ws : List (WindowRule n)) (S₁ : SemiRandomStrategy n k) : SemiRandomStrategy n k :=
  S₁.appendAfter t₁
    (SemiRandomStrategy.ofDet fun t hist (sq : Fin k → Fin n) ↦
      (⟨0, NeZero.pos k⟩, runSchedule ws t₁ t hist (sq ⟨0, NeZero.pos k⟩)))

private lemma historyPMF_cleanupCont_self (t₁ : ℕ) {n k : ℕ} [NeZero n] [NeZero k]
    (ws : List (WindowRule n)) (S₁ : SemiRandomStrategy n k) :
    (cleanupCont t₁ ws S₁).historyPMF t₁ = S₁.historyPMF t₁ :=
  SemiRandomStrategy.historyPMF_appendAfter_self t₁ S₁ _

private lemma card_squares_first_mem {n k : ℕ} [NeZero n] [NeZero k] (U : Finset (Fin n)) :
    ((U.card : ℝ) / (n : ℝ)) * ((n : ℝ) ^ k) =
      ((Finset.univ.filter fun sq : Fin k → Fin n ↦ sq ⟨0, NeZero.pos k⟩ ∈ U).card : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel (NeZero.pos k)).symm⟩
  have hbij : (Finset.univ.filter fun sq : Fin (m + 1) → Fin n ↦ sq ⟨0, NeZero.pos _⟩ ∈ U).card =
      (U ×ˢ (Finset.univ : Finset (Fin m → Fin n))).card :=
    Finset.card_bij (fun sq _ ↦ (sq 0, fun j : Fin m ↦ sq j.succ))
      (fun sq hsq ↦ Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hsq).2, Finset.mem_univ _⟩)
      (fun _ _ _ _ heq ↦ funext fun i ↦
        Fin.cases (Prod.mk.inj heq).1 (fun j ↦ congrFun (Prod.mk.inj heq).2 j) i)
      (fun pair hp ↦ ⟨Fin.cons pair.1 pair.2,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_product.mp hp).1⟩,
        by ext <;> simp⟩)
  rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, pow_succ', ← mul_assoc,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne n))]

private lemma prob_cleanupWindow {n k : ℕ} [NeZero n] [NeZero k] (t₁ : ℕ)
    (ws₁ ws₂ : List (WindowRule n)) (w : WindowRule n) (S₁ : SemiRandomStrategy n k)
    (Start : (Fin (t₁ + totalWindowLen ws₁) → Fin n × Fin n) → Prop)
    (Finish : (Fin (t₁ + totalWindowLen ws₁ + w.len) → Fin n × Fin n) → Prop)
    (Phi : ∀ s : ℕ, s ≤ w.len → (Fin (t₁ + totalWindowLen ws₁ + s) → Fin n × Fin n) → ℕ)
    (GoodU : ∀ s : ℕ, s < w.len → (Fin (t₁ + totalWindowLen ws₁ + s) → Fin n × Fin n) →
      Finset (Fin n))
    (M : ℕ) {p ε : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hε : 0 ≤ ε)
    (hM : 1 ≤ M → ((M - 1 : ℕ) : ℝ) ≤ (p - ε) * (w.len : ℝ))
    (hmono : ∀ (s : ℕ) (hs : s < w.len)
      (hist : Fin (t₁ + totalWindowLen ws₁ + s) → Fin n × Fin n) (u : Fin n),
      Start (hist ∘ Fin.castLE (Nat.le_add_right _ s)) →
        Phi s hs.le hist ≤ Phi (s + 1) (Nat.succ_le_of_lt hs)
          (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist
            (u, w.act (t₁ + totalWindowLen ws₁) (t₁ + totalWindowLen ws₁ + s)
              (Nat.le_add_right _ s) (by omega) hist u)))
    (hgood_inc : ∀ (s : ℕ) (hs : s < w.len)
      (hist : Fin (t₁ + totalWindowLen ws₁ + s) → Fin n × Fin n) (u : Fin n),
      Start (hist ∘ Fin.castLE (Nat.le_add_right _ s)) → Phi s hs.le hist < M →
        u ∈ GoodU s hs hist →
        Phi s hs.le hist + 1 ≤ Phi (s + 1) (Nat.succ_le_of_lt hs)
          (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist
            (u, w.act (t₁ + totalWindowLen ws₁) (t₁ + totalWindowLen ws₁ + s)
              (Nat.le_add_right _ s) (by omega) hist u)))
    (hgood_card : ∀ (s : ℕ) (hs : s < w.len)
      (hist : Fin (t₁ + totalWindowLen ws₁ + s) → Fin n × Fin n),
      Start (hist ∘ Fin.castLE (Nat.le_add_right _ s)) → Phi s hs.le hist < M →
        p * (n : ℝ) ≤ ((GoodU s hs hist).card : ℝ))
    (hfin : ∀ hist : Fin (t₁ + totalWindowLen ws₁ + w.len) → Fin n × Fin n,
      Start (hist ∘ Fin.castLE (Nat.le_add_right _ w.len)) → M ≤ Phi w.len le_rfl hist →
        Finish hist) :
    let S := cleanupCont t₁ (ws₁ ++ w :: ws₂) S₁
    (S.historyPMF (t₁ + totalWindowLen ws₁)).toMeasure.real {hist₀ | Start hist₀} -
        Real.exp (-(w.len : ℝ) * ε ^ 2 / (2 * p)) ≤
      (S.historyPMF (t₁ + totalWindowLen ws₁ + w.len)).toMeasure.real {hist | Finish hist} := by
  classical
  dsimp only
  let S := cleanupCont t₁ (ws₁ ++ w :: ws₂) S₁
  let T₀ := t₁ + totalWindowLen ws₁
  let ch : ∀ s : ℕ, s < w.len → (Fin (T₀ + s) → Fin n × Fin n) → (Fin k → Fin n) →
      Fin k × Fin n := fun s hs hist sq ↦
    (⟨0, NeZero.pos k⟩,
      w.act T₀ (T₀ + s) (Nat.le_add_right T₀ s) (by omega) hist (sq ⟨0, NeZero.pos k⟩))
  have hch : ∀ (s : ℕ) (hs : s < w.len) (hist : Fin (T₀ + s) → Fin n × Fin n)
      (sq : Fin k → Fin n), S.choose (T₀ + s) hist sq = PMF.pure (ch s hs hist sq) := by
    intro s hs hist sq; dsimp only [S, cleanupCont]
    rw [SemiRandomStrategy.appendAfter_choose_ge (by omega), SemiRandomStrategy.ofDet_choose]
    congr 2; exact runSchedule_window ws₁ ws₂ w (Nat.le_add_right T₀ s) (by omega) hist _
  refine prob_window_lt_le_exp S T₀ w.len ch hch Start Finish Phi M hp0 hp1 hε hM
    (fun s hs hist sq hst ↦ hmono s hs hist (sq ⟨0, NeZero.pos k⟩) hst)
    (fun s hs hist hst hlt ↦ ?_) hfin
  have hsub : (Finset.univ.filter fun sq : Fin k → Fin n ↦
      sq ⟨0, NeZero.pos k⟩ ∈ GoodU s hs hist) ⊆
      Finset.univ.filter fun sq : Fin k → Fin n ↦
        Phi s hs.le hist + 1 ≤ Phi (s + 1) (Nat.succ_le_of_lt hs)
          (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist
            (sq (ch s hs hist sq).1, (ch s hs hist sq).2)) := fun sq hsq ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hgood_inc s hs hist (sq ⟨0, NeZero.pos k⟩) hst hlt (Finset.mem_filter.mp hsq).2⟩
  have hcard_le : ((Finset.univ.filter fun sq : Fin k → Fin n ↦
      sq ⟨0, NeZero.pos k⟩ ∈ GoodU s hs hist).card : ℝ) ≤ _ :=
    Nat.cast_le.mpr (Finset.card_le_card hsub)
  rw [← card_squares_first_mem (GoodU s hs hist)] at hcard_le
  have hp_le : p ≤ ((GoodU s hs hist).card : ℝ) / (n : ℝ) :=
    (le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos n))).mpr (hgood_card s hs hist hst hlt)
  exact (mul_le_mul_of_nonneg_right hp_le (pow_nonneg (Nat.cast_nonneg n) k)).trans hcard_le

private lemma histSlice_snoc_of_le {n T₀ s t : ℕ} (hist : Fin t → Fin n × Fin n)
    (uv : Fin n × Fin n) (h : T₀ + s ≤ t) :
    histSlice (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist uv) T₀ s (Nat.le_succ_of_le h) =
      histSlice hist T₀ s h := by
  rw [histSlice_def, histSlice_def]; congr 1; funext j
  exact Fin.snoc_castSucc (α := fun _ ↦ Fin n × Fin n) uv hist ⟨T₀ + j.1, by omega⟩

private lemma prob_measureReal_match_congr {n k t₁ t₂ : ℕ} [NeZero n]
    (S : SemiRandomStrategy n k) (ht : t₁ = t₂) (u : ℕ) :
    (S.historyPMF t₁).toMeasure.real
        {hist | n / 2 - maxMatchSize (semiRandomGraphOfHist hist) ≤ u} =
      (S.historyPMF t₂).toMeasure.real
        {hist | n / 2 - maxMatchSize (semiRandomGraphOfHist hist) ≤ u} := by
  subst ht; rfl

private lemma prob_measureReal_pred_congr {n k t₁ t₂ : ℕ} [NeZero n]
    (S : SemiRandomStrategy n k) (ht : t₁ = t₂)
    (P : (Fin t₂ → Fin n × Fin n) → Prop) :
    (S.historyPMF t₁).toMeasure.real {hist | P (hist ∘ Fin.castLE ht.ge)} =
      (S.historyPMF t₂).toMeasure.real {hist | P hist} := by
  subst ht; rfl

private abbrev batchActive {n : ℕ} (pairs : List (Fin n × Fin n)) (target s q : ℕ) : Prop :=
  target < n / 2 - pairs.length ∧ 2 * s ≤ (unsatVertices pairs).length ∧ s * q ≤ pairs.length

private noncomputable def batchArmRule (n target s : ℕ) (hs : 0 < s) (q : ℕ) [NeZero n] :
    WindowRule n where
  len := 4 * s * q
  act T₀ t hge _ hist u :=
    let pairs := canonicalPairMatching (semiRandomGraphOfHist (hist ∘ Fin.castLE hge))
    let y₁ : Fin s → Fin n := fun i ↦ (unsatVertices pairs)[2 * i.1]?.getD 0
    let acc := armedList pairs y₁ hs q (histSlice hist T₀ (t - T₀) (by omega))
    if batchActive pairs target s q ∧ acc.length < s * q ∧
        (findUnusedPair pairs acc u).isSome then
      y₁ ⟨acc.length % s, Nat.mod_lt _ hs⟩
    else 0

private noncomputable def batchAugRule (n target s : ℕ) (hs : 0 < s) (h q R₂ : ℕ) [NeZero n] :
    WindowRule n where
  len := R₂
  act T₁ t hge _ hist u :=
    if hT₀ : 4 * s * q ≤ T₁ then
      let T₀ := T₁ - 4 * s * q
      let pairs := canonicalPairMatching
        (semiRandomGraphOfHist (hist ∘ Fin.castLE (by omega : T₀ ≤ t)))
      let y₁ : Fin s → Fin n := fun i ↦ (unsatVertices pairs)[2 * i.1]?.getD 0
      let y₂ : Fin s → Fin n := fun i ↦ (unsatVertices pairs)[2 * i.1 + 1]?.getD 0
      let acc := armedList pairs y₁ hs q (histSlice hist T₀ (4 * s * q) (by omega))
      let rMap : Fin s × Fin q → Fin n := fun ij ↦
        (acc[ij.2.1 * s + ij.1.1]?.map (redV pairs)).getD 0
      let aug := augList rMap y₂ h (histSlice hist T₁ (t - T₁) (by omega))
      if batchActive pairs target s q ∧ acc.length = s * q ∧ aug.length < h then
        match findUnaugRed rMap aug u with | some ij => y₂ ij.1 | none => 0
      else 0
    else 0

private lemma batchAugRule_act_eq {n target s : ℕ} (hs : 0 < s) (h q R₂ : ℕ) [NeZero n]
    {T₀ T₁ t : ℕ} (hT₀ : T₁ = T₀ + 4 * s * q) (hge : T₁ ≤ t) (hlt : t < T₁ + R₂)
    (hist : Fin t → Fin n × Fin n) (u : Fin n) :
    (batchAugRule n target s hs h q R₂).act T₁ t hge hlt hist u =
      let pairs := canonicalPairMatching
        (semiRandomGraphOfHist (hist ∘ Fin.castLE (by omega : T₀ ≤ t)))
      let y₁ : Fin s → Fin n := fun i ↦ (unsatVertices pairs)[2 * i.1]?.getD 0
      let y₂ : Fin s → Fin n := fun i ↦ (unsatVertices pairs)[2 * i.1 + 1]?.getD 0
      let acc := armedList pairs y₁ hs q (histSlice hist T₀ (4 * s * q) (by omega))
      let rMap : Fin s × Fin q → Fin n := fun ij ↦
        (acc[ij.2.1 * s + ij.1.1]?.map (redV pairs)).getD 0
      let aug := augList rMap y₂ h (histSlice hist T₁ (t - T₁) (by omega))
      if batchActive pairs target s q ∧ acc.length = s * q ∧ aug.length < h then
        match findUnaugRed rMap aug u with | some ij => y₂ ij.1 | none => 0
      else 0 := by
  subst hT₀
  dsimp only [batchAugRule]
  have hT₀_le : 4 * s * q ≤ T₀ + 4 * s * q := Nat.le_add_left _ _
  simp only [hT₀_le, ↓reduceDIte]
  have hbody : ∀ {a : ℕ} (ha : a = T₀) (h1 : a ≤ t) (h2 : a + 4 * s * q ≤ t)
      (h3 : T₀ + 4 * s * q + (t - (T₀ + 4 * s * q)) ≤ t),
      (let pairs := canonicalPairMatching (semiRandomGraphOfHist (hist ∘ Fin.castLE h1))
       let y₁ : Fin s → Fin n := fun i ↦ (unsatVertices pairs)[2 * i.1]?.getD 0
       let y₂ : Fin s → Fin n := fun i ↦ (unsatVertices pairs)[2 * i.1 + 1]?.getD 0
       let acc := armedList pairs y₁ hs q (histSlice hist a (4 * s * q) h2)
       let rMap : Fin s × Fin q → Fin n := fun ij ↦
         (acc[ij.2.1 * s + ij.1.1]?.map (redV pairs)).getD 0
       let aug := augList rMap y₂ h (histSlice hist (T₀ + 4 * s * q) (t - (T₀ + 4 * s * q)) h3)
       if batchActive pairs target s q ∧ acc.length = s * q ∧ aug.length < h then
         match findUnaugRed rMap aug u with | some ij => y₂ ij.1 | none => 0
       else 0) =
      (let pairs := canonicalPairMatching
         (semiRandomGraphOfHist (hist ∘ Fin.castLE (by omega : T₀ ≤ t)))
       let y₁ : Fin s → Fin n := fun i ↦ (unsatVertices pairs)[2 * i.1]?.getD 0
       let y₂ : Fin s → Fin n := fun i ↦ (unsatVertices pairs)[2 * i.1 + 1]?.getD 0
       let acc := armedList pairs y₁ hs q (histSlice hist T₀ (4 * s * q) (by omega))
       let rMap : Fin s × Fin q → Fin n := fun ij ↦
         (acc[ij.2.1 * s + ij.1.1]?.map (redV pairs)).getD 0
       let aug := augList rMap y₂ h
         (histSlice hist (T₀ + 4 * s * q) (t - (T₀ + 4 * s * q)) (by omega))
       if batchActive pairs target s q ∧ acc.length = s * q ∧ aug.length < h then
         match findUnaugRed rMap aug u with | some ij => y₂ ij.1 | none => 0
       else 0) := by
    intro a ha _ _ _; subst ha; rfl
  exact hbody (Nat.add_sub_cancel T₀ (4 * s * q)) _ (by omega) (by omega)

private lemma mul_add_lt_mul {s q : ℕ} (ij : Fin s × Fin q) : ij.2.1 * s + ij.1.1 < s * q := by
  have h1 : ij.1.1 < s := ij.1.2
  have h2 : ij.2.1 + 1 ≤ q := ij.2.2
  calc ij.2.1 * s + ij.1.1 < ij.2.1 * s + s := Nat.add_lt_add_left h1 _
    _ = (ij.2.1 + 1) * s := by ring
    _ ≤ q * s := Nat.mul_le_mul_right s h2
    _ = s * q := Nat.mul_comm q s

private lemma mul_add_fin_injective {s q : ℕ} :
    Function.Injective (fun ij : Fin s × Fin q ↦ ij.2.1 * s + ij.1.1) := by
  intro ⟨⟨i₁, hi₁⟩, ⟨j₁, hj₁⟩⟩ ⟨⟨i₂, hi₂⟩, ⟨j₂, hj₂⟩⟩ heq; dsimp only at heq
  have hi : i₁ = i₂ := by
    have := congrArg (· % s) heq
    simpa [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hi₁, Nat.mod_eq_of_lt hi₂] using this
  subst hi
  have hj : j₁ = j₂ := Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_right_cancel heq)
  subst hj; rfl

private lemma semiRandomGraphOfHist_castLE_congr {n t₁ t₁' t₂ : ℕ} (h : t₁ = t₁')
    (hist : Fin t₂ → Fin n × Fin n) (h₁ : t₁ ≤ t₂) (h₂ : t₁' ≤ t₂) :
    semiRandomGraphOfHist (hist ∘ Fin.castLE h₁) =
      semiRandomGraphOfHist (hist ∘ Fin.castLE h₂) := by
  subst h; rfl

private lemma prob_batch_transition {n k : ℕ} [NeZero n] [NeZero k] (t₁ : ℕ)
    (ws₁ ws₂ : List (WindowRule n)) (S₁ : SemiRandomStrategy n k)
    {u_prev target s h q R₂ : ℕ}
    (hs_pos : 0 < s) (hh_pos : 1 ≤ h) (hhs : h ≤ s) (hq_pos : 1 ≤ q)
    (hs_target : s ≤ target + 1) (hu_target : u_prev ≤ target + h)
    (hcap : n ≤ 4 * (n / 2 - u_prev - s * q))
    (hdrift₂ : ((h - 1 : ℕ) : ℝ) ≤
      (2 / 3 : ℝ) * ((((s + 1 - h) * q : ℕ) : ℝ) / (n : ℝ)) * (R₂ : ℝ)) :
    let w₁ := batchArmRule n target s hs_pos q
    let w₂ := batchAugRule n target s hs_pos h q R₂
    let S := cleanupCont t₁ (ws₁ ++ w₁ :: w₂ :: ws₂) S₁
    let T₀ := t₁ + totalWindowLen ws₁
    let p₂ : ℝ := (((s + 1 - h) * q : ℕ) : ℝ) / (n : ℝ)
    (S.historyPMF T₀).toMeasure.real
        {hist₀ | n / 2 - maxMatchSize (semiRandomGraphOfHist hist₀) ≤ u_prev} -
      (Real.exp (-(s * q : ℝ) / 4) + Real.exp (-(R₂ : ℝ) * p₂ / 18)) ≤
      (S.historyPMF (T₀ + w₁.len + w₂.len)).toMeasure.real
        {hist₂ | n / 2 - maxMatchSize (semiRandomGraphOfHist hist₂) ≤ target} := by
  classical
  dsimp only
  let w₁ := batchArmRule n target s hs_pos q
  let w₂ := batchAugRule n target s hs_pos h q R₂
  let S := cleanupCont t₁ (ws₁ ++ w₁ :: w₂ :: ws₂) S₁
  let T₀ := t₁ + totalWindowLen ws₁; let T₁ := T₀ + w₁.len
  have hsq_pos : 1 ≤ s * q := Nat.mul_pos hs_pos hq_pos
  have hsq_le_half : s * q ≤ n / 2 - u_prev := by
    by_contra! hgt; have h0 : n / 2 - u_prev - s * q = 0 := by omega
    rw [h0] at hcap; have := NeZero.pos n; omega
  let Start₁ : (Fin T₀ → Fin n × Fin n) → Prop :=
    fun hist₀ ↦ n / 2 - maxMatchSize (semiRandomGraphOfHist hist₀) ≤ u_prev
  let Mid : (Fin T₁ → Fin n × Fin n) → Prop := fun hist₁ ↦
    let hist₀ := hist₁ ∘ Fin.castLE (Nat.le_add_right T₀ w₁.len)
    let pairs := canonicalPairMatching (semiRandomGraphOfHist hist₀)
    let y₁ : Fin s → Fin n := fun i ↦ (unsatVertices pairs)[2 * i.1]?.getD 0
    Start₁ hist₀ ∧ (n / 2 - pairs.length ≤ target ∨
      (batchActive pairs target s q ∧
        (armedList pairs y₁ hs_pos q (histSlice hist₁ T₀ w₁.len le_rfl)).length = s * q))
  let Phi₁ : ∀ r : ℕ, r ≤ w₁.len → (Fin (T₀ + r) → Fin n × Fin n) → ℕ := fun r _ hist ↦
    let pairs := canonicalPairMatching (semiRandomGraphOfHist
      (hist ∘ Fin.castLE (Nat.le_add_right T₀ r)))
    let y₁ : Fin s → Fin n := fun i ↦ (unsatVertices pairs)[2 * i.1]?.getD 0
    if batchActive pairs target s q then
      (armedList pairs y₁ hs_pos q (histSlice hist T₀ r le_rfl)).length
    else s * q
  let GoodU₁ : ∀ r : ℕ, r < w₁.len → (Fin (T₀ + r) → Fin n × Fin n) → Finset (Fin n) :=
    fun r _ hist ↦
      let pairs := canonicalPairMatching (semiRandomGraphOfHist
        (hist ∘ Fin.castLE (Nat.le_add_right T₀ r)))
      let y₁ : Fin s → Fin n := fun i ↦ (unsatVertices pairs)[2 * i.1]?.getD 0
      if batchActive pairs target s q then
        unusedPairVerticesFinset pairs (armedList pairs y₁ hs_pos q (histSlice hist T₀ r le_rfl))
      else Finset.univ
  have hwin₁ := prob_cleanupWindow t₁ ws₁ (w₂ :: ws₂) w₁ S₁
    Start₁ Mid Phi₁ GoodU₁ (s * q) (p := 1 / 2) (ε := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num)
    (fun _ ↦ by
      change ((s * q - 1 : ℕ) : ℝ) ≤ (1 / 2 - 1 / 4) * ((4 * s * q : ℕ) : ℝ)
      rw [Nat.cast_sub hsq_pos]; push_cast; linarith)
    (fun r hr hist u _ ↦ ?_) (fun r hr hist u _ hlt hu ↦ ?_)
    (fun r hr hist hst hlt ↦ ?_) (fun hist hst hM ↦ ?_)
  · have hw₁_exp : -(w₁.len : ℝ) * (1 / 4 : ℝ) ^ 2 / (2 * (1 / 2 : ℝ)) = -(s * q : ℝ) / 4 := by
      change -((4 * s * q : ℕ) : ℝ) * (1 / 4 : ℝ) ^ 2 / (2 * (1 / 2 : ℝ)) = _; push_cast; ring
    rw [hw₁_exp] at hwin₁
    let rem_min : ℕ := s + 1 - h; have hrem_pos : 1 ≤ rem_min := by dsimp only [rem_min]; omega
    let p₂ : ℝ := ((rem_min * q : ℕ) : ℝ) / (n : ℝ); let ε₂ : ℝ := p₂ / 3
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    have hp₂0 : 0 < p₂ := div_pos (Nat.cast_pos.mpr (Nat.mul_pos hrem_pos hq_pos)) hn_pos
    have hp₂1 : p₂ ≤ 1 := by
      dsimp only [p₂]; rw [div_le_one hn_pos]
      have : rem_min * q ≤ s * q := Nat.mul_le_mul_right q (by dsimp only [rem_min]; omega)
      exact_mod_cast this.trans (hsq_le_half.trans ((Nat.sub_le (n / 2) u_prev).trans
        (Nat.div_le_self n 2)))
    have hassoc : ws₁ ++ w₁ :: w₂ :: ws₂ = (ws₁ ++ [w₁]) ++ w₂ :: ws₂ := by simp
    have hT₁_eq : t₁ + totalWindowLen (ws₁ ++ [w₁]) = T₁ := by simp [T₁, T₀, Nat.add_assoc]
    let T₁' := t₁ + totalWindowLen (ws₁ ++ [w₁])
    have hT₀_sq : ∀ r, T₀ + 4 * s * q ≤ T₁' + r := fun r ↦ by
      have : w₁.len = 4 * s * q := rfl
      dsimp only [T₁'] at *; omega
    let Finish₂ : (Fin (T₁' + w₂.len) → Fin n × Fin n) → Prop :=
      fun hist₂ ↦ n / 2 - maxMatchSize (semiRandomGraphOfHist hist₂) ≤ target
    let Mid' : (Fin T₁' → Fin n × Fin n) → Prop := fun hist₁ ↦ Mid (hist₁ ∘ Fin.castLE hT₁_eq.ge)
    let Phi₂ : ∀ r : ℕ, r ≤ w₂.len → (Fin (T₁' + r) → Fin n × Fin n) → ℕ := fun r _ hist ↦
      let pairs := canonicalPairMatching (semiRandomGraphOfHist
        (hist ∘ Fin.castLE (by omega : T₀ ≤ T₁' + r)))
      let y₁ : Fin s → Fin n := fun i ↦ (unsatVertices pairs)[2 * i.1]?.getD 0
      let y₂ : Fin s → Fin n := fun i ↦ (unsatVertices pairs)[2 * i.1 + 1]?.getD 0
      let acc := armedList pairs y₁ hs_pos q (histSlice hist T₀ (4 * s * q) (hT₀_sq r))
      let rMap : Fin s × Fin q → Fin n := fun ij ↦
        (acc[ij.2.1 * s + ij.1.1]?.map (redV pairs)).getD 0
      if batchActive pairs target s q ∧ acc.length = s * q then
        (augList rMap y₂ h (histSlice hist T₁' r le_rfl)).length
      else h
    let GoodU₂ : ∀ r : ℕ, r < w₂.len → (Fin (T₁' + r) → Fin n × Fin n) → Finset (Fin n) :=
      fun r _ hist ↦
        let pairs := canonicalPairMatching (semiRandomGraphOfHist
          (hist ∘ Fin.castLE (by omega : T₀ ≤ T₁' + r)))
        let y₁ : Fin s → Fin n := fun i ↦ (unsatVertices pairs)[2 * i.1]?.getD 0
        let acc := armedList pairs y₁ hs_pos q (histSlice hist T₀ (4 * s * q) (hT₀_sq r))
        let rMap : Fin s × Fin q → Fin n := fun ij ↦
          (acc[ij.2.1 * s + ij.1.1]?.map (redV pairs)).getD 0
        if batchActive pairs target s q ∧ acc.length = s * q then
          unaugRedFinset rMap (augList rMap (fun i : Fin s ↦
            (unsatVertices pairs)[2 * i.1 + 1]?.getD 0) h (histSlice hist T₁' r le_rfl))
        else Finset.univ
    have hwin₂ := prob_cleanupWindow t₁ (ws₁ ++ [w₁]) ws₂ w₂ S₁
      Mid' Finish₂ Phi₂ GoodU₂ h (p := p₂) (ε := ε₂) hp₂0 hp₂1 (by positivity)
      (fun _ ↦ by
        rw [show p₂ - ε₂ = (2 / 3 : ℝ) * ((((s + 1 - h) * q : ℕ) : ℝ) / (n : ℝ)) by
          dsimp only [ε₂, p₂, rem_min]; ring]
        exact hdrift₂)
      (fun r hr hist u _ ↦ ?_) (fun r hr hist u _ hlt hu ↦ ?_)
      (fun r hr hist _ hlt ↦ ?_) (fun hist hmid hM₂ ↦ ?_)
    · rw [← hassoc] at hwin₂
      have hw₂_exp : -(w₂.len : ℝ) * ε₂ ^ 2 / (2 * p₂) = -(R₂ : ℝ) * p₂ / 18 := by
        change -(R₂ : ℝ) * (p₂ / 3) ^ 2 / (2 * p₂) = _; field_simp [hp₂0.ne']; ring
      rw [hw₂_exp] at hwin₂
      have hmid_eq : (S.historyPMF (t₁ + totalWindowLen (ws₁ ++ [w₁]))).toMeasure.real
          {hist₁ | Mid' hist₁} =
          (S.historyPMF T₁).toMeasure.real {hist₁ | Mid hist₁} :=
        prob_measureReal_pred_congr S hT₁_eq Mid
      have hfin_eq : (S.historyPMF (t₁ + totalWindowLen (ws₁ ++ [w₁]) + w₂.len)).toMeasure.real
          {hist₂ | Finish₂ hist₂} =
          (S.historyPMF (T₁ + w₂.len)).toMeasure.real
            {hist₂ | n / 2 - maxMatchSize (semiRandomGraphOfHist hist₂) ≤ target} :=
        prob_measureReal_match_congr S (by rw [hT₁_eq]) target
      dsimp only at hwin₁ hwin₂; rw [hmid_eq, hfin_eq] at hwin₂; linarith [hwin₁, hwin₂]
    · have hcast₀ : ∀ uv : Fin n × Fin n,
          (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist uv) ∘
            Fin.castLE (by omega : T₀ ≤ T₁' + (r + 1)) =
          hist ∘ Fin.castLE (by omega : T₀ ≤ T₁' + r) := fun uv ↦ funext fun i ↦
        Fin.snoc_castSucc (α := fun _ ↦ Fin n × Fin n) uv hist
          (Fin.castLE (by omega : T₀ ≤ T₁' + r) i)
      have hsl₁ : ∀ uv : Fin n × Fin n,
          histSlice (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist uv) T₀ (4 * s * q)
            (hT₀_sq (r + 1)) =
          histSlice hist T₀ (4 * s * q) (hT₀_sq r) := fun uv ↦
        histSlice_snoc_of_le hist uv (hT₀_sq r)
      dsimp only [Phi₂]; rw [hcast₀ _, hsl₁ _]
      split_ifs
      · rw [histSlice_snoc, augList_append_singleton]; exact le_length_augStep _ _ _ _ _
      · exact le_rfl
    · let uv : Fin n × Fin n :=
        (u, w₂.act T₁' (T₁' + r) (Nat.le_add_right _ r) (by omega) hist u)
      have hcast₀ : ∀ uv' : Fin n × Fin n,
          (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist uv') ∘
            Fin.castLE (by omega : T₀ ≤ T₁' + (r + 1)) =
          hist ∘ Fin.castLE (by omega : T₀ ≤ T₁' + r) := fun uv' ↦ funext fun i ↦
        Fin.snoc_castSucc (α := fun _ ↦ Fin n × Fin n) uv' hist
          (Fin.castLE (by omega : T₀ ≤ T₁' + r) i)
      have hsl₁ : ∀ uv' : Fin n × Fin n,
          histSlice (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist uv') T₀ (4 * s * q)
            (hT₀_sq (r + 1)) =
          histSlice hist T₀ (4 * s * q) (hT₀_sq r) := fun uv' ↦
        histSlice_snoc_of_le hist uv' (hT₀_sq r)
      dsimp only [Phi₂, GoodU₂] at hlt hu ⊢; rw [hcast₀ _, hsl₁ _]
      split_ifs at hlt hu ⊢ with hcond
      · rw [histSlice_snoc, augList_append_singleton]
        obtain ⟨ij, hij⟩ := Option.isSome_iff_exists.mp (findUnaugRed_isSome_of_mem hu)
        have hT₀_eq : T₁' = T₀ + 4 * s * q := hT₁_eq
        have hact_val : uv.2 = ((unsatVertices (canonicalPairMatching
            (semiRandomGraphOfHist (hist ∘ Fin.castLE (by omega : T₀ ≤ T₁' + r)))))[
              2 * ij.1.1 + 1]?.getD 0) := by
          dsimp only [uv, w₂]
          rw [batchAugRule_act_eq hs_pos h q R₂ hT₀_eq (Nat.le_add_right T₁' r)
            (Nat.add_lt_add_left hr T₁') hist u]
          have hsl_r : histSlice hist T₁' (T₁' + r - T₁') (by omega) =
              histSlice hist T₁' r le_rfl :=
            histSlice_congr hist _ _ rfl (Nat.add_sub_cancel_left T₁' r)
          dsimp only
          rw [hsl_r, ite_eq_left_iff.mpr fun h0 ↦ absurd ⟨hcond.1, hcond.2, hlt⟩ h0, hij]
        rw [length_augStep_eq_add_one hlt (by simpa [uv] using hij) hact_val]
      · omega
    · dsimp only [Phi₂, GoodU₂] at hlt ⊢; split_ifs at hlt ⊢ with hcond
      · obtain ⟨_, hacc⟩ := hcond
        let hist₀ := hist ∘ Fin.castLE (by omega : T₀ ≤ T₁' + r)
        let pairs := canonicalPairMatching (semiRandomGraphOfHist hist₀)
        have hp := isPairMatching_canonicalPairMatching (semiRandomGraphOfHist hist₀)
        let sl₁ := histSlice hist T₀ (4 * s * q) (hT₀_sq r)
        let y₁ : Fin s → Fin n := fun i ↦ (unsatVertices pairs)[2 * i.1]?.getD 0
        let acc := armedList pairs y₁ hs_pos q sl₁
        have hacc_nd := (armedList_invariant pairs y₁ hs_pos q sl₁).2.1
        let rMap : Fin s × Fin q → Fin n := fun ij ↦
          (acc[ij.2.1 * s + ij.1.1]?.map (redV pairs)).getD 0
        have hr_inj : Function.Injective rMap := fun ij₁ ij₂ heq ↦ by
          let k₁ := ij₁.2.1 * s + ij₁.1.1; let k₂ := ij₂.2.1 * s + ij₂.1.1
          have hk₁ : k₁ < acc.length := by
            rw [show acc.length = s * q from hacc]; dsimp only [k₁]; nlinarith [ij₁.1.2, ij₁.2.2]
          have hk₂ : k₂ < acc.length := by
            rw [show acc.length = s * q from hacc]; dsimp only [k₂]; nlinarith [ij₂.1.2, ij₂.2.2]
          have hr1_eq : rMap ij₁ = redV pairs (acc[k₁]'hk₁) := by
            dsimp only [rMap, k₁]; rw [List.getElem?_eq_getElem hk₁]; rfl
          have hr2_eq : rMap ij₂ = redV pairs (acc[k₂]'hk₂) := by
            dsimp only [rMap, k₂]; rw [List.getElem?_eq_getElem hk₂]; rfl
          have hr1 : rMap ij₁ = pairs[(acc[k₁].1).1].1 ∨ rMap ij₁ = pairs[(acc[k₁].1).1].2 := by
            rw [hr1_eq, redV_def]; split_ifs <;> simp
          have hr2 : rMap ij₁ = pairs[(acc[k₂].1).1].1 ∨ rMap ij₁ = pairs[(acc[k₂].1).1].2 := by
            rw [heq, hr2_eq, redV_def]; split_ifs <;> simp
          have hidx_eq : acc[k₁].1 = acc[k₂].1 := pairVertices_disjoint_indices hp.nodup hr1 hr2
          have hmap_eq : (acc.map Prod.fst)[k₁]'(by simp [hk₁]) =
              (acc.map Prod.fst)[k₂]'(by simp [hk₂]) := by simpa using hidx_eq
          exact mul_add_fin_injective ((List.Nodup.getElem_inj_iff hacc_nd).mp hmap_eq)
        let aug := augList rMap (fun i ↦ (unsatVertices pairs)[2 * i.1 + 1]?.getD 0) h
          (histSlice hist T₁' r le_rfl)
        have haug_lt : aug.length < h := hlt
        have hrem_le : rem_min ≤ s - aug.length := by dsimp only [rem_min]; omega
        rw [card_unaugRedFinset hr_inj aug (augList_invariant rMap _ h _).2.1,
          div_mul_cancel₀ _ hn_pos.ne']
        exact_mod_cast Nat.mul_le_mul_right q hrem_le
      · omega
    · let hist₁ : Fin T₁ → Fin n × Fin n := hist ∘ Fin.castLE (by omega)
      have hcomp : (hist ∘ Fin.castLE (Nat.le_add_right T₁' w₂.len)) ∘ Fin.castLE hT₁_eq.ge =
          hist₁ := funext fun i ↦ congrArg hist (Fin.ext rfl)
      have hmid_val : Mid hist₁ := by dsimp only [Mid'] at hmid; rwa [hcomp] at hmid
      let hist₀ := hist₁ ∘ Fin.castLE (Nat.le_add_right T₀ w₁.len)
      have hhist₀_eq : hist ∘ Fin.castLE (by omega : T₀ ≤ T₁' + w₂.len) = hist₀ :=
        funext fun _ ↦ rfl
      have hG₀₂ : semiRandomGraphOfHist hist₀ ≤ semiRandomGraphOfHist hist :=
        hhist₀_eq ▸ (semiRandomGraphOfHist_castLE_isSpanningSubgraph _ hist).le
      let pairs := canonicalPairMatching (semiRandomGraphOfHist hist₀)
      have hp := isPairMatching_canonicalPairMatching (semiRandomGraphOfHist hist₀)
      rcases hmid_val.2 with hdone | ⟨hact, hacc_mid⟩
      · dsimp only [pairs, hist₀] at *
        have hle_max := le_maxMatchSize_of_isPairMatching (hp.mono hG₀₂)
        change n / 2 - maxMatchSize (semiRandomGraphOfHist hist) ≤ target; omega
      · dsimp only [Phi₂] at hM₂
        have hsl₁_eq : histSlice hist T₀ (4 * s * q) (hT₀_sq w₂.len) =
            histSlice hist₁ T₀ w₁.len le_rfl := by
          dsimp only [hist₁]; rw [histSlice_castLE]
          exact histSlice_congr hist _ _ rfl rfl
        let pairs₂ := canonicalPairMatching (semiRandomGraphOfHist
          (hist ∘ Fin.castLE (by omega : T₀ ≤ T₁' + w₂.len)))
        have hcond : batchActive pairs₂ target s q ∧
            (armedList pairs₂ (fun i : Fin s ↦ (unsatVertices pairs₂)[2 * i.1]?.getD 0) hs_pos q
              (histSlice hist T₀ (4 * s * q) (hT₀_sq w₂.len))).length =
                s * q := by
          dsimp only [pairs₂]; rw [hhist₀_eq, hsl₁_eq]; exact ⟨hact, hacc_mid⟩
        rw [ite_eq_left_iff.mpr fun h0 ↦ absurd hcond h0, hhist₀_eq, hsl₁_eq] at hM₂
        let U := unsatVertices pairs
        have hU_len : 2 * s ≤ U.length := by dsimp only [U]; exact hact.2.1
        let y₁_fn : Fin s → Fin n := fun i ↦ U[2 * i.1]'(by omega)
        let y₂_fn : Fin s → Fin n := fun i ↦ U[2 * i.1 + 1]'(by omega)
        let y₁ : Fin s → Fin n := fun i ↦ U[2 * i.1]?.getD 0
        let y₂ : Fin s → Fin n := fun i ↦ U[2 * i.1 + 1]?.getD 0
        have hy₁_val : ∀ i : Fin s, y₁ i = y₁_fn i := fun i ↦ by
          dsimp only [y₁, y₁_fn]
          rw [List.getElem?_eq_getElem (by omega)]; rfl
        have hy₂_val : ∀ i : Fin s, y₂ i = y₂_fn i := fun i ↦ by
          dsimp only [y₂, y₂_fn]
          rw [List.getElem?_eq_getElem (by omega)]; rfl
        let sl₁ := histSlice hist₁ T₀ w₁.len le_rfl
        let acc := armedList pairs y₁ hs_pos q sl₁
        have hacc_len : acc.length = s * q := by
          dsimp only [acc, y₁, U, sl₁]; exact hacc_mid
        have harm_inv := armedList_invariant pairs y₁ hs_pos q sl₁
        let ebMap : Fin s × Fin q → Fin pairs.length × Bool := fun ij ↦
          acc[ij.2.1 * s + ij.1.1]'(hacc_len ▸ mul_add_lt_mul ij)
        let rMap : Fin s × Fin q → Fin n := fun ij ↦
          (acc[ij.2.1 * s + ij.1.1]?.map (redV pairs)).getD 0
        have hrMap_val : ∀ ij : Fin s × Fin q, rMap ij = redV pairs (ebMap ij) := fun ij ↦ by
          dsimp only [rMap, ebMap]
          rw [List.getElem?_eq_getElem (hacc_len ▸ mul_add_lt_mul ij)]; rfl
        let aug := augList rMap y₂ h (histSlice hist T₁' w₂.len le_rfl)
        have haug_inv := augList_invariant rMap y₂ h (histSlice hist T₁' w₂.len le_rfl)
        have haug_len : aug.length = h := le_antisymm haug_inv.1 hM₂
        have hU_nd := nodup_unsatVertices pairs
        have hy_disj : ∀ i : Fin s,
            y₁ i ∉ pairVertices pairs ∧ y₂ i ∉ pairVertices pairs ∧ y₁ i ≠ y₂ i := fun i ↦ by
          rw [hy₁_val i, hy₂_val i]
          exact ⟨(mem_unsatVertices_iff pairs _).mp (List.getElem_mem _),
            (mem_unsatVertices_iff pairs _).mp (List.getElem_mem _),
            fun heq ↦ by have := (List.Nodup.getElem_inj_iff hU_nd).mp heq; omega⟩
        have hy_inj : ∀ i₁ i₂ : Fin s, i₁ ≠ i₂ →
            y₁ i₁ ≠ y₁ i₂ ∧ y₁ i₁ ≠ y₂ i₂ ∧ y₂ i₁ ≠ y₁ i₂ ∧ y₂ i₁ ≠ y₂ i₂ := fun i₁ i₂ hne ↦ by
          have := Fin.val_ne_of_ne hne
          rw [hy₁_val i₁, hy₁_val i₂, hy₂_val i₁, hy₂_val i₂]
          exact ⟨fun h1 ↦ by have := (List.Nodup.getElem_inj_iff hU_nd).mp h1; omega,
            fun h2 ↦ by have := (List.Nodup.getElem_inj_iff hU_nd).mp h2; omega,
            fun h3 ↦ by have := (List.Nodup.getElem_inj_iff hU_nd).mp h3; omega,
            fun h4 ↦ by have := (List.Nodup.getElem_inj_iff hU_nd).mp h4; omega⟩
        have heb_inj : Function.Injective (Prod.fst ∘ ebMap) := fun ij₁ ij₂ heq ↦ by
          have hk₁ : ij₁.2.1 * s + ij₁.1.1 < acc.length := hacc_len ▸ mul_add_lt_mul ij₁
          have hk₂ : ij₂.2.1 * s + ij₂.1.1 < acc.length := hacc_len ▸ mul_add_lt_mul ij₂
          have hm : (acc.map Prod.fst)[ij₁.2.1 * s + ij₁.1.1]'(by
              rw [List.length_map]; exact hk₁) =
              (acc.map Prod.fst)[ij₂.2.1 * s + ij₂.1.1]'(by
              rw [List.length_map]; exact hk₂) := by
            rw [List.getElem_map, List.getElem_map]
            exact heq
          exact mul_add_fin_injective ((List.Nodup.getElem_inj_iff harm_inv.2.1).mp hm)
        have harm_link : ∀ ij : Fin s × Fin q,
            ∃ e : ℕ, (semiRandomGraphOfHist hist).IsLink e (greenV pairs (ebMap ij)) (y₁ ij.1) :=
          fun ij ↦ by
            let m := ij.2.1 * s + ij.1.1
            have hm : m < acc.length := hacc_len ▸ mul_add_lt_mul ij
            have hmem := harm_inv.2.2 m hm
            have hmod : (⟨m % s, Nat.mod_lt _ hs_pos⟩ : Fin s) = ij.1 := by
              ext; dsimp only [m]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ij.1.2]
            have hsl_rfl : histSlice hist T₀ w₁.len (by omega) = sl₁ := hsl₁_eq
            have hmem' : (greenV pairs (ebMap ij), y₁ ij.1) ∈
                histSlice hist T₀ w₁.len (by omega) := by
              rw [hsl_rfl, ← hmod]; exact hmem
            obtain ⟨e, _, _, he⟩ := exists_isLink_of_mem_histSlice hmem'; exact ⟨e, he⟩
        obtain ⟨pairs', hp', hlen'⟩ := exists_augmented_pairMatching hG₀₂ hp hy_disj hy_inj
          ebMap heb_inj harm_link aug haug_inv.2.1 fun ij hij ↦ by
            have hmem := haug_inv.2.2 ij hij
            rw [hrMap_val ij] at hmem
            obtain ⟨e, _, _, he⟩ := exists_isLink_of_mem_histSlice hmem; exact ⟨e, he⟩
        have hmax_ge : pairs.length + h ≤ maxMatchSize (semiRandomGraphOfHist hist) :=
          (hlen'.trans (by rw [haug_len])).symm ▸ le_maxMatchSize_of_isPairMatching hp'
        have hst₀ : n / 2 - pairs.length ≤ u_prev :=
          (length_canonicalPairMatching (semiRandomGraphOfHist hist₀)).symm ▸ hmid_val.1
        have hp_le := hp.length_le_div_two
        change n / 2 - maxMatchSize (semiRandomGraphOfHist hist) ≤ target; omega
  · have hcast₀ : ∀ uv : Fin n × Fin n,
        (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist uv) ∘
          Fin.castLE (Nat.le_add_right T₀ (r + 1)) =
        hist ∘ Fin.castLE (Nat.le_add_right T₀ r) := fun uv ↦ funext fun i ↦
      Fin.snoc_castSucc (α := fun _ ↦ Fin n × Fin n) uv hist
        (Fin.castLE (Nat.le_add_right T₀ r) i)
    dsimp only [Phi₁]; rw [hcast₀ _]; split_ifs
    · rw [histSlice_snoc, armedList_append_singleton]; exact le_length_armStep _ _ _ _ _ _
    · exact le_rfl
  · let uv : Fin n × Fin n := (u, w₁.act T₀ (T₀ + r) (Nat.le_add_right T₀ r) (by omega) hist u)
    have hcast₀ : ∀ uv' : Fin n × Fin n,
        (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist uv') ∘
          Fin.castLE (Nat.le_add_right T₀ (r + 1)) =
        hist ∘ Fin.castLE (Nat.le_add_right T₀ r) := fun uv' ↦ funext fun i ↦
      Fin.snoc_castSucc (α := fun _ ↦ Fin n × Fin n) uv' hist
        (Fin.castLE (Nat.le_add_right T₀ r) i)
    dsimp only [Phi₁, GoodU₁] at hlt hu ⊢; rw [hcast₀ _]; split_ifs at hlt hu ⊢ with hact
    · rw [histSlice_snoc, armedList_append_singleton]
      have hisSome := findUnusedPair_isSome_of_mem hu
      obtain ⟨eb, heb⟩ := Option.isSome_iff_exists.mp hisSome
      let pairs := canonicalPairMatching
        (semiRandomGraphOfHist (hist ∘ Fin.castLE (Nat.le_add_right T₀ r)))
      let y₁ : Fin s → Fin n := fun i ↦ (unsatVertices pairs)[2 * i.1]?.getD 0
      let acc := armedList pairs y₁ hs_pos q (histSlice hist T₀ r le_rfl)
      have hact_val : uv.2 = (unsatVertices pairs)[2 * (acc.length % s)]?.getD 0 := by
        dsimp only [uv, w₁, batchArmRule]
        have hcond : batchActive pairs target s q ∧
            (armedList pairs y₁ hs_pos q
              (histSlice hist T₀ (T₀ + r - T₀) (by omega))).length < s * q ∧
            (findUnusedPair pairs (armedList pairs y₁ hs_pos q
              (histSlice hist T₀ (T₀ + r - T₀) (by omega))) u).isSome := by
          simp only [Nat.add_sub_cancel_left]; exact ⟨hact, hlt, hisSome⟩
        rw [ite_eq_left_iff.mpr fun h0 ↦ absurd hcond h0]
        simp only [Nat.add_sub_cancel_left]; rfl
      rw [length_armStep_eq_add_one hlt (by simpa [uv] using heb) hact_val]
    · omega
  · dsimp only [Phi₁, GoodU₁] at hlt ⊢; split_ifs at hlt ⊢ with hact
    · let hist₀ := hist ∘ Fin.castLE (Nat.le_add_right T₀ r)
      let pairs := canonicalPairMatching (semiRandomGraphOfHist hist₀)
      have hp := isPairMatching_canonicalPairMatching (semiRandomGraphOfHist hist₀)
      rw [card_unusedPairVerticesFinset hp.nodup _ (armedList_invariant pairs _ hs_pos q _).2.1]
      have hst' : n / 2 - pairs.length ≤ u_prev :=
        (length_canonicalPairMatching (semiRandomGraphOfHist hist₀)).symm ▸ hst
      have hp_le := hp.length_le_div_two
      let y₁ : Fin s → Fin n := fun i ↦ (unsatVertices pairs)[2 * i.1]?.getD 0
      let acc := armedList pairs y₁ hs_pos q (histSlice hist T₀ r le_rfl)
      have hlen_lt : acc.length < s * q := hlt
      have hreal : (n : ℝ) ≤ 4 * ((pairs.length - acc.length : ℕ) : ℝ) := by
        exact_mod_cast (by omega : n ≤ 4 * (pairs.length - acc.length))
      push_cast; linarith
    · omega
  · refine ⟨hst, ?_⟩
    let hist₀ := hist ∘ Fin.castLE (Nat.le_add_right T₀ w₁.len)
    let pairs := canonicalPairMatching (semiRandomGraphOfHist hist₀)
    by_cases hdone : n / 2 - pairs.length ≤ target
    · exact Or.inl hdone
    · have hp := isPairMatching_canonicalPairMatching (semiRandomGraphOfHist hist₀)
      have hlen_eq : pairs.length = maxMatchSize (semiRandomGraphOfHist hist₀) :=
        length_canonicalPairMatching _
      have hdef_le : n / 2 - pairs.length ≤ u_prev := hlen_eq.symm ▸ hst
      have hp_le := hp.length_le_div_two
      have hact : batchActive pairs target s q := by
        dsimp only [batchActive]
        rw [length_unsatVertices hp.nodup]; dsimp only [pairs, hist₀] at *; omega
      dsimp only [Phi₁] at hM; rw [ite_eq_left_iff.mpr fun h0 ↦ absurd hact h0] at hM
      exact Or.inr ⟨hact, le_antisymm (armedList_invariant pairs _ hs_pos q _).1 hM⟩

end BatchEngine

/-! ### Section 2: Dyadic and Endgame Matching Clean-Up Schedule -/

section CleanupSchedule

private noncomputable def endgameCap (n : ℕ) : ℕ := ⌊Real.sqrt (Real.sqrt (n : ℝ))⌋₊ + 6
private noncomputable def endgameFactor (n : ℕ) : ℕ :=
  ⌊Real.sqrt (Real.sqrt (Real.sqrt (n : ℝ)))⌋₊ + 1
private noncomputable def endgameQ (n : ℕ) : ℕ := ⌊Real.sqrt (n : ℝ)⌋₊ + 1
private noncomputable def dyadicQ (n u : ℕ) : ℕ := ⌊Real.sqrt ((n : ℝ) / (4 * (u : ℝ)))⌋₊ + 1
private def dyadicFuel (n : ℕ) : ℕ := 4 * (Nat.log 2 n + 1)

private def dyadicCaps (b : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, u => if u ≤ b then [] else u :: dyadicCaps b fuel ((3 * u) / 4)

private noncomputable def dyadicBatchWindows (n : ℕ) [NeZero n] (u : ℕ) : List (WindowRule n) :=
  let target := (3 * u) / 4; let q := dyadicQ n u
  [batchArmRule n target (target + 1) (Nat.succ_pos _) q,
    batchAugRule n target (target + 1) (Nat.succ_pos _) (u - target) q (n / q + 1)]

private noncomputable def endgameBatchWindows (n : ℕ) [NeZero n] (u : ℕ) : List (WindowRule n) :=
  let q := endgameQ n
  [batchArmRule n (u - 1) 1 Nat.one_pos q,
    batchAugRule n (u - 1) 1 Nat.one_pos 1 q (q * endgameFactor n)]

private noncomputable def dyadicSchedule (n : ℕ) [NeZero n] : List ℕ → List (WindowRule n)
  | [] => []
  | u :: us => dyadicBatchWindows n u ++ dyadicSchedule n us

private noncomputable def endgameSchedule (n : ℕ) [NeZero n] : ℕ → List (WindowRule n)
  | 0 => []
  | u + 1 => endgameBatchWindows n (u + 1) ++ endgameSchedule n u

private noncomputable def cleanupSchedule (n u₀ : ℕ) [NeZero n] : List (WindowRule n) :=
  dyadicSchedule n (dyadicCaps (endgameCap n) (dyadicFuel n) u₀) ++
    endgameSchedule n (endgameCap n)

private lemma mul_sqrt_div_four_eq {u n : ℝ} (hu : 0 < u) :
    2 * u * Real.sqrt (n / (4 * u)) = Real.sqrt (u * n) := by
  rw [show 2 * u = Real.sqrt ((2 * u) ^ 2) from (Real.sqrt_sq (by positivity)).symm,
    ← Real.sqrt_mul (sq_nonneg _)]; congr 1; field_simp [hu.ne']; ring

private lemma dyadicFuel_exhausts {n u : ℕ} (hu : u ≤ n) (b : ℕ) :
    Nat.iterate (fun x ↦ (3 * x) / 4) (dyadicFuel n) u ≤ b := by
  suffices h0 : Nat.iterate (fun x ↦ (3 * x) / 4) (dyadicFuel n) u = 0 by omega
  have hstep : ∀ (m x : ℕ), ((Nat.iterate (fun y ↦ (3 * y) / 4) m x : ℕ) : ℝ) ≤
      (3 / 4 : ℝ) ^ m * (x : ℝ) := by
    intro m; induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro x; rw [Function.iterate_succ_apply]
      have h1 : (((3 * x) / 4 : ℕ) : ℝ) ≤ (3 / 4 : ℝ) * (x : ℝ) := by
        have : 4 * (((3 * x) / 4 : ℕ) : ℝ) ≤ 3 * (x : ℝ) := by exact_mod_cast Nat.mul_div_le _ 4
        linarith
      exact (ih _).trans ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq
        (by rw [pow_succ]; ring))
  have hpow_le : (3 / 4 : ℝ) ^ (dyadicFuel n) ≤ (1 / 2 : ℝ) ^ (Nat.log 2 n + 1) := by
    rw [dyadicFuel, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by norm_num : ((3 / 4 : ℝ) ^ 4) ≤ 1 / 2) _
  have hn_r : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) n
  have hlt1 : (3 / 4 : ℝ) ^ (dyadicFuel n) * (u : ℝ) < 1 :=
    ((mul_le_mul hpow_le (Nat.cast_le.mpr hu) (Nat.cast_nonneg u) (by positivity)).trans_lt
      (mul_lt_mul_of_pos_left hn_r (by positivity))).trans_eq (by rw [← mul_pow]; norm_num)
  have hnat_lt : Nat.iterate (fun y ↦ (3 * y) / 4) (dyadicFuel n) u < 1 := by
    exact_mod_cast (hstep (dyadicFuel n) u).trans_lt hlt1
  omega

private lemma totalWindowLen_dyadicSchedule_le {n : ℕ} [NeZero n] (b : ℕ) :
    ∀ (fuel u : ℕ), 16 * u ≤ n →
      (totalWindowLen (dyadicSchedule n (dyadicCaps b fuel u)) : ℝ) ≤
        38 * Real.sqrt ((u : ℝ) * (n : ℝ)) + (fuel : ℝ) := by
  intro fuel; induction fuel with
  | zero =>
    intro _ _
    simp only [dyadicCaps, dyadicSchedule, totalWindowLen_nil, Nat.cast_zero]
    positivity
  | succ f ih =>
    intro u hu16; simp only [dyadicCaps]; split_ifs with hub
    · simp only [dyadicSchedule, totalWindowLen_nil, Nat.cast_zero]; positivity
    · push Not at hub; rw [dyadicSchedule, totalWindowLen_append]; push_cast
      have hih := ih ((3 * u) / 4) (by omega)
      let target := (3 * u) / 4; let s := target + 1; let q := dyadicQ n u
      rw [show totalWindowLen (dyadicBatchWindows n u) = 4 * s * q + (n / q + 1) by
        simp [dyadicBatchWindows, batchArmRule, batchAugRule, target, s, q]]
      have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
      have hq_le : (q : ℝ) ≤ Real.sqrt ((n : ℝ) / (4 * (u : ℝ))) + 1 := by
        dsimp only [q, dyadicQ]; push_cast
        linarith [Nat.floor_le (Real.sqrt_nonneg ((n : ℝ) / (4 * (u : ℝ))))]
      have hq_gt : Real.sqrt ((n : ℝ) / (4 * (u : ℝ))) < (q : ℝ) := by
        dsimp only [q, dyadicQ]; push_cast; exact Nat.lt_floor_add_one _
      have hroot_id := mul_sqrt_div_four_eq (n := (n : ℝ)) hu_pos
      have h4u_le : 4 * (u : ℝ) ≤ Real.sqrt ((u : ℝ) * (n : ℝ)) := by
        have h16 : (16 : ℝ) * (u : ℝ) ≤ (n : ℝ) := by exact_mod_cast hu16
        simpa [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 4 * (u : ℝ))] using
          Real.sqrt_le_sqrt (show (4 * (u : ℝ)) ^ 2 ≤ (u : ℝ) * (n : ℝ) by nlinarith)
      have hR₁_le : 4 * (s : ℝ) * (q : ℝ) ≤ 3 * Real.sqrt ((u : ℝ) * (n : ℝ)) := by
        have hs_le : (s : ℝ) ≤ (u : ℝ) := Nat.cast_le.mpr (by dsimp only [s, target]; omega)
        have h1 : 4 * (s : ℝ) * (q : ℝ) ≤ 4 * (u : ℝ) * (q : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs_le (by norm_num)) (by positivity)
        have h2 := mul_le_mul_of_nonneg_left hq_le (by positivity : (0 : ℝ) ≤ 4 * (u : ℝ))
        linarith
      have hR₂_le : ((n / q : ℕ) : ℝ) + 1 ≤ 2 * Real.sqrt ((u : ℝ) * (n : ℝ)) + 1 := by
        have hnat_le : ((n / q : ℕ) : ℝ) * (q : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast Nat.div_mul_le_self n q
        have hrt_pos : 0 < Real.sqrt ((n : ℝ) / (4 * (u : ℝ))) := Real.sqrt_pos.mpr (by positivity)
        have hmul_q : ((n / q : ℕ) : ℝ) * Real.sqrt ((n : ℝ) / (4 * (u : ℝ))) ≤ (n : ℝ) :=
          (mul_le_mul_of_nonneg_left hq_gt.le (Nat.cast_nonneg _)).trans hnat_le
        have hsq_id : Real.sqrt ((n : ℝ) / (4 * (u : ℝ))) *
            (2 * Real.sqrt ((u : ℝ) * (n : ℝ))) = (n : ℝ) := by
          rw [← hroot_id]
          have hsq := Real.mul_self_sqrt (show 0 ≤ (n : ℝ) / (4 * (u : ℝ)) by positivity)
          calc
            Real.sqrt ((n : ℝ) / (4 * (u : ℝ))) *
                (2 * (2 * (u : ℝ) * Real.sqrt ((n : ℝ) / (4 * (u : ℝ)))))
              = 4 * (u : ℝ) * (Real.sqrt ((n : ℝ) / (4 * (u : ℝ))) *
                  Real.sqrt ((n : ℝ) / (4 * (u : ℝ)))) := by ring
            _ = 4 * (u : ℝ) * ((n : ℝ) / (4 * (u : ℝ))) := by rw [hsq]
            _ = (n : ℝ) := by field_simp [hu_pos.ne']
        nlinarith
      have hsqrt_step : Real.sqrt (((((3 * u) / 4 : ℕ) : ℝ)) * (n : ℝ)) ≤
          (13 / 15 : ℝ) * Real.sqrt ((u : ℝ) * (n : ℝ)) := by
        have h34 : (((3 * u) / 4 : ℕ) : ℝ) ≤ (3 / 4 : ℝ) * (u : ℝ) := by
          have : 4 * (((3 * u) / 4 : ℕ) : ℝ) ≤ 3 * (u : ℝ) := by exact_mod_cast Nat.mul_div_le _ 4
          linarith
        have hsq : ((((3 * u) / 4 : ℕ) : ℝ)) * (n : ℝ) ≤
            (13 / 15 : ℝ) ^ 2 * ((u : ℝ) * (n : ℝ)) := by
          have : (3 / 4 : ℝ) ≤ (13 / 15 : ℝ) ^ 2 := by norm_num
          nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))]
        exact (Real.sqrt_le_sqrt hsq).trans_eq
          (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)])
      have hrt_nn : 0 ≤ Real.sqrt ((u : ℝ) * (n : ℝ)) := Real.sqrt_nonneg _
      push_cast; nlinarith

private lemma totalWindowLen_endgameSchedule {n : ℕ} [NeZero n] (b : ℕ) :
    totalWindowLen (endgameSchedule n b) = b * (4 * endgameQ n + endgameQ n * endgameFactor n) := by
  induction b with
  | zero => simp [endgameSchedule]
  | succ b ih =>
    rw [endgameSchedule, totalWindowLen_append, ih]
    simp [endgameBatchWindows, batchArmRule, batchAugRule, Nat.succ_mul]; omega

private lemma prob_dyadicSchedule_transition {n k : ℕ} [NeZero n] [NeZero k] (t₁ : ℕ)
    (ws₁ ws₂ : List (WindowRule n)) (S₁ : SemiRandomStrategy n k) (b : ℕ) (hb : 6 ≤ b) :
    ∀ (fuel u : ℕ), 16 * u ≤ n →
      (∀ x, b < x → 16 * x ≤ n → n ≤ 4 * (n / 2 - x - ((3 * x) / 4 + 1) * dyadicQ n x)) →
      let ws := dyadicSchedule n (dyadicCaps b fuel u)
      let S := cleanupCont t₁ (ws₁ ++ ws ++ ws₂) S₁
      let T₀ := t₁ + totalWindowLen ws₁
      let u_end := max b (Nat.iterate (fun x ↦ (3 * x) / 4) fuel u)
      (S.historyPMF T₀).toMeasure.real
          {hist₀ | n / 2 - maxMatchSize (semiRandomGraphOfHist hist₀) ≤ u} -
        (fuel : ℝ) * (Real.exp (-(Real.sqrt ((b : ℝ) * (n : ℝ)) / 16)) +
          Real.exp (-((b : ℝ) / 36))) ≤
        (S.historyPMF (T₀ + totalWindowLen ws)).toMeasure.real
          {hist | n / 2 - maxMatchSize (semiRandomGraphOfHist hist) ≤ u_end} := by
  intro fuel; induction fuel generalizing ws₁ with
  | zero =>
    intro u _ _
    dsimp only
    rw [show dyadicSchedule n (dyadicCaps b 0 u) = [] from rfl, totalWindowLen_nil, add_zero]
    simp only [Nat.cast_zero, zero_mul, sub_zero, Function.iterate_zero, id_eq]
    exact measureReal_mono (fun _ h ↦ le_trans (Set.mem_ofPred.mp h) (le_max_right b u))
      (measure_ne_top _ _)
  | succ f ih =>
    intro u hu16 hcap_all
    by_cases hub : u ≤ b
    · have hws : dyadicSchedule n (dyadicCaps b (f + 1) u) = [] := by
        simp [dyadicCaps, dyadicSchedule, hub]
      dsimp only
      rw [hws, totalWindowLen_nil, add_zero]
      have hsub : ((cleanupCont t₁ (ws₁ ++ [] ++ ws₂) S₁).historyPMF
            (t₁ + totalWindowLen ws₁)).toMeasure.real
              {hist₀ | n / 2 - maxMatchSize (semiRandomGraphOfHist hist₀) ≤ u} ≤
          ((cleanupCont t₁ (ws₁ ++ [] ++ ws₂) S₁).historyPMF
            (t₁ + totalWindowLen ws₁)).toMeasure.real
              {hist | n / 2 - maxMatchSize (semiRandomGraphOfHist hist) ≤
                max b ((fun x ↦ 3 * x / 4)^[f + 1] u)} :=
        measureReal_mono (fun _ h ↦ le_trans (Set.mem_ofPred.mp h) (hub.trans (le_max_left _ _)))
          (measure_ne_top _ _)
      have hnn : 0 ≤ ((f + 1 : ℕ) : ℝ) * (Real.exp (-(Real.sqrt ((b : ℝ) * (n : ℝ)) / 16)) +
          Real.exp (-((b : ℝ) / 36))) := by positivity
      linarith
    · push Not at hub
      let target := (3 * u) / 4; let s := target + 1; let h := u - target; let q := dyadicQ n u
      let w₁ := batchArmRule n target s (Nat.succ_pos _) q
      let w₂ := batchAugRule n target s (Nat.succ_pos _) h q (n / q + 1)
      let rest := dyadicSchedule n (dyadicCaps b f target)
      have hcap_u : n ≤ 4 * (n / 2 - u - s * q) := hcap_all u hub hu16
      have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
      have hq_pos : 1 ≤ q := Nat.succ_le_succ (Nat.zero_le _)
      have hmul_n : (n : ℝ) ≤ (q : ℝ) * ((n / q + 1 : ℕ) : ℝ) := by
        have hlt : n < q * (n / q + 1) := by
          have := Nat.lt_div_mul_add (a := n) (by omega : 0 < q)
          linarith [Nat.mul_add q (n / q) 1, Nat.mul_comm q (n / q)]
        exact_mod_cast le_of_lt hlt
      have hprod_ge : ((s + 1 - h : ℕ) : ℝ) ≤
          ((((s + 1 - h) * q : ℕ) : ℝ) / (n : ℝ)) * ((n / q + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_mul, div_mul_eq_mul_div, le_div_iff₀ hn_pos]
        exact (mul_le_mul_of_nonneg_left hmul_n (Nat.cast_nonneg _)).trans_eq (by ring)
      have hdrift₂ : ((h - 1 : ℕ) : ℝ) ≤
          (2 / 3 : ℝ) * ((((s + 1 - h) * q : ℕ) : ℝ) / (n : ℝ)) * ((n / q + 1 : ℕ) : ℝ) := by
        have h3h_r : 3 * ((h - 1 : ℕ) : ℝ) ≤ 2 * ((s + 1 - h : ℕ) : ℝ) := by
          exact_mod_cast (by dsimp only [s, h, target]; omega : 3 * (h - 1) ≤ 2 * (s + 1 - h))
        linarith [mul_le_mul_of_nonneg_left hprod_ge (show (0 : ℝ) ≤ 2 / 3 by norm_num)]
      have hstep := prob_batch_transition t₁ ws₁ (rest ++ ws₂) S₁
        (u_prev := u) (target := target) (s := s) (h := h) (q := q) (R₂ := n / q + 1)
        (Nat.succ_pos _) (by dsimp only [h, target]; omega)
        (by dsimp only [s, h, target]; omega) hq_pos le_rfl (by dsimp only [h, target]; omega)
        hcap_u hdrift₂
      have hih := ih (ws₁ := ws₁ ++ [w₁, w₂]) target (by dsimp only [target]; omega) hcap_all
      have hroot_id := mul_sqrt_div_four_eq (n := (n : ℝ)) hu_pos
      have hq_gt : Real.sqrt ((n : ℝ) / (4 * (u : ℝ))) < (q : ℝ) := by
        dsimp only [q, dyadicQ]; push_cast; exact Nat.lt_floor_add_one _
      have hexp1 : Real.exp (-(s * q : ℝ) / 4) ≤
          Real.exp (-(Real.sqrt ((b : ℝ) * (n : ℝ)) / 16)) := by
        refine Real.exp_le_exp.mpr ?_
        have hs_ge : (u : ℝ) / 2 ≤ (s : ℝ) := by
          have : (u : ℝ) ≤ 2 * (s : ℝ) := by
            exact_mod_cast (by dsimp only [s, target]; omega : u ≤ 2 * s)
          linarith
        have hsqrt_mono : Real.sqrt ((b : ℝ) * (n : ℝ)) ≤ Real.sqrt ((u : ℝ) * (n : ℝ)) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hub.le) hn_pos.le)
        have h1 := mul_le_mul_of_nonneg_left hq_gt.le (by positivity : (0 : ℝ) ≤ (u : ℝ) / 2)
        have h2 := mul_le_mul_of_nonneg_right hs_ge (by positivity : (0 : ℝ) ≤ (q : ℝ))
        linarith
      have hexp2 : Real.exp (-((n / q + 1 : ℕ) : ℝ) *
          ((((s + 1 - h) * q : ℕ) : ℝ) / (n : ℝ)) / 18) ≤ Real.exp (-((b : ℝ) / 36)) := by
        refine Real.exp_le_exp.mpr ?_
        have hrem_ge : (b : ℝ) / 2 ≤ ((s + 1 - h : ℕ) : ℝ) := by
          have : (b : ℝ) ≤ 2 * ((s + 1 - h : ℕ) : ℝ) := by
            exact_mod_cast (by dsimp only [s, h, target]; omega : b ≤ 2 * (s + 1 - h))
          linarith
        have hcomm : -((n / q + 1 : ℕ) : ℝ) * ((((s + 1 - h) * q : ℕ) : ℝ) / (n : ℝ)) / 18 =
            -(((((s + 1 - h) * q : ℕ) : ℝ) / (n : ℝ)) * ((n / q + 1 : ℕ) : ℝ)) / 18 := by ring
        rw [hcomm]; linarith
      have hws_eq : dyadicSchedule n (dyadicCaps b (f + 1) u) = w₁ :: w₂ :: rest := by
        simp [dyadicCaps, dyadicSchedule, dyadicBatchWindows, not_le.mpr hub, w₁, w₂, rest,
          target, s, h, q]
      have hlist1 : ws₁ ++ w₁ :: w₂ :: (rest ++ ws₂) =
          ws₁ ++ dyadicSchedule n (dyadicCaps b (f + 1) u) ++ ws₂ := by
        rw [hws_eq]; simp [List.append_assoc]
      have hlist2 : (ws₁ ++ [w₁, w₂]) ++ rest ++ ws₂ =
          ws₁ ++ dyadicSchedule n (dyadicCaps b (f + 1) u) ++ ws₂ := by
        rw [hws_eq]; simp [List.append_assoc]
      have hlen1 : t₁ + totalWindowLen (ws₁ ++ [w₁, w₂]) =
          t₁ + totalWindowLen ws₁ + w₁.len + w₂.len := by simp [Nat.add_assoc]
      have hlen2 : t₁ + totalWindowLen ws₁ + w₁.len + w₂.len + totalWindowLen rest =
          t₁ + totalWindowLen ws₁ +
            totalWindowLen (dyadicSchedule n (dyadicCaps b (f + 1) u)) := by
        rw [hws_eq]; simp [Nat.add_assoc]
      dsimp only at hstep hih ⊢
      rw [hlist1] at hstep; rw [hlist2, hlen1, hlen2] at hih
      dsimp only [target] at hih; rw [Function.iterate_succ_apply]; push_cast; linarith

private lemma prob_endgameSchedule_transition {n k : ℕ} [NeZero n] [NeZero k] (t₁ : ℕ)
    (ws₁ ws₂ : List (WindowRule n)) (S₁ : SemiRandomStrategy n k) :
    ∀ (b : ℕ), n ≤ 4 * (n / 2 - b - endgameQ n) →
      let ws := endgameSchedule n b
      let S := cleanupCont t₁ (ws₁ ++ ws ++ ws₂) S₁
      let T₀ := t₁ + totalWindowLen ws₁
      (S.historyPMF T₀).toMeasure.real
          {hist₀ | n / 2 - maxMatchSize (semiRandomGraphOfHist hist₀) ≤ b} -
        (b : ℝ) * (Real.exp (-(endgameQ n : ℝ) / 4) +
          Real.exp (-(endgameFactor n : ℝ) / 18)) ≤
        (S.historyPMF (T₀ + totalWindowLen ws)).toMeasure.real
          {hist | n / 2 - maxMatchSize (semiRandomGraphOfHist hist) ≤ 0} := by
  intro b; induction b generalizing ws₁ with
  | zero =>
    intro _
    dsimp only; rw [show endgameSchedule n 0 = [] from rfl]
    simp only [Nat.cast_zero, zero_mul, sub_zero, List.append_nil]
    exact le_of_eq (prob_measureReal_match_congr _ (by rw [totalWindowLen_nil, add_zero]) 0)
  | succ b ih =>
    intro hcap; let q := endgameQ n; let F := endgameFactor n
    let w₁ := batchArmRule n b 1 Nat.one_pos q
    let w₂ := batchAugRule n b 1 Nat.one_pos 1 q (q * F)
    let rest := endgameSchedule n b
    have hstep := prob_batch_transition t₁ ws₁ (rest ++ ws₂) S₁
      (u_prev := b + 1) (target := b) (s := 1) (h := 1) (q := q) (R₂ := q * F)
      Nat.one_pos le_rfl le_rfl (Nat.succ_le_succ (Nat.zero_le _)) (by omega) le_rfl
      (by simpa using hcap)
      (by simp only [Nat.sub_self, Nat.cast_zero]; positivity)
    have hih := ih (ws₁ := ws₁ ++ [w₁, w₂]) (by omega)
    have hexp2 : Real.exp (-((q * F : ℕ) : ℝ) * (((1 * q : ℕ) : ℝ) / (n : ℝ)) / 18) ≤
        Real.exp (-(F : ℝ) / 18) := by
      refine Real.exp_le_exp.mpr ?_
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
      have hq_gt : Real.sqrt (n : ℝ) < (q : ℝ) := by
        dsimp only [q, endgameQ]; push_cast; exact Nat.lt_floor_add_one _
      have hn_le_q2 : (n : ℝ) ≤ (q : ℝ) ^ 2 := by
        rw [← Real.sq_sqrt hn_pos.le]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hq_gt.le 2
      have hge : (F : ℝ) ≤ ((q * F : ℕ) : ℝ) * (((1 * q : ℕ) : ℝ) / (n : ℝ)) := by
        rw [Nat.cast_mul, Nat.one_mul, mul_div_assoc', le_div_iff₀ hn_pos]
        nlinarith [(Nat.cast_nonneg F : (0 : ℝ) ≤ (F : ℝ))]
      have hneg : -((q * F : ℕ) : ℝ) * (((1 * q : ℕ) : ℝ) / (n : ℝ)) / 18 =
          -(((q * F : ℕ) : ℝ) * (((1 * q : ℕ) : ℝ) / (n : ℝ))) / 18 := by ring
      rw [hneg]; linarith
    have hws_eq : endgameSchedule n (b + 1) = w₁ :: w₂ :: rest := rfl
    have hlist1 : ws₁ ++ w₁ :: w₂ :: (rest ++ ws₂) =
        ws₁ ++ endgameSchedule n (b + 1) ++ ws₂ := by rw [hws_eq]; simp [List.append_assoc]
    have hlist2 : (ws₁ ++ [w₁, w₂]) ++ rest ++ ws₂ =
        ws₁ ++ endgameSchedule n (b + 1) ++ ws₂ := by rw [hws_eq]; simp [List.append_assoc]
    have hlen1 : t₁ + totalWindowLen (ws₁ ++ [w₁, w₂]) =
        t₁ + totalWindowLen ws₁ + w₁.len + w₂.len := by simp [Nat.add_assoc]
    have hlen2 : t₁ + totalWindowLen ws₁ + w₁.len + w₂.len + totalWindowLen rest =
        t₁ + totalWindowLen ws₁ + totalWindowLen (endgameSchedule n (b + 1)) := by
      rw [hws_eq]; simp [Nat.add_assoc]
    dsimp only at hstep hih ⊢; rw [hlist1] at hstep; rw [hlist2, hlen1, hlen2] at hih
    have h1q : -((1 : ℕ) * (q : ℝ)) / 4 = -(q : ℝ) / 4 := by simp
    rw [h1q] at hstep; push_cast; linarith

private lemma eighth_root_bounds {n : ℕ} (hn : 10000 ≤ n) :
    let r := Real.sqrt (Real.sqrt (Real.sqrt (n : ℝ)))
    1 ≤ r ∧ r ^ 2 = Real.sqrt (Real.sqrt (n : ℝ)) ∧ r ^ 4 = Real.sqrt (n : ℝ) ∧
      r ^ 8 = (n : ℝ) ∧ 10 ≤ r ^ 2 := by
  dsimp only; set r := Real.sqrt (Real.sqrt (Real.sqrt (n : ℝ)))
  have h100 : (100 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [show (100 : ℝ) = Real.sqrt (100 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hr2 : r ^ 2 = Real.sqrt (Real.sqrt (n : ℝ)) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hr4 : r ^ 4 = Real.sqrt (n : ℝ) := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hr2, Real.sq_sqrt (Real.sqrt_nonneg _)]
  have hr8 : r ^ 8 = (n : ℝ) := by
    rw [show (8 : ℕ) = 4 * 2 by rfl, pow_mul, hr4, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hr2_ge10 : 10 ≤ r ^ 2 := by
    rw [hr2, show (10 : ℝ) = Real.sqrt (10 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by linarith)
  have hr1 : 1 ≤ r := by nlinarith [Real.sqrt_nonneg (Real.sqrt (Real.sqrt (n : ℝ)))]
  exact ⟨hr1, hr2, hr4, hr8, hr2_ge10⟩

private lemma cleanup_cap_eventually :
    ∀ᶠ n : ℕ in Filter.atTop,
      (∀ x, endgameCap n < x → 16 * x ≤ n →
        n ≤ 4 * (n / 2 - x - ((3 * x) / 4 + 1) * dyadicQ n x)) ∧
      n ≤ 4 * (n / 2 - endgameCap n - endgameQ n) := by
  filter_upwards [eventually_ge_atTop (10000 : ℕ)] with n hn
  have hn_r : (10000 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) / 100 := by
    simpa [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (n : ℝ) / 100)] using
      Real.sqrt_le_sqrt (show (n : ℝ) ≤ ((n : ℝ) / 100) ^ 2 by nlinarith)
  have hrt4_le : Real.sqrt (Real.sqrt (n : ℝ)) ≤ (n : ℝ) / 100 :=
    (Real.sqrt_le_sqrt (by linarith : Real.sqrt (n : ℝ) ≤ (n : ℝ))).trans hsqrt_le
  have hendQ_le : (endgameQ n : ℝ) ≤ (n : ℝ) / 100 + 1 := by
    dsimp only [endgameQ]; push_cast; linarith [Nat.floor_le (Real.sqrt_nonneg (n : ℝ))]
  have hendCap_le : (endgameCap n : ℝ) ≤ (n : ℝ) / 100 + 6 := by
    dsimp only [endgameCap]; push_cast
    linarith [Nat.floor_le (Real.sqrt_nonneg (Real.sqrt (n : ℝ)))]
  refine ⟨fun x hx hx16 ↦ ?_, ?_⟩
  · have hx_ge7 : 7 ≤ x := by dsimp only [endgameCap] at hx; omega
    have hx_pos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr (by omega)
    have hroot := mul_sqrt_div_four_eq (n := (n : ℝ)) hx_pos
    have hq_le : (dyadicQ n x : ℝ) ≤ Real.sqrt ((n : ℝ) / (4 * (x : ℝ))) + 1 := by
      dsimp only [dyadicQ]; push_cast
      linarith [Nat.floor_le (Real.sqrt_nonneg ((n : ℝ) / (4 * (x : ℝ))))]
    have h3x4_le : (((3 * x) / 4 + 1 : ℕ) : ℝ) ≤ (3 / 4 : ℝ) * (x : ℝ) + 1 := by
      have : 4 * (((3 * x) / 4 : ℕ) : ℝ) ≤ 3 * (x : ℝ) := by exact_mod_cast Nat.mul_div_le _ 4
      push_cast; linarith
    have hrt_div_le : Real.sqrt ((n : ℝ) / (4 * (x : ℝ))) ≤ (n : ℝ) / 100 := by
      have hdiv_le : (n : ℝ) / (4 * (x : ℝ)) ≤ (n : ℝ) := by
        have hx7_r : (7 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx_ge7
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      exact (Real.sqrt_le_sqrt hdiv_le).trans hsqrt_le
    have hprod_le : ((((3 * x) / 4 + 1) * dyadicQ n x : ℕ) : ℝ) ≤
        (3 / 8 : ℝ) * Real.sqrt ((x : ℝ) * (n : ℝ)) + (3 / 4 : ℝ) * (x : ℝ) +
          (n : ℝ) / 100 + 1 := by
      rw [Nat.cast_mul]
      have h1 : (((3 * x) / 4 + 1 : ℕ) : ℝ) * (dyadicQ n x : ℝ) ≤
          ((3 / 4 : ℝ) * (x : ℝ) + 1) * (Real.sqrt ((n : ℝ) / (4 * (x : ℝ))) + 1) :=
        mul_le_mul h3x4_le hq_le (Nat.cast_nonneg _) (by positivity)
      have h2 : ((3 / 4 : ℝ) * (x : ℝ) + 1) * (Real.sqrt ((n : ℝ) / (4 * (x : ℝ))) + 1) =
          (3 / 8 : ℝ) * (2 * (x : ℝ) * Real.sqrt ((n : ℝ) / (4 * (x : ℝ)))) +
            (3 / 4 : ℝ) * (x : ℝ) + Real.sqrt ((n : ℝ) / (4 * (x : ℝ))) + 1 := by ring
      rw [h2, hroot] at h1; linarith
    have h16 : (16 : ℝ) * (x : ℝ) ≤ (n : ℝ) := by exact_mod_cast hx16
    have hsqrt_xn : Real.sqrt ((x : ℝ) * (n : ℝ)) ≤ (n : ℝ) / 4 := by
      simpa [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (n : ℝ) / 4)] using
        Real.sqrt_le_sqrt (show (x : ℝ) * (n : ℝ) ≤ ((n : ℝ) / 4) ^ 2 by nlinarith)
    have hsum_nat : 4 * (x + ((3 * x) / 4 + 1) * dyadicQ n x) + 8 ≤ n := by
      exact_mod_cast (by push_cast at hprod_le ⊢; linarith :
        4 * ((x + ((3 * x) / 4 + 1) * dyadicQ n x : ℕ) : ℝ) + 8 ≤ (n : ℝ))
    omega
  · have hsum_nat : 4 * (endgameCap n + endgameQ n) + 8 ≤ n := by
      exact_mod_cast (by push_cast; linarith :
        4 * ((endgameCap n + endgameQ n : ℕ) : ℝ) + 8 ≤ (n : ℝ))
    omega

private lemma cleanup_err_tendsto_zero :
    Tendsto (fun n : ℕ ↦
      (dyadicFuel n : ℝ) * (Real.exp (-(Real.sqrt ((endgameCap n : ℝ) * (n : ℝ)) / 16)) +
        Real.exp (-((endgameCap n : ℝ) / 36))) +
      (endgameCap n : ℝ) * (Real.exp (-(endgameQ n : ℝ) / 4) +
        Real.exp (-(endgameFactor n : ℝ) / 18))) Filter.atTop (nhds 0) := by
  have hsqrt8 : Tendsto (fun n : ℕ ↦ Real.sqrt (Real.sqrt (Real.sqrt (n : ℝ))))
      Filter.atTop Filter.atTop :=
    ((Real.tendsto_sqrt_atTop.comp Real.tendsto_sqrt_atTop).comp Real.tendsto_sqrt_atTop).comp
      tendsto_natCast_atTop_atTop
  have hpow_exp : Tendsto (fun x : ℝ ↦ x ^ 9 * Real.exp (-(1 / 36 : ℝ) * x))
      Filter.atTop (nhds 0) := by
    have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 9).comp
      (Tendsto.const_mul_atTop (show (0 : ℝ) < 1 / 36 by norm_num) tendsto_id)
    have h3 := h2.const_mul (((1 / 36 : ℝ) ^ 9)⁻¹); rw [mul_zero] at h3
    refine h3.congr fun x ↦ ?_
    rw [Function.comp_apply, id_eq, mul_pow, ← mul_assoc, ← mul_assoc,
      inv_mul_cancel₀ (by positivity), one_mul, neg_mul]
  have hdom : Tendsto (fun n : ℕ ↦ 16 * (Real.sqrt (Real.sqrt (Real.sqrt (n : ℝ))) ^ 9 *
      Real.exp (-(1 / 36 : ℝ) * Real.sqrt (Real.sqrt (Real.sqrt (n : ℝ))))))
      Filter.atTop (nhds 0) := by simpa using (hpow_exp.comp hsqrt8).const_mul 16
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
    (Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [eventually_ge_atTop (10000 : ℕ)] with n hn
  obtain ⟨hr1, hr2, hr4, hr8, _⟩ := eighth_root_bounds hn
  set r := Real.sqrt (Real.sqrt (Real.sqrt (n : ℝ)))
  have hr_le_r2 : r ≤ r ^ 2 := by nlinarith
  have hr_le_r4 : r ≤ r ^ 4 := by nlinarith [show r ^ 2 ≤ r ^ 4 by nlinarith]
  have hcap_gt : r ^ 2 < (endgameCap n : ℝ) := by
    rw [hr2]; dsimp only [endgameCap]; push_cast
    linarith [Nat.lt_floor_add_one (Real.sqrt (Real.sqrt (n : ℝ)))]
  have hQ_gt : r ^ 4 < (endgameQ n : ℝ) := by
    rw [hr4]; dsimp only [endgameQ]; push_cast; linarith [Nat.lt_floor_add_one (Real.sqrt (n : ℝ))]
  have hF_ge : r ≤ (endgameFactor n : ℝ) := by
    dsimp only [endgameFactor]; push_cast; exact (Nat.lt_floor_add_one r).le
  have hbn_ge : r ≤ Real.sqrt ((endgameCap n : ℝ) * (n : ℝ)) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (by omega)
    simpa [Real.sqrt_sq (by linarith : 0 ≤ r)] using
      Real.sqrt_le_sqrt (show r ^ 2 ≤ (endgameCap n : ℝ) * (n : ℝ) by nlinarith)
  have hr89 : r ^ 8 ≤ r ^ 9 := by rw [pow_succ]; nlinarith [pow_nonneg (by linarith : 0 ≤ r) 8]
  have hfuel_le : (dyadicFuel n : ℝ) ≤ 4 * r ^ 9 := by
    have hlog : Nat.log 2 n + 1 ≤ n := Nat.log_lt_self 2 (x := n) (by omega)
    have h1 : (dyadicFuel n : ℝ) ≤ 4 * (n : ℝ) := by
      dsimp only [dyadicFuel]; exact_mod_cast Nat.mul_le_mul_left 4 hlog
    linarith
  have hcap_le : (endgameCap n : ℝ) ≤ 4 * r ^ 9 := by
    have h2 : (endgameCap n : ℝ) ≤ r ^ 2 + 6 := by
      rw [hr2]; dsimp only [endgameCap]; push_cast
      linarith [Nat.floor_le (Real.sqrt_nonneg (Real.sqrt (n : ℝ)))]
    have h6 : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 6 ≤ n)
    have hr28 : r ^ 2 ≤ r ^ 8 := by
      have : r ^ 4 ≤ r ^ 8 := by
        rw [show (8 : ℕ) = 4 + 4 by rfl, pow_add]; nlinarith [pow_pos (by linarith : 0 < r) 4]
      nlinarith
    linarith
  have he1 : Real.exp (-(Real.sqrt ((endgameCap n : ℝ) * (n : ℝ)) / 16)) ≤
      Real.exp (-(1 / 36 : ℝ) * r) := Real.exp_le_exp.mpr (by linarith)
  have he2 : Real.exp (-((endgameCap n : ℝ) / 36)) ≤ Real.exp (-(1 / 36 : ℝ) * r) :=
    Real.exp_le_exp.mpr (by linarith)
  have he3 : Real.exp (-(endgameQ n : ℝ) / 4) ≤ Real.exp (-(1 / 36 : ℝ) * r) :=
    Real.exp_le_exp.mpr (by linarith)
  have he4 : Real.exp (-(endgameFactor n : ℝ) / 18) ≤ Real.exp (-(1 / 36 : ℝ) * r) :=
    Real.exp_le_exp.mpr (by linarith)
  have ht1 := mul_le_mul hfuel_le (add_le_add he1 he2) (by positivity) (by positivity)
  have ht2 := mul_le_mul hcap_le (add_le_add he3 he4) (by positivity) (by positivity)
  linarith

private lemma cleanup_extra_div_tendsto_zero :
    Tendsto (fun n : ℕ ↦ ((dyadicFuel n : ℝ) +
      (endgameCap n : ℝ) * (4 * (endgameQ n : ℝ) + (endgameQ n : ℝ) * (endgameFactor n : ℝ))) /
      (n : ℝ)) Filter.atTop (nhds 0) := by
  have hsqrt8 : Tendsto (fun n : ℕ ↦ Real.sqrt (Real.sqrt (Real.sqrt (n : ℝ))))
      Filter.atTop Filter.atTop :=
    ((Real.tendsto_sqrt_atTop.comp Real.tendsto_sqrt_atTop).comp Real.tendsto_sqrt_atTop).comp
      tendsto_natCast_atTop_atTop
  have hdom : Tendsto (fun n : ℕ ↦ 32 * (Real.sqrt (Real.sqrt (Real.sqrt (n : ℝ))))⁻¹)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hsqrt8).const_mul 32
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
    (Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [eventually_ge_atTop (10000 : ℕ)] with n hn
  obtain ⟨hr1, hr2, hr4, hr8, hr2_ge10⟩ := eighth_root_bounds hn
  set r := Real.sqrt (Real.sqrt (Real.sqrt (n : ℝ)))
  have hr_pos : 0 < r := by linarith
  have hcap_le : (endgameCap n : ℝ) ≤ 2 * r ^ 2 := by
    dsimp only [endgameCap]; push_cast
    linarith [Nat.floor_le (Real.sqrt_nonneg (Real.sqrt (n : ℝ))), hr2]
  have hQ_le : (endgameQ n : ℝ) ≤ 2 * r ^ 4 := by
    dsimp only [endgameQ]; push_cast
    have hr4_ge : 1 ≤ r ^ 4 := by nlinarith
    linarith [Nat.floor_le (Real.sqrt_nonneg (n : ℝ)), hr4]
  have hF_le : (endgameFactor n : ℝ) ≤ 2 * r := by
    dsimp only [endgameFactor]; push_cast
    linarith [Nat.floor_le (Real.sqrt_nonneg (Real.sqrt (Real.sqrt (n : ℝ))))]
  have hfuel_le : (dyadicFuel n : ℝ) ≤ 4 * r ^ 7 := by
    have hsq_le : (Nat.log 2 n) ^ 2 ≤ n := by
      by_cases hm : Nat.log 2 n ≤ 4
      · nlinarith
      · have hind : ∀ m : ℕ, 4 ≤ m → m ^ 2 ≤ 2 ^ m := fun m hm ↦ by
          induction m, hm using Nat.le_induction with
          | base => norm_num
          | succ m hm ih =>
            calc (m + 1) ^ 2 ≤ 2 * m ^ 2 := by nlinarith
              _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
              _ = 2 ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        exact (hind (Nat.log 2 n) (by omega)).trans (Nat.pow_log_le_self 2 (by omega))
    have hlog_r : ((Nat.log 2 n : ℕ) : ℝ) ≤ r ^ 4 := by
      rw [hr4]; simpa [Real.sqrt_sq (Nat.cast_nonneg (Nat.log 2 n))] using
        Real.sqrt_le_sqrt (show ((Nat.log 2 n : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) by exact_mod_cast hsq_le)
    have hr47 : r ^ 4 + 1 ≤ r ^ 7 := by
      have hr3_ge : 2 ≤ r ^ 3 := by nlinarith
      have hr4_ge : 1 ≤ r ^ 4 := by nlinarith
      rw [show (7 : ℕ) = 4 + 3 by rfl, pow_add]; nlinarith
    dsimp only [dyadicFuel]; push_cast; linarith
  have hterm_le : (endgameCap n : ℝ) * (4 * (endgameQ n : ℝ) +
      (endgameQ n : ℝ) * (endgameFactor n : ℝ)) ≤ 24 * r ^ 7 := by
    have hmul := mul_le_mul hQ_le hF_le (Nat.cast_nonneg _) (by positivity)
    have hinner : 4 * (endgameQ n : ℝ) + (endgameQ n : ℝ) * (endgameFactor n : ℝ) ≤
        8 * r ^ 4 + 4 * r ^ 5 := by linarith [show 2 * r ^ 4 * (2 * r) = 4 * r ^ 5 by ring]
    have hprod := mul_le_mul hcap_le hinner (by positivity) (by positivity)
    have hr67 : r ^ 6 ≤ r ^ 7 := by rw [pow_succ]; nlinarith [pow_nonneg hr_pos.le 6]
    have hring : 2 * r ^ 2 * (8 * r ^ 4 + 4 * r ^ 5) = 16 * r ^ 6 + 8 * r ^ 7 := by ring
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_le_iff₀ hn_pos, ← hr8,
    show 32 * r⁻¹ * r ^ 8 = 32 * r ^ 7 by field_simp [hr_pos.ne']]
  linarith

private lemma prob_cleanupSchedule_transition {n k : ℕ} [NeZero n] [NeZero k] (t₁ u₀ : ℕ)
    (S₁ : SemiRandomStrategy n k) (hu16 : 16 * u₀ ≤ n)
    (hcap₁ : ∀ x, endgameCap n < x → 16 * x ≤ n →
      n ≤ 4 * (n / 2 - x - ((3 * x) / 4 + 1) * dyadicQ n x))
    (hcap₂ : n ≤ 4 * (n / 2 - endgameCap n - endgameQ n)) :
    let ws := cleanupSchedule n u₀
    let S := cleanupCont t₁ ws S₁
    S₁.probGraph (hasMatchingSizeGe (n / 2 - u₀)) t₁ -
      ((dyadicFuel n : ℝ) * (Real.exp (-(Real.sqrt ((endgameCap n : ℝ) * (n : ℝ)) / 16)) +
          Real.exp (-((endgameCap n : ℝ) / 36))) +
        (endgameCap n : ℝ) * (Real.exp (-(endgameQ n : ℝ) / 4) +
          Real.exp (-(endgameFactor n : ℝ) / 18))) ≤
      S.probGraph nearPerfectMatchingProp (t₁ + totalWindowLen ws) := by
  dsimp only
  let ws_d := dyadicSchedule n (dyadicCaps (endgameCap n) (dyadicFuel n) u₀)
  let ws_e := endgameSchedule n (endgameCap n)
  let S := cleanupCont t₁ (ws_d ++ ws_e) S₁
  have h1 := prob_dyadicSchedule_transition t₁ [] ws_e S₁ (endgameCap n)
    (by dsimp only [endgameCap]; omega) (dyadicFuel n) u₀ hu16 hcap₁
  have h2 := prob_endgameSchedule_transition t₁ ws_d [] S₁ (endgameCap n) hcap₂
  dsimp only at h1 h2
  simp only [List.nil_append, List.append_nil] at h1 h2
  rw [max_eq_left (dyadicFuel_exhausts (by omega) (endgameCap n))] at h1
  rw [prob_measureReal_match_congr S (by rw [totalWindowLen_nil, add_zero]) u₀] at h1
  rw [prob_measureReal_match_congr S (by rw [totalWindowLen_nil, add_zero]) (endgameCap n)] at h1
  have hstart : (S.historyPMF t₁).toMeasure.real
        {hist₀ | n / 2 - maxMatchSize (semiRandomGraphOfHist hist₀) ≤ u₀} =
      S₁.probGraph (hasMatchingSizeGe (n / 2 - u₀)) t₁ := by
    rw [SemiRandomStrategy.probGraph_def, historyPMF_cleanupCont_self]
    congr 2; ext hist; simp only [hasMatchingSizeGe_iff_le_maxMatchSize]
    have := maxMatchSize_le_div_two (semiRandomGraphOfHist hist); omega
  have hfin : (S.historyPMF (t₁ + totalWindowLen ws_d + totalWindowLen ws_e)).toMeasure.real
        {hist | n / 2 - maxMatchSize (semiRandomGraphOfHist hist) ≤ 0} =
      S.probGraph nearPerfectMatchingProp (t₁ + totalWindowLen (cleanupSchedule n u₀)) := by
    rw [SemiRandomStrategy.probGraph_def, cleanupSchedule, totalWindowLen_append, ← Nat.add_assoc]
    congr 2; ext hist
    simp only [← hasMatchingSizeGe_div_two_iff_nearPerfectMatchingProp,
      hasMatchingSizeGe_iff_le_maxMatchSize]
    omega
  rw [hstart] at h1; rw [hfin] at h2
  dsimp only [ws_d, ws_e, S] at h1 h2 ⊢
  dsimp only [cleanupSchedule] at h2 ⊢
  linarith

private lemma cleanup_rounds_le_linear {n : ℕ} [NeZero n] {ε δ : ℝ} (hε0 : 0 < ε)
    (hε_le : ε ≤ 1 / 8)
    (hextra : ((dyadicFuel n : ℝ) + (endgameCap n : ℝ) *
      (4 * (endgameQ n : ℝ) + (endgameQ n : ℝ) * (endgameFactor n : ℝ))) / (n : ℝ) < δ) :
    let u₀ := ⌊ε * ((n / 2 : ℕ) : ℝ)⌋₊
    16 * u₀ ≤ n ∧
      (totalWindowLen (cleanupSchedule n u₀) : ℝ) ≤ (30 * Real.sqrt ε + δ) * (n : ℝ) := by
  dsimp only; set u₀ := ⌊ε * ((n / 2 : ℕ) : ℝ)⌋₊
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hu_le : (u₀ : ℝ) ≤ ε * ((n : ℝ) / 2) := by
    have h1 : (u₀ : ℝ) ≤ ε * ((n / 2 : ℕ) : ℝ) := Nat.floor_le (by positivity)
    have h2 : 2 * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n 2
    nlinarith
  have hu16 : 16 * u₀ ≤ n := by exact_mod_cast (by nlinarith : (16 : ℝ) * (u₀ : ℝ) ≤ (n : ℝ))
  refine ⟨hu16, ?_⟩
  rw [cleanupSchedule, totalWindowLen_append, totalWindowLen_endgameSchedule]
  have hdy := totalWindowLen_dyadicSchedule_le (n := n) (endgameCap n) (dyadicFuel n) u₀ hu16
  have hrt : Real.sqrt ((u₀ : ℝ) * (n : ℝ)) ≤ Real.sqrt (ε / 2) * (n : ℝ) :=
    (Real.sqrt_le_sqrt (by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))] :
      (u₀ : ℝ) * (n : ℝ) ≤ (ε / 2) * (n : ℝ) ^ 2)).trans_eq
      (by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (Nat.cast_nonneg n)])
  have h38 : 38 * Real.sqrt (ε / 2) ≤ 30 * Real.sqrt ε := by
    rw [show Real.sqrt (ε / 2) = Real.sqrt (1 / 2 : ℝ) * Real.sqrt ε by
      rw [← Real.sqrt_mul (by norm_num)]; congr 1; ring]
    have hsq : (38 * Real.sqrt (1 / 2 : ℝ)) ^ 2 ≤ 30 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg (1 / 2 : ℝ), Real.sqrt_nonneg ε]
  have h38n : 38 * Real.sqrt (ε / 2) * (n : ℝ) ≤ 30 * Real.sqrt ε * (n : ℝ) :=
    mul_le_mul_of_nonneg_right h38 (Nat.cast_nonneg _)
  have hextra_mul := (div_lt_iff₀ hn_pos).mp hextra
  push_cast; linarith

private lemma limsup_add_const_le_of_le {u : ℕ → ℝ≥0∞} {a b : ℝ≥0∞}
    (hu : Filter.limsup u Filter.atTop ≤ a) :
    Filter.limsup (fun n ↦ u n + b) Filter.atTop ≤ a + b := by
  refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
  rcases eq_or_ne c ⊤ with rfl | _
  · exact le_top
  have hbc : b ≤ c := le_trans le_add_self hc.le
  have hcb : a < c - b := by
    by_contra! h
    have hle : c ≤ a + b := by
      rw [← add_tsub_cancel_of_le hbc, add_comm a b]
      exact add_le_add_right h b
    exact absurd hc (not_lt_of_ge hle)
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [Filter.eventually_lt_of_limsup_lt (hu.trans_lt hcb)] with n hn
  rw [← add_tsub_cancel_of_le hbc, add_comm (u n) b]
  exact add_le_add_right hn.le b

/-- **Matching Clean-Up Reduction (All Orders, Near-Perfect Matching)**: if for `0 < ε ≤ 1 / 8` and
every `q ∈ (0, 1)` eventually some strategy achieves `hasMatchingSizeGe (n / 2 - ⌊ε * (n / 2)⌋₊)`
by round `t₁ n` (leaving at most `ε n + 1` unsaturated vertices) with
`limsup (t₁ n / n) ≤ ENNReal.ofReal c` (`0 ≤ c`), then
`semiRandomTau nearPerfectMatchingProp k ≤ ENNReal.ofReal (c + 30 * √ε)`.
Note `30 * √(10^{-14}) = 3 * 10^{-6} ≤ 10^{-5}`. -/
theorem semiRandomTau_nearPerfectMatchingProp_le_of_hasMatchingSizeGe {k : ℕ} (hk : 1 ≤ k)
    {c ε : ℝ} (hc : 0 ≤ c) (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 8) {t₁ : ℕ → ℕ}
    (ht₁ : Filter.limsup (fun n : ℕ ↦ (t₁ n : ℝ≥0∞) / (n : ℝ≥0∞)) Filter.atTop ≤ ENNReal.ofReal c)
    (hS₁ : ∀ q ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ n in Filter.atTop,
      ∀ [NeZero n], ∃ S : SemiRandomStrategy n k,
        q ≤ S.probGraph (hasMatchingSizeGe (n / 2 - ⌊ε * ((n / 2 : ℕ) : ℝ)⌋₊)) (t₁ n)) :
    semiRandomTau nearPerfectMatchingProp k ≤ ENNReal.ofReal (c + 30 * Real.sqrt ε) := by
  let _ : NeZero k := ⟨by omega⟩
  have hfor_delta : ∀ δ : ℝ, 0 < δ →
      semiRandomTau nearPerfectMatchingProp k ≤ ENNReal.ofReal (c + 30 * Real.sqrt ε + δ) := by
    intro δ hδ
    let u₀ : ℕ → ℕ := fun n ↦ ⌊ε * ((n / 2 : ℕ) : ℝ)⌋₊
    let t_tot : ℕ → ℕ := fun n ↦
      if h : 0 < n then
        let _ : NeZero n := ⟨Nat.ne_of_gt h⟩
        t₁ n + totalWindowLen (cleanupSchedule n (u₀ n))
      else 0
    refine semiRandomTau_le_of_eventually_exists isMonotoneGraphProp_nearPerfectMatchingProp
      (t := t_tot) ?_ ?_
    · have hlim_extra : ∀ᶠ n : ℕ in Filter.atTop,
          (t_tot n : ℝ≥0∞) / (n : ℝ≥0∞) ≤
            (t₁ n : ℝ≥0∞) / (n : ℝ≥0∞) + ENNReal.ofReal (30 * Real.sqrt ε + δ) := by
        filter_upwards [eventually_gt_atTop 0,
          cleanup_extra_div_tendsto_zero.eventually (Iio_mem_nhds hδ)] with n hn hextra
        let _ : NeZero n := ⟨Nat.ne_of_gt hn⟩
        rw [show t_tot n = t₁ n + totalWindowLen (cleanupSchedule n (u₀ n)) by simp [t_tot, hn],
          Nat.cast_add, ENNReal.add_div]
        refine add_le_add le_rfl ?_
        have hn_ne : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
        rw [ENNReal.div_le_iff_le_mul (Or.inl hn_ne) (Or.inl (ENNReal.natCast_ne_top n)),
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast n,
          ← ENNReal.ofReal_mul' (Nat.cast_nonneg n)]
        exact ENNReal.ofReal_le_ofReal (cleanup_rounds_le_linear hε0 hε_le hextra).2
      calc
        Filter.limsup (fun n : ℕ ↦ (t_tot n : ℝ≥0∞) / (n : ℝ≥0∞)) Filter.atTop
          ≤ Filter.limsup (fun n : ℕ ↦
              (t₁ n : ℝ≥0∞) / (n : ℝ≥0∞) + ENNReal.ofReal (30 * Real.sqrt ε + δ)) Filter.atTop :=
            limsup_le_limsup hlim_extra
        _ ≤ ENNReal.ofReal c + ENNReal.ofReal (30 * Real.sqrt ε + δ) :=
            limsup_add_const_le_of_le ht₁
        _ = ENNReal.ofReal (c + 30 * Real.sqrt ε + δ) := by
            rw [← ENNReal.ofReal_add hc (by positivity), add_assoc]
    · intro q hq
      have hq' : (q + 1) / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hq.1, hq.2], by linarith [hq.2]⟩
      filter_upwards [eventually_gt_atTop 0, hS₁ ((q + 1) / 2) hq', cleanup_cap_eventually,
        cleanup_err_tendsto_zero.eventually
          (Iio_mem_nhds (show 0 < (1 - q) / 2 by linarith [hq.2])),
        cleanup_extra_div_tendsto_zero.eventually (Iio_mem_nhds hδ)] with
        n hn hS hcap herr hextra _
      obtain ⟨S₁, hS₁_prob⟩ := hS
      have htr := prob_cleanupSchedule_transition (t₁ n) (u₀ n) S₁
        (cleanup_rounds_le_linear hε0 hε_le hextra).1 hcap.1 hcap.2
      dsimp only [u₀] at htr
      exact ⟨cleanupCont (t₁ n) (cleanupSchedule n (u₀ n)) S₁, by
        rw [show t_tot n = t₁ n + totalWindowLen (cleanupSchedule n (u₀ n)) by simp [t_tot, hn]]
        linarith⟩
  have hne_top : semiRandomTau nearPerfectMatchingProp k ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hfor_delta 1 zero_lt_one)
  rw [← ENNReal.ofReal_toReal hne_top]
  exact ENNReal.ofReal_le_ofReal (le_of_forall_pos_le_add fun δ hδ ↦
    ENNReal.toReal_le_of_le_ofReal (by positivity) (hfor_delta δ hδ))

/-- **Matching Clean-Up Reduction (Even Orders, Perfect Matching)**: if for `0 < ε ≤ 1 / 8` and
every `q ∈ (0, 1)` eventually on `n = 2 * m` some strategy achieves
`hasMatchingSizeGe (m - ⌊ε * m⌋₊)` by round `t₁ m` (leaving at most `2 * ε * m = ε * (2 * m)`
unsaturated vertices) with `limsup (t₁ m / (2 * m)) ≤ ENNReal.ofReal c` (`0 ≤ c`), then
`evenSemiRandomTau perfectMatchingProp k ≤ ENNReal.ofReal (c + 30 * √ε)`.
For `ε = 10^{-14}`, `30 * √ε = 3 * 10^{-6} ≤ 10^{-5}`. -/
theorem evenSemiRandomTau_perfectMatchingProp_le_of_hasMatchingSizeGe {k : ℕ} (hk : 1 ≤ k)
    {c ε : ℝ} (hc : 0 ≤ c) (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 8) {t₁ : ℕ → ℕ}
    (ht₁ : Filter.limsup (fun m : ℕ ↦ (t₁ m : ℝ≥0∞) / ((2 * m : ℕ) : ℝ≥0∞)) Filter.atTop ≤
      ENNReal.ofReal c)
    (hS₁ : ∀ q ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ m in Filter.atTop,
      ∀ [NeZero (2 * m)], ∃ S : SemiRandomStrategy (2 * m) k,
        q ≤ S.probGraph (hasMatchingSizeGe (m - ⌊ε * (m : ℝ)⌋₊)) (t₁ m)) :
    evenSemiRandomTau perfectMatchingProp k ≤ ENNReal.ofReal (c + 30 * Real.sqrt ε) := by
  let _ : NeZero k := ⟨by omega⟩
  have heven_tend : Tendsto (fun m : ℕ ↦ 2 * m) Filter.atTop Filter.atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩
  have hfor_delta : ∀ δ : ℝ, 0 < δ →
      evenSemiRandomTau perfectMatchingProp k ≤ ENNReal.ofReal (c + 30 * Real.sqrt ε + δ) := by
    intro δ hδ
    let u₀ : ℕ → ℕ := fun m ↦ ⌊ε * (m : ℝ)⌋₊
    let t_tot : ℕ → ℕ := fun m ↦
      if h : 0 < m then
        let _ : NeZero (2 * m) := ⟨by omega⟩
        t₁ m + totalWindowLen (cleanupSchedule (2 * m) (u₀ m))
      else 0
    refine evenSemiRandomTau_le_of_eventually_exists isMonotoneGraphProp_perfectMatchingProp
      (t := t_tot) ?_ ?_
    · have hlim_extra : ∀ᶠ m : ℕ in Filter.atTop,
          (t_tot m : ℝ≥0∞) / ((2 * m : ℕ) : ℝ≥0∞) ≤
            (t₁ m : ℝ≥0∞) / ((2 * m : ℕ) : ℝ≥0∞) + ENNReal.ofReal (30 * Real.sqrt ε + δ) := by
        filter_upwards [eventually_gt_atTop 0,
          (cleanup_extra_div_tendsto_zero.comp heven_tend).eventually (Iio_mem_nhds hδ)] with
          m hm hextra
        let _ : NeZero (2 * m) := ⟨by omega⟩
        rw [show t_tot m = t₁ m + totalWindowLen (cleanupSchedule (2 * m) (u₀ m)) by
          simp [t_tot, hm], Nat.cast_add, ENNReal.add_div]
        refine add_le_add le_rfl ?_
        have h2m_ne : ((2 * m : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [ENNReal.div_le_iff_le_mul (Or.inl h2m_ne) (Or.inl (ENNReal.natCast_ne_top _)),
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast (2 * m),
          ← ENNReal.ofReal_mul' (Nat.cast_nonneg _)]
        have hlin := (cleanup_rounds_le_linear (n := 2 * m) hε0 hε_le hextra).2
        rw [show (2 * m) / 2 = m by omega] at hlin
        exact ENNReal.ofReal_le_ofReal hlin
      calc
        Filter.limsup (fun m : ℕ ↦ (t_tot m : ℝ≥0∞) / ((2 * m : ℕ) : ℝ≥0∞)) Filter.atTop
          ≤ Filter.limsup (fun m : ℕ ↦
              (t₁ m : ℝ≥0∞) / ((2 * m : ℕ) : ℝ≥0∞) + ENNReal.ofReal (30 * Real.sqrt ε + δ))
              Filter.atTop := limsup_le_limsup hlim_extra
        _ ≤ ENNReal.ofReal c + ENNReal.ofReal (30 * Real.sqrt ε + δ) :=
            limsup_add_const_le_of_le ht₁
        _ = ENNReal.ofReal (c + 30 * Real.sqrt ε + δ) := by
            rw [← ENNReal.ofReal_add hc (by positivity), add_assoc]
    · intro q hq
      have hq' : (q + 1) / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hq.1, hq.2], by linarith [hq.2]⟩
      filter_upwards [eventually_gt_atTop 0, hS₁ ((q + 1) / 2) hq',
        heven_tend.eventually cleanup_cap_eventually,
        (cleanup_err_tendsto_zero.comp heven_tend).eventually
          (Iio_mem_nhds (show 0 < (1 - q) / 2 by linarith [hq.2])),
        (cleanup_extra_div_tendsto_zero.comp heven_tend).eventually (Iio_mem_nhds hδ)] with
        m hm hS hcap herr hextra _
      obtain ⟨S₁, hS₁_prob⟩ := hS
      have hlin := (cleanup_rounds_le_linear (n := 2 * m) hε0 hε_le hextra).1
      rw [show (2 * m) / 2 = m by omega] at hlin
      have htr := prob_cleanupSchedule_transition (n := 2 * m) (t₁ m) (u₀ m) S₁ hlin
        hcap.1 hcap.2
      rw [show (2 * m) / 2 = m by omega] at htr
      dsimp only [u₀] at htr
      let S := cleanupCont (t₁ m) (cleanupSchedule (2 * m) (u₀ m)) S₁
      have hprob_eq : S.probGraph nearPerfectMatchingProp
            (t₁ m + totalWindowLen (cleanupSchedule (2 * m) (u₀ m))) =
          S.probGraph perfectMatchingProp (t_tot m) := by
        rw [show t_tot m = t₁ m + totalWindowLen (cleanupSchedule (2 * m) (u₀ m)) by
            simp [t_tot, hm],
          SemiRandomStrategy.probGraph_def, SemiRandomStrategy.probGraph_def]
        congr 2; ext hist
        exact nearPerfectMatchingProp_iff_perfectMatchingProp_of_even ⟨m, by omega⟩
          (vertexSet_semiRandomGraphOfHist hist)
      exact ⟨S, by
        rw [← hprob_eq]
        dsimp only [S, u₀]
        dsimp only [Function.comp_apply] at herr
        linarith⟩
  have hne_top : evenSemiRandomTau perfectMatchingProp k ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hfor_delta 1 zero_lt_one)
  rw [← ENNReal.ofReal_toReal hne_top]
  exact ENNReal.ofReal_le_ofReal (le_of_forall_pos_le_add fun δ hδ ↦
    ENNReal.toReal_le_of_le_ofReal (by positivity) (hfor_delta δ hδ))

end CleanupSchedule

end Papers.arxiv_2302_13330
