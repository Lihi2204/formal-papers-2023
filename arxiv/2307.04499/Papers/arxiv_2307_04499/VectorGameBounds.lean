module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Grange, Mathieu Lehaut, "First order
   synthesis for data words revisited", arXiv:2307.04499, https://arxiv.org/abs/2307.04499.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_04499.VectorGame

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-!
# Environment monotonicity and System cut-off for parametrised vector games

Proves the two quantitative threshold theorems on parametrised vector games needed for Lemma 1
(`lem:more_is_better`) and Theorem 2 (`th:eq`) of `arXiv:2307.04499`:

## Main results

* `vectorGame_env_monotone`: Environment shadow-pebble monotonicity above `envCutoff`
  (core of Lemma 1).
* `flow_sim`: one-step capped flow simulation (`C ≈_{L*M} D`).
* `vectorGame_sys_cutoff`: explicit System pebble cut-off `sysCutoff` for fixed `nE`.
* `vectorGame_exists_win_iff_bounded`: bounded-search equivalence reducing `∃ nS nE, SystemWins`
  to `[0, sysCutoff] × [0, envCutoff]`.
-/

public section

namespace Papers.arxiv_2307_04499

/-! ### Potential lemma and Environment monotonicity (core of Lemma 1) -/

/-- Number of pebbles in `C` located at positions reachable from `l`: `C^*(l)`. -/
def numAfter {d B : ℕ} (C : Conf d B) (l : Loc d B) : ℕ :=
  ∑ l' ∈ Finset.univ.filter fun l' : Loc d B => l ≤ l', C l'

/-- Property `P(l)`: `C^*(l) ≥ K' * (d + 1)^{ρ(l)}`. -/
def hasPotentialMass {d B : ℕ} (C : Conf d B) (K' : ℕ) (l : Loc d B) : Prop :=
  K' * (d + 1) ^ locPot l ≤ numAfter C l

theorem numAfter_initConf (d B n : ℕ) :
    numAfter (initConf d B n) (initLoc d B) = n := by
  unfold numAfter
  have hall : (Finset.univ.filter fun l' : Loc d B => initLoc d B ≤ l') = Finset.univ := by
    ext l'; simp [initLoc_le]
  rw [hall, sum_eq_totalPebbles]
  exact totalPebbles_initConf d B n

theorem numAfter_le_of_reach {d B : ℕ} {C C' : Conf d B} (h : Reach C C') (l : Loc d B) :
    numAfter C l ≤ numAfter C' l := by
  obtain ⟨f, hsupp, hsrc, hdst⟩ := reach_iff_exists_flow.mp h
  unfold numAfter
  let S := Finset.univ.filter fun l' : Loc d B => l ≤ l'
  calc
    ∑ l₁ ∈ S, C l₁ = ∑ l₁ ∈ S, ∑ l₂, f l₁ l₂ :=
      Finset.sum_congr rfl fun l₁ _ => (hsrc l₁).symm
    _ = ∑ l₁ ∈ S, ∑ l₂ ∈ S, f l₁ l₂ := by
      refine Finset.sum_congr rfl fun l₁ hl₁ => ?_
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      intro l₂ _ hl₂
      by_contra hne
      have hle : l₁ ≤ l₂ := hsupp l₁ l₂ (Nat.pos_of_ne_zero hne)
      have hl₁' : l ≤ l₁ := (Finset.mem_filter.mp hl₁).2
      exact hl₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ l₂, hl₁'.trans hle⟩)
    _ = ∑ l₂ ∈ S, ∑ l₁ ∈ S, f l₁ l₂ := Finset.sum_comm
    _ ≤ ∑ l₂ ∈ S, ∑ l₁, f l₁ l₂ :=
      Finset.sum_le_sum fun l₂ _ => Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    _ = ∑ l₂ ∈ S, C' l₂ :=
      Finset.sum_congr rfl fun l₂ _ => hdst l₂

private lemma sum_insert_le_add {α : Type*} [DecidableEq α] (a : α) (s : Finset α) (f : α → ℕ) :
    ∑ x ∈ insert a s, f x ≤ f a + ∑ x ∈ s, f x := by
  by_cases ha : a ∈ s
  · rw [Finset.insert_eq_of_mem ha]
    exact Nat.le_add_left _ _
  · rw [Finset.sum_insert ha]

private lemma sum_biUnion_le_sum {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℕ) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    calc
      ∑ x ∈ t a ∪ s.biUnion t, f x
          ≤ ∑ x ∈ t a, f x + ∑ x ∈ s.biUnion t, f x := by
            have hu := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
            omega
      _ ≤ ∑ x ∈ t a, f x + ∑ b ∈ s, ∑ x ∈ t b, f x := Nat.add_le_add_left ih _

/-- Potential induction step (Section 3, Lemma 1 proof): if `P(l)` holds, then either `C l ≥ K'`
or some immediate successor `l' ∈ E^{+1}(l)` satisfies `P(l')`. -/
theorem hasPotentialMass_step {d B : ℕ} (C : Conf d B) (K' : ℕ) (l : Loc d B)
    (hP : hasPotentialMass C K' l) :
    K' ≤ C l ∨ ∃ l' ∈ locSucc l, hasPotentialMass C K' l' := by
  by_cases hC : K' ≤ C l
  · exact Or.inl hC
  · right
    by_contra hall
    push Not at hall hC
    have hpot_pos : 0 < locPot l := by
      by_contra h0
      have h0' : locPot l = 0 := by omega
      have hsingle : (Finset.univ.filter fun l' : Loc d B => l ≤ l') = {l} := by
        ext l'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hle
          by_contra hne
          have hlt := locPot_lt_of_le_ne hle (Ne.symm hne)
          omega
        · rintro rfl; exact le_rfl
      unfold hasPotentialMass numAfter at hP
      rw [hsingle, Finset.sum_singleton, h0', pow_zero, mul_one] at hP
      omega
    have hsub : (Finset.univ.filter fun l' : Loc d B => l ≤ l') ⊆
        insert l ((locSucc l).biUnion fun l₁ =>
          Finset.univ.filter fun l' : Loc d B => l₁ ≤ l') := by
      intro l' hl'
      have hle : l ≤ l' := (Finset.mem_filter.mp hl').2
      rcases le_iff_eq_or_exists_locSucc_le.mp hle with rfl | ⟨l₁, h₁, h₂⟩
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨l₁, h₁,
          Finset.mem_filter.mpr ⟨Finset.mem_univ l', h₂⟩⟩)
    have hsum1 : numAfter C l ≤ C l + ∑ l₁ ∈ locSucc l, numAfter C l₁ := by
      calc
        numAfter C l
            ≤ ∑ l' ∈ insert l ((locSucc l).biUnion fun l₁ =>
                Finset.univ.filter fun l' : Loc d B => l₁ ≤ l'), C l' :=
              Finset.sum_le_sum_of_subset hsub
        _ ≤ C l + ∑ l' ∈ (locSucc l).biUnion (fun l₁ =>
                Finset.univ.filter fun l' : Loc d B => l₁ ≤ l'), C l' :=
              sum_insert_le_add _ _ _
        _ ≤ C l + ∑ l₁ ∈ locSucc l, numAfter C l₁ :=
              Nat.add_le_add_left (sum_biUnion_le_sum _ _ _) _
    have hsum2 : ∑ l₁ ∈ locSucc l, numAfter C l₁ ≤ d * (K' * (d + 1) ^ (locPot l - 1)) := by
      calc
        ∑ l₁ ∈ locSucc l, numAfter C l₁
            ≤ ∑ _l₁ ∈ locSucc l, (K' * (d + 1) ^ (locPot l - 1)) := by
              refine Finset.sum_le_sum fun l₁ hl₁ => ?_
              have hlt : ¬ K' * (d + 1) ^ locPot l₁ ≤ numAfter C l₁ := hall l₁ hl₁
              have hpot1 := locPot_of_mem_locSucc hl₁
              have heq : locPot l₁ = locPot l - 1 := by omega
              rw [heq] at hlt
              omega
        _ = (locSucc l).card * (K' * (d + 1) ^ (locPot l - 1)) := by
              rw [Finset.sum_const, Nat.nsmul_eq_mul]
        _ ≤ d * (K' * (d + 1) ^ (locPot l - 1)) :=
              Nat.mul_le_mul_right _ (card_locSucc_le l)
    have hpow : (d + 1) ^ locPot l = (d + 1) * (d + 1) ^ (locPot l - 1) := by
      have hsucc : locPot l = (locPot l - 1) + 1 := by omega
      conv_lhs => rw [hsucc, pow_succ']
    have hge1 : 1 ≤ (d + 1) ^ (locPot l - 1) := Nat.one_le_pow _ _ (Nat.succ_pos d)
    have hK' : K' ≤ K' * (d + 1) ^ (locPot l - 1) := Nat.le_mul_of_pos_right K' hge1
    unfold hasPotentialMass at hP
    rw [hpow] at hP
    have hbound : K' + d * (K' * (d + 1) ^ (locPot l - 1)) ≤
        K' * ((d + 1) * (d + 1) ^ (locPot l - 1)) := by
      calc
        K' + d * (K' * (d + 1) ^ (locPot l - 1))
            ≤ K' * (d + 1) ^ (locPot l - 1) + d * (K' * (d + 1) ^ (locPot l - 1)) :=
              Nat.add_le_add_right hK' _
        _ = K' * ((d + 1) * (d + 1) ^ (locPot l - 1)) := by ring
    omega

/-- Induction on potential: if `P(l)` holds, there exists `l' ≥ l` with `P(l')` and `C l' ≥ K'`. -/
theorem exists_reachable_high_mass {d B : ℕ} (C : Conf d B) (K' : ℕ) (l : Loc d B)
    (hP : hasPotentialMass C K' l) :
    ∃ l' : Loc d B, l ≤ l' ∧ hasPotentialMass C K' l' ∧ K' ≤ C l' := by
  induction hp : locPot l using Nat.strong_induction_on generalizing l with
  | _ m ih =>
    rcases hasPotentialMass_step C K' l hP with hge | ⟨l₁, hl₁, hP₁⟩
    · exact ⟨l, le_rfl, hP, hge⟩
    · have hpot₁ := locPot_of_mem_locSucc hl₁
      obtain ⟨l', hle', hP', hge'⟩ := ih (locPot l₁) (by omega) l₁ hP₁ rfl
      exact ⟨l', (le_of_mem_locSucc hl₁).trans hle', hP', hge'⟩

private theorem not_win_addPebble_E {aS aE B : ℕ} (G : VectorGame aS aE B) :
    ∀ k (CS : Conf aS B) (CE : Conf aE B) (lhat : Loc aE B),
      confPot CS + confPot CE ≤ k →
      hasPotentialMass CE (G.maxConst + 1) lhat →
      G.maxConst + 1 ≤ CE lhat →
      (¬ winSSturn G CS CE → ¬ winSSturn G CS (addPebble CE lhat)) ∧
      (¬ winSEturn G CS CE → ¬ winSEturn G CS (addPebble CE lhat)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro CS CE lhat hpot hP hge
    have hS_part : ¬ winSSturn G CS CE → ¬ winSSturn G CS (addPebble CE lhat) := by
      intro hnotS hW
      obtain ⟨CS', hRS, hsafe', hwin'⟩ := (winSSturn_iff G CS (addPebble CE lhat)).mp hW
      have hwin_orig : G.IsWinConf CS' CE :=
        (G.isWinConf_addPebble_E hge).mp hwin'
      have hnotSafe : ¬ eSafe G CS' CE := by
        intro hsafe_orig
        exact hnotS ((winSSturn_iff G CS CE).mpr ⟨CS', hRS, hsafe_orig, hwin_orig⟩)
      rw [eSafe_iff] at hnotSafe
      push Not at hnotSafe
      obtain ⟨CE₁, hRE₁, hne₁, hnotS₁⟩ := hnotSafe
      have hP₁ : hasPotentialMass CE₁ (G.maxConst + 1) lhat :=
        hP.trans (numAfter_le_of_reach hRE₁ lhat)
      obtain ⟨lhat₁, hle₁, hPhat₁, hge₁⟩ :=
        exists_reachable_high_mass CE₁ (G.maxConst + 1) lhat hP₁
      have hR_add : Reach (addPebble CE lhat) (addPebble CE₁ lhat₁) := hRE₁.addPebble_step hle₁
      have hne_add : addPebble CE₁ lhat₁ ≠ addPebble CE lhat := by
        intro heq
        have hltE : confPot CE₁ < confPot CE := hRE₁.pot_lt_of_ne (Ne.symm hne₁)
        have hleL : locPot lhat₁ ≤ locPot lhat := locPot_le_of_le hle₁
        have hp1 := confPot_addPebble CE₁ lhat₁
        have hp2 := confPot_addPebble CE lhat
        rw [heq] at hp1
        omega
      have hlt_pot : confPot CS' + confPot CE₁ < k := by
        have h1 := hRS.pot_le
        have h2 := hRE₁.pot_lt_of_ne (Ne.symm hne₁)
        omega
      have hnotS_add := (ih (confPot CS' + confPot CE₁) hlt_pot CS' CE₁ lhat₁ le_rfl
        hPhat₁ hge₁).1 hnotS₁
      exact hnotS_add ((eSafe_iff G CS' (addPebble CE lhat)).mp hsafe'
        (addPebble CE₁ lhat₁) hR_add hne_add)
    refine ⟨hS_part, ?_⟩
    intro hnotE hW
    by_cases hS : winSSturn G CS CE
    · have hnotSafe : ¬ eSafe G CS CE := fun hsafe =>
        hnotE ((winSEturn_iff G CS CE).mpr ⟨hsafe, (winSSturn_iff G CS CE).mp hS⟩)
      rw [eSafe_iff] at hnotSafe
      push Not at hnotSafe
      obtain ⟨CE₁, hRE₁, hne₁, hnotS₁⟩ := hnotSafe
      have hP₁ : hasPotentialMass CE₁ (G.maxConst + 1) lhat :=
        hP.trans (numAfter_le_of_reach hRE₁ lhat)
      obtain ⟨lhat₁, hle₁, hPhat₁, hge₁⟩ :=
        exists_reachable_high_mass CE₁ (G.maxConst + 1) lhat hP₁
      have hR_add : Reach (addPebble CE lhat) (addPebble CE₁ lhat₁) := hRE₁.addPebble_step hle₁
      have hne_add : addPebble CE₁ lhat₁ ≠ addPebble CE lhat := by
        intro heq
        have hltE : confPot CE₁ < confPot CE := hRE₁.pot_lt_of_ne (Ne.symm hne₁)
        have hleL : locPot lhat₁ ≤ locPot lhat := locPot_le_of_le hle₁
        have hp1 := confPot_addPebble CE₁ lhat₁
        have hp2 := confPot_addPebble CE lhat
        rw [heq] at hp1
        omega
      have hlt_pot : confPot CS + confPot CE₁ < k := by
        have h2 := hRE₁.pot_lt_of_ne (Ne.symm hne₁)
        omega
      have hnotS_add := (ih (confPot CS + confPot CE₁) hlt_pot CS CE₁ lhat₁ le_rfl
        hPhat₁ hge₁).1 hnotS₁
      exact hnotS_add ((eSafe_iff G CS (addPebble CE lhat)).mp
        ((winSEturn_iff G CS (addPebble CE lhat)).mp hW).1
        (addPebble CE₁ lhat₁) hR_add hne_add)
    · exact hS_part hS (winSSturn_of_winSEturn G hW)

/-- Explicit Environment monotonicity threshold `n_E^{min} = (K + 1) * (aE + 1)^(aE * B)`. -/
def envCutoff (aE B K : ℕ) : ℕ := (K + 1) * (aE + 1) ^ (aE * B)

theorem envCutoff_eq (aE B K : ℕ) : envCutoff aE B K = (K + 1) * (aE + 1) ^ (aE * B) := by rfl

theorem envCutoff_mono_K {aE B K₁ K₂ : ℕ} (h : K₁ ≤ K₂) :
    envCutoff aE B K₁ ≤ envCutoff aE B K₂ :=
  Nat.mul_le_mul_right _ (Nat.add_le_add_right h 1)

/-- **Core of Lemma 1 (`lem:more_is_better`)**: for every `nS` and every `nE ≥ envCutoff`,
if System wins `G` with `(nS, nE + 1)` pebbles, then System wins `G` with `(nS, nE)` pebbles. -/
theorem vectorGame_env_monotone {aS aE B : ℕ} (G : VectorGame aS aE B) (nS nE : ℕ)
    (hnE : envCutoff aE B G.maxConst ≤ nE)
    (hwin : G.SystemWins nS (nE + 1)) : G.SystemWins nS nE := by
  rw [systemWins_iff_winSEturn] at hwin ⊢
  by_contra hnot
  have hP : hasPotentialMass (initConf aE B nE) (G.maxConst + 1) (initLoc aE B) := by
    unfold hasPotentialMass
    rw [locPot_initLoc, numAfter_initConf]
    exact hnE
  have hge : G.maxConst + 1 ≤ initConf aE B nE (initLoc aE B) := by
    rw [initConf_self]
    have hpow : 1 ≤ (aE + 1) ^ (aE * B) := Nat.one_le_pow _ _ (Nat.succ_pos aE)
    calc
      G.maxConst + 1 = (G.maxConst + 1) * 1 := (mul_one _).symm
      _ ≤ (G.maxConst + 1) * (aE + 1) ^ (aE * B) := Nat.mul_le_mul_left _ hpow
      _ ≤ nE := hnE
  have hnot' := (not_win_addPebble_E G _ (initConf aS B nS) (initConf aE B nE)
    (initLoc aE B) le_rfl hP hge).2 hnot
  rw [addPebble_initConf] at hnot'
  exact hnot' hwin

/-- Iterated Environment monotonicity: any `nE ≥ envCutoff` reduces to `envCutoff`. -/
theorem vectorGame_env_reduce {aS aE B : ℕ} (G : VectorGame aS aE B) (nS nE : ℕ)
    (hnE : envCutoff aE B G.maxConst ≤ nE)
    (hwin : G.SystemWins nS nE) : G.SystemWins nS (envCutoff aE B G.maxConst) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hnE
  clear hnE
  induction m with
  | zero => simpa using hwin
  | succ m ih =>
    have hstep : G.SystemWins nS (envCutoff aE B G.maxConst + m) :=
      vectorGame_env_monotone G nS (envCutoff aE B G.maxConst + m) (by omega)
        (by simpa [Nat.add_assoc] using hwin)
    exact ih hstep

/-! ### Flow-simulation bisimulation and System cut-off (Theorem 15 of BBLS20) -/

/-- Two configurations agree modulo cap `M` if `min M (C l) = min M (D l)` for all locations `l`. -/
def ConfEqMod {d B : ℕ} (M : ℕ) (C D : Conf d B) : Prop :=
  ∀ l : Loc d B, min M (C l) = min M (D l)

theorem confEqMod_iff {d B M : ℕ} {C D : Conf d B} :
    ConfEqMod M C D ↔ ∀ l : Loc d B, min M (C l) = min M (D l) := by rfl

theorem ConfEqMod.symm {d B M : ℕ} {C D : Conf d B} (h : ConfEqMod M C D) : ConfEqMod M D C :=
  fun l => (h l).symm

theorem ConfEqMod.of_le {d B M₁ M₂ : ℕ} {C D : Conf d B} (hle : M₁ ≤ M₂)
    (h : ConfEqMod M₂ C D) : ConfEqMod M₁ C D := by
  intro l
  have hl := h l
  omega

/-- One-step Flow Simulation Lemma: if `C ≈_{L * M} D` (with `L = |Loc d B|` and `M ≥ 1`) and
`Reach C C'`, then there exists `D'` with `Reach D D'` and `C' ≈_M D'`. -/
theorem flow_sim {d B M : ℕ} (hM : 1 ≤ M) {C C' D : Conf d B}
    (heq : ConfEqMod (Fintype.card (Loc d B) * M) C D) (hR : Reach C C') :
    ∃ D' : Conf d B, Reach D D' ∧ ConfEqMod M C' D' := by
  classical
  obtain ⟨f, hsupp, hsrc, hdst⟩ := reach_iff_exists_flow.mp hR
  set L := Fintype.card (Loc d B) with hLdef
  have hLpos : 1 ≤ L := by
    have h0 : 0 < Fintype.card (Loc d B) := Fintype.card_pos_iff.mpr ⟨initLoc d B⟩
    omega
  have hex_big : ∀ l : Loc d B, L * M ≤ C l → ∃ l' : Loc d B, M ≤ f l l' := by
    intro l hl
    by_contra hall
    push Not at hall
    have hlt : ∑ l' : Loc d B, f l l' < L * M := by
      calc
        ∑ l' : Loc d B, f l l'
            ≤ ∑ _l' : Loc d B, (M - 1) :=
              Finset.sum_le_sum fun l' _ => Nat.le_sub_one_of_lt (hall l')
        _ = L * (M - 1) := by rw [Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_univ, ← hLdef]
        _ < L * M := Nat.mul_lt_mul_of_pos_left (by omega) hLpos
    rw [hsrc l] at hlt
    omega
  let g : Loc d B → Loc d B → ℕ := fun l l' =>
    if hl : L * M ≤ C l then
      let lstar := (hex_big l hl).choose
      if l' = lstar then
        D l - ∑ l'' ∈ Finset.univ.erase lstar, min (f l l'') M
      else
        min (f l l') M
    else
      f l l'
  have hg_big_rem : ∀ l (hl : L * M ≤ C l),
      ∑ l'' ∈ Finset.univ.erase (hex_big l hl).choose, min (f l l'') M + M ≤ D l := by
    intro l hl
    have hD : L * M ≤ D l := by
      have h1 := heq l
      omega
    have hsum_le :
        ∑ l'' ∈ Finset.univ.erase (hex_big l hl).choose, min (f l l'') M ≤ (L - 1) * M := by
      calc
        ∑ l'' ∈ Finset.univ.erase (hex_big l hl).choose, min (f l l'') M
            ≤ ∑ _l'' ∈ Finset.univ.erase (hex_big l hl).choose, M :=
              Finset.sum_le_sum fun _ _ => Nat.min_le_right _ _
        _ = (Finset.univ.erase (hex_big l hl).choose).card * M := by
              rw [Finset.sum_const, Nat.nsmul_eq_mul]
        _ = (L - 1) * M := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hLdef]
    have hLM : (L - 1) * M + M = L * M := by
      calc
        (L - 1) * M + M = (L - 1 + 1) * M := by ring
        _ = L * M := by rw [Nat.sub_add_cancel hLpos]
    omega
  let D' : Conf d B := fun l' => ∑ l : Loc d B, g l l'
  refine ⟨D', reach_iff_exists_flow.mpr ⟨g, ?_, ?_, fun _ => rfl⟩, ?_⟩
  · intro l l' hpos
    dsimp only [g] at hpos
    split_ifs at hpos with hl heq_star
    · subst heq_star
      exact hsupp l _ (Nat.lt_of_lt_of_le (by omega) (hex_big l hl).choose_spec)
    · have hfpos : 0 < f l l' := Nat.lt_of_lt_of_le hpos (Nat.min_le_left _ _)
      exact hsupp l l' hfpos
    · exact hsupp l l' hpos
  · intro l
    by_cases hl : L * M ≤ C l
    · let lstar := (hex_big l hl).choose
      have hrem := hg_big_rem l hl
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ lstar)]
      have hrest : ∑ l'' ∈ Finset.univ.erase lstar, g l l'' =
          ∑ l'' ∈ Finset.univ.erase lstar, min (f l l'') M := by
        refine Finset.sum_congr rfl fun l'' hl'' => ?_
        have hne : l'' ≠ lstar := (Finset.mem_erase.mp hl'').1
        change (if hl' : L * M ≤ C l then _ else _) = _
        rw [dite_eq_left hl]
        exact ite_eq_right hne
      rw [hrest]
      have hstar : g l lstar = D l - ∑ l'' ∈ Finset.univ.erase lstar, min (f l l'') M := by
        change (if hl' : L * M ≤ C l then _ else _) = _
        rw [dite_eq_left hl]
        exact ite_eq_left rfl
      rw [hstar]
      have hrem' : ∑ l'' ∈ Finset.univ.erase lstar, min (f l l'') M ≤ D l := by
        dsimp only [lstar]; omega
      exact Nat.sub_add_cancel hrem'
    · have hCD : D l = C l := by
        have h1 := heq l
        omega
      rw [hCD, ← hsrc l]
      refine Finset.sum_congr rfl fun l' _ => ?_
      simp only [g, dite_eq_right hl]
  · intro l'
    by_cases hbig : ∃ l : Loc d B, L * M ≤ C l ∧ M ≤ f l l'
    · obtain ⟨l₀, hl₀, hf₀⟩ := hbig
      have hC' : M ≤ C' l' := by
        rw [← hdst l']
        exact hf₀.trans (Finset.single_le_sum (f := fun l => f l l')
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ l₀))
      have hg₀ : M ≤ g l₀ l' := by
        dsimp only [g]
        rw [dite_eq_left hl₀]
        split_ifs with hstar
        · have hrem := hg_big_rem l₀ hl₀; omega
        · exact le_min hf₀ le_rfl
      have hD' : M ≤ D' l' :=
        hg₀.trans (Finset.single_le_sum (f := fun l => g l l')
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ l₀))
      omega
    · push Not at hbig
      have heq_col : D' l' = C' l' := by
        rw [← hdst l']
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases hl : L * M ≤ C l
        · have hflt : f l l' < M := hbig l hl
          have hne_star : l' ≠ (hex_big l hl).choose := by
            rintro rfl
            have := (hex_big l hl).choose_spec
            omega
          simp only [g, dite_eq_left hl, ite_eq_right hne_star]
          exact Nat.min_eq_left (Nat.le_of_lt hflt)
        · simp only [g, dite_eq_right hl]
      rw [heq_col]

/-- Explicit System-configuration equivalence modulus at remaining E-potential `r`:
`L^(r + 1) * (K + 1)`, where `L = (B + 1)^aS = |Loc aS B|`. -/
def sysMod (aS B K r : ℕ) : ℕ := ((B + 1) ^ aS) ^ (r + 1) * (K + 1)

private theorem win_congr_mod_S {aS aE B : ℕ} (G : VectorGame aS aE B) :
    ∀ r (CE : Conf aE B), confPot CE ≤ r →
      ∀ (CS DS : Conf aS B),
        ConfEqMod (sysMod aS B G.maxConst r) CS DS →
        (winSSturn G CS CE ↔ winSSturn G DS CE) ∧
        (winSEturn G CS CE ↔ winSEturn G DS CE) := by
  intro r
  induction r with
  | zero =>
    intro CE hpot CS DS heq
    have hsafe_all : ∀ C : Conf aS B, eSafe G C CE := by
      intro C
      rw [eSafe_iff]
      intro CE' hR hne
      have := hR.pot_lt_of_ne (Ne.symm hne)
      omega
    have hmod : sysMod aS B G.maxConst 0 = Fintype.card (Loc aS B) * (G.maxConst + 1) := by
      simp [sysMod, card_loc_eq]
    rw [hmod] at heq
    have hS_iff : winSSturn G CS CE ↔ winSSturn G DS CE := by
      rw [winSSturn_iff, winSSturn_iff]
      constructor
      · rintro ⟨CS', hR, _, hwin⟩
        obtain ⟨DS', hRD, heq'⟩ := flow_sim (by omega) heq hR
        exact ⟨DS', hRD, hsafe_all DS', (G.isWinConf_congr_S heq').mp hwin⟩
      · rintro ⟨DS', hR, _, hwin⟩
        obtain ⟨CS', hRC, heq'⟩ := flow_sim (by omega) heq.symm hR
        exact ⟨CS', hRC, hsafe_all CS', (G.isWinConf_congr_S heq').mp hwin⟩
    refine ⟨hS_iff, ?_⟩
    rw [winSEturn_iff, winSEturn_iff, ← winSSturn_iff, ← winSSturn_iff]
    simp [hsafe_all, hS_iff]
  | succ r ih =>
    intro CE hpot CS DS heq
    have hsafe_congr : ∀ {C₁ C₂ : Conf aS B},
        ConfEqMod (sysMod aS B G.maxConst r) C₁ C₂ →
        (eSafe G C₁ CE ↔ eSafe G C₂ CE) := by
      intro C₁ C₂ hC
      rw [eSafe_iff, eSafe_iff]
      refine forall_congr' fun CE' => forall_congr' fun hR => forall_congr' fun hne => ?_
      have hlt : confPot CE' ≤ r := by
        have := hR.pot_lt_of_ne (Ne.symm hne)
        omega
      exact (ih CE' hlt C₁ C₂ hC).1
    have hM_ge : G.maxConst + 1 ≤ sysMod aS B G.maxConst r := by
      unfold sysMod
      have h1 : 1 ≤ ((B + 1) ^ aS) ^ (r + 1) :=
        Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (Nat.succ_pos B))
      calc
        G.maxConst + 1 = 1 * (G.maxConst + 1) := (one_mul _).symm
        _ ≤ ((B + 1) ^ aS) ^ (r + 1) * (G.maxConst + 1) := Nat.mul_le_mul_right _ h1
    have hM_pos : 1 ≤ sysMod aS B G.maxConst r := by omega
    have hstep_mod : sysMod aS B G.maxConst (r + 1) =
        Fintype.card (Loc aS B) * sysMod aS B G.maxConst r := by
      simp only [sysMod, card_loc_eq, pow_succ', mul_assoc]
    have heq_mul : ConfEqMod (Fintype.card (Loc aS B) * sysMod aS B G.maxConst r) CS DS :=
      hstep_mod ▸ heq
    have hS_iff : winSSturn G CS CE ↔ winSSturn G DS CE := by
      rw [winSSturn_iff, winSSturn_iff]
      constructor
      · rintro ⟨CS', hR, hsafe', hwin'⟩
        obtain ⟨DS', hRD, heq'⟩ := flow_sim hM_pos heq_mul hR
        exact ⟨DS', hRD, (hsafe_congr heq').mp hsafe',
          (G.isWinConf_congr_S (heq'.of_le hM_ge)).mp hwin'⟩
      · rintro ⟨DS', hR, hsafe', hwin'⟩
        obtain ⟨CS', hRC, heq'⟩ := flow_sim hM_pos heq_mul.symm hR
        exact ⟨CS', hRC, (hsafe_congr heq').mp hsafe',
          (G.isWinConf_congr_S (heq'.of_le hM_ge)).mp hwin'⟩
    refine ⟨hS_iff, ?_⟩
    have hL_ge : 1 ≤ Fintype.card (Loc aS B) := by
      have h0 : 0 < Fintype.card (Loc aS B) := Fintype.card_pos_iff.mpr ⟨initLoc aS B⟩
      omega
    have heq_r : ConfEqMod (sysMod aS B G.maxConst r) CS DS :=
      heq_mul.of_le (Nat.le_mul_of_pos_left _ hL_ge)
    rw [winSEturn_iff, winSEturn_iff, ← winSSturn_iff, ← winSSturn_iff]
    exact and_congr (hsafe_congr heq_r) hS_iff

/-- Explicit System cut-off `n_S^{min}(n_E) = ((B + 1)^aS)^(n_E * aE * B + 1) * (K + 1)`. -/
def sysCutoff (aS aE B K nE : ℕ) : ℕ :=
  sysMod aS B K (nE * (aE * B))

theorem sysCutoff_eq (aS aE B K nE : ℕ) :
    sysCutoff aS aE B K nE = ((B + 1) ^ aS) ^ (nE * (aE * B) + 1) * (K + 1) := by rfl

theorem sysCutoff_mono {aS aE B K nE₁ nE₂ : ℕ} (h : nE₁ ≤ nE₂) :
    sysCutoff aS aE B K nE₁ ≤ sysCutoff aS aE B K nE₂ := by
  unfold sysCutoff sysMod
  refine Nat.mul_le_mul_right _ ?_
  exact Nat.pow_le_pow_right (Nat.one_le_pow _ _ (Nat.succ_pos B))
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ h) 1)

theorem sysCutoff_mono_K {aS aE B K₁ K₂ nE : ℕ} (h : K₁ ≤ K₂) :
    sysCutoff aS aE B K₁ nE ≤ sysCutoff aS aE B K₂ nE :=
  Nat.mul_le_mul_left _ (Nat.add_le_add_right h 1)

/-- **System cut-off theorem (Theorem 15 of BBLS20, proved unconditionally)**: for every `nE`
and every `nS ≥ sysCutoff aS aE B G.maxConst nE`, System wins `G` with `(nS, nE)` pebbles iff
System wins `G` with `(sysCutoff aS aE B G.maxConst nE, nE)` pebbles. -/
theorem vectorGame_sys_cutoff {aS aE B : ℕ} (G : VectorGame aS aE B) (nE nS : ℕ)
    (hnS : sysCutoff aS aE B G.maxConst nE ≤ nS) :
    G.SystemWins nS nE ↔ G.SystemWins (sysCutoff aS aE B G.maxConst nE) nE := by
  rw [systemWins_iff_winSEturn, systemWins_iff_winSEturn]
  refine (win_congr_mod_S G (nE * (aE * B)) (initConf aE B nE)
    (by rw [confPot_initConf])
    (initConf aS B nS) (initConf aS B (sysCutoff aS aE B G.maxConst nE)) ?_).2
  intro l
  by_cases hl : l = initLoc aS B
  · subst hl
    rw [initConf_self, initConf_self]
    unfold sysCutoff at hnS ⊢
    omega
  · rw [initConf_of_ne hl, initConf_of_ne hl]

/-- Combined bounded-search theorem for parametrised vector games: there exist `nS, nE` such
that System wins `G` iff there exist `nS ≤ sysCutoff ... nE_min` and `nE ≤ nE_min` such that
System wins `G`. -/
theorem vectorGame_exists_win_iff_bounded {aS aE B : ℕ} (G : VectorGame aS aE B) :
    (∃ nS nE : ℕ, G.SystemWins nS nE) ↔
      ∃ nS ≤ sysCutoff aS aE B G.maxConst (envCutoff aE B G.maxConst),
        ∃ nE ≤ envCutoff aE B G.maxConst, G.SystemWins nS nE := by
  set nEmin := envCutoff aE B G.maxConst
  set nSmin := sysCutoff aS aE B G.maxConst nEmin
  constructor
  · rintro ⟨nS, nE, hwin⟩
    by_cases hE : nE ≤ nEmin
    · by_cases hS : nS ≤ nSmin
      · exact ⟨nS, hS, nE, hE, hwin⟩
      · have hcut : sysCutoff aS aE B G.maxConst nE ≤ nSmin := sysCutoff_mono hE
        have hnS' : sysCutoff aS aE B G.maxConst nE ≤ nS := le_trans hcut (by omega)
        exact ⟨sysCutoff aS aE B G.maxConst nE, hcut, nE, hE,
          (vectorGame_sys_cutoff G nE nS hnS').mp hwin⟩
    · have hwin' : G.SystemWins nS nEmin := vectorGame_env_reduce G nS nE (by omega) hwin
      by_cases hS : nS ≤ nSmin
      · exact ⟨nS, hS, nEmin, le_rfl, hwin'⟩
      · exact ⟨nSmin, le_rfl, nEmin, le_rfl,
          (vectorGame_sys_cutoff G nEmin nS (by omega)).mp hwin'⟩
  · rintro ⟨nS, _, nE, _, hwin⟩
    exact ⟨nS, nE, hwin⟩

/-- Bounded-search equivalence using any upper bound `K ≥ G.maxConst`. -/
theorem vectorGame_exists_win_iff_bounded_of_le {aS aE B K : ℕ} (G : VectorGame aS aE B)
    (hK : G.maxConst ≤ K) :
    (∃ nS nE : ℕ, G.SystemWins nS nE) ↔
      ∃ nS ≤ sysCutoff aS aE B K (envCutoff aE B K),
        ∃ nE ≤ envCutoff aE B K, G.SystemWins nS nE := by
  rw [vectorGame_exists_win_iff_bounded G]
  have hE : envCutoff aE B G.maxConst ≤ envCutoff aE B K := envCutoff_mono_K hK
  have hS : sysCutoff aS aE B G.maxConst (envCutoff aE B G.maxConst) ≤
      sysCutoff aS aE B K (envCutoff aE B K) :=
    (sysCutoff_mono hE).trans (sysCutoff_mono_K hK)
  constructor
  · rintro ⟨nS, hnS, nE, hnE, hw⟩
    exact ⟨nS, hnS.trans hS, nE, hnE.trans hE, hw⟩
  · rintro ⟨nS, _, nE, _, hw⟩
    exact (vectorGame_exists_win_iff_bounded G).mp ⟨nS, nE, hw⟩

end Papers.arxiv_2307_04499
