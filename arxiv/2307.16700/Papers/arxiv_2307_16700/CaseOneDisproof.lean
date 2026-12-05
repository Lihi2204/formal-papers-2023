module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni Pighizzini, Luca Prigioniero,
   "Forgetting 1-Limited Automata", arXiv:2307.16700, https://arxiv.org/abs/2307.16700, DOI:
   https://doi.org/10.4204/EPTCS.388.10. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Card
public import Papers.arxiv_2307_16700.Defs

import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Logic.Relation
import Papers.arxiv_2307_16700.Fooling
import Papers.arxiv_2307_16700.TransTable
import Papers.arxiv_2307_16700.UnaryTwoWay

/-!
# Lower-Bound Criteria for Forgetting 1-Limited Automata Beyond Equal-Length Fooling Sets

This module establishes two general lower-bound theorems for arbitrary (possibly nondeterministic,
non-sweeping) forgetting 1-limited automata (`ForgettingLA`), used to prove the four unconditional
disproofs of the literal state bounds in Theorems 3 (Item 2) and 9 and Corollaries 1 and 3 of
`arXiv:2307.16700`:

1. `fla_card_gt_of_eqlen_fooling_nonmem`: if a nonempty language `L` admits an equal-length fooling
   set of size `n` whose prefixes `f i` all lie outside `L`, then every `ForgettingLA` accepting `L`
   has strictly more than `n` states (`n < Fintype.card Q`).
2. `fla_card_gt_succ_of_eqlen_fooling_and_period`: if every word of `L` has length divisible by `ℓ`,
   `a₀^k ∈ L` for some multiple `k ≥ 3 * (n + 1)^2 + 3` of `ℓ`,
   `max (n + 1) (((n + 1) / 2) * ((n + 2) / 2)) < ℓ`, and every length `m ≥ k - 2` not divisible by
   `ℓ` admits an equal-length fooling set of size `n`, then every `ForgettingLA` accepting `L` has
   strictly more than `n + 1` states (`n + 1 < Fintype.card Q`).
-/

public section

namespace Papers.arxiv_2307_16700

variable {α Q : Type*}

/-- Every nonempty language accepted by a `ForgettingLA` admits a state `s_acc` with a direct
accepting right-step on the right end-marker `.rend`. -/
private lemma exists_rend_accept_state {M : ForgettingLA α Q} {w : List α} (hw : w ∈ M.accepts) :
    ∃ s qf : Q, qf ∈ M.accept ∧ (qf, .right) ∈ M.δ s .rend := by
  obtain ⟨_, _, hacc⟩ := mem_accepts_iff_firstReaches.mp hw
  obtain ⟨s₂, qf, _, hδ, hqf⟩ := acceptsFromRend_iff.mp hacc
  exact ⟨s₂, qf, hqf, hδ⟩

/-- If `FirstReaches M u u.length s` and `s` has a direct accepting right-step on `.rend`, then
`u ∈ M.accepts`. -/
private lemma mem_accepts_of_firstReaches_rend {M : ForgettingLA α Q} {u : List α} {s qf : Q}
    (hfr : FirstReaches M u u.length s) (hqf : qf ∈ M.accept)
    (hδ : (qf, .right) ∈ M.δ s .rend) : u ∈ M.accepts := by
  rw [mem_accepts_iff_firstReaches]
  exact ⟨s, hfr, acceptsFromRend_iff.mpr ⟨s, qf, .refl, hδ, hqf⟩⟩

/-- Given an equal-length fooling set `(f, g)` of size `n` at length `m` for `M.accepts`,
there is an injective map `q : Fin n → Q` such that `FirstReaches M (f i) m (q i)` for all `i`. -/
private lemma exists_inj_firstReaches_of_eqlen_fooling {n m : ℕ} {M : ForgettingLA α Q}
    {f g : Fin n → List α}
    (hlen : ∀ i, (f i).length = m)
    (hmem : ∀ i, f i ++ g i ∈ M.accepts)
    (hfool : ∀ i j, i ≠ j → f i ++ g j ∉ M.accepts ∨ f j ++ g i ∉ M.accepts) :
    ∃ q : Fin n → Q, Function.Injective q ∧ ∀ i, FirstReaches M (f i) m (q i) := by
  have hex : ∀ i : Fin n, ∃ q : Q, FirstReaches M (f i) m q ∧
      M.Reaches (f i ++ g i) ⟨q, m + 1, frozenTape (f i ++ g i) m⟩
        ⟨q, m + 1, frozenTape (f i ++ g i) m⟩ ∧
      ∃ c, M.Reaches (f i ++ g i) ⟨q, m + 1, frozenTape (f i ++ g i) m⟩ c ∧
        M.IsAccepting (f i ++ g i) c := by
    intro i
    have hacc := hmem i
    rw [ForgettingLA.mem_accepts] at hacc
    obtain ⟨c, hreach, hc_acc⟩ := hacc
    obtain ⟨T, r, hr0, hrlast⟩ := ForgettingLA.reaches_iff_exists_run.mp hreach
    have hc_pos : c.pos = (f i ++ g i).length + 2 := (ForgettingLA.isAccepting_iff.mp hc_acc).1
    have hstart : (r.cfg 0).pos ≤ m + 1 := by rw [hr0, ForgettingLA.initCfg_pos]; omega
    have hend : m + 1 ≤ (r.cfg (Fin.last T)).pos := by
      rw [hrlast, hc_pos, List.length_append, hlen i]; omega
    obtain ⟨t₀, ht₀_pos, ht₀_first⟩ := r.exists_first_reach hstart hend
    have hmw : m ≤ (f i ++ g i).length := by rw [List.length_append, hlen i]; omega
    have ht₀_tape : (r.cfg t₀).tape = frozenTape (f i ++ g i) m :=
      r.tape_eq_frozenTape_at_first_reach hr0 hmw t₀ ht₀_pos ht₀_first
    let q := (r.cfg t₀).state
    have hfr_fg : FirstReaches M (f i ++ g i) (f i).length q := by
      rw [hlen i, firstReaches_iff]
      refine ⟨t₀.val, ⟨fun s => r.cfg ⟨s.val, by omega⟩, fun s => r.step_valid ⟨s.val, by omega⟩⟩,
        hr0, FConfig.ext rfl ht₀_pos ht₀_tape, fun s => ht₀_first ⟨s.val, by omega⟩ s.isLt⟩
    have hfr_f : FirstReaches M (f i) m q := by
      rw [← hlen i]; exact firstReaches_prefix.mp hfr_fg
    let r_suf : M.Run (f i ++ g i) (T - t₀.val) :=
      ⟨fun s => r.cfg ⟨t₀.val + s.val, by omega⟩, fun s => by
        have hs := r.step_valid ⟨t₀.val + s.val, by omega⟩
        have h1 : (⟨t₀.val + s.val, by omega⟩ : Fin T).castSucc =
            ⟨t₀.val + s.castSucc.val, by omega⟩ := rfl
        have h2 : (⟨t₀.val + s.val, by omega⟩ : Fin T).succ =
            ⟨t₀.val + s.succ.val, by omega⟩ := Fin.ext (by simp; omega)
        rw [h1, h2] at hs; exact hs⟩
    have hsuf_reach : M.Reaches (f i ++ g i) ⟨q, m + 1, frozenTape (f i ++ g i) m⟩ c :=
      ForgettingLA.reaches_iff_exists_run.mpr ⟨T - t₀.val, r_suf,
        FConfig.ext rfl ht₀_pos ht₀_tape, by
        change r.cfg ⟨t₀.val + (Fin.last (T - t₀.val)).val, by omega⟩ = c
        have hidx : (⟨t₀.val + (Fin.last (T - t₀.val)).val, by omega⟩ : Fin (T + 1)) = Fin.last T :=
          Fin.ext (by simp [Fin.last]; omega)
        rw [hidx, hrlast]⟩
    exact ⟨q, hfr_f, .refl, c, hsuf_reach, hc_acc⟩
  choose q hfr _ c hsuf hc_acc using hex
  refine ⟨q, ?_, hfr⟩
  intro i j hqij
  by_contra hij
  have hcross : ∀ a b : Fin n, q a = q b → f a ++ g b ∈ M.accepts := by
    intro a b hqab
    have hfra : FirstReaches M (f a ++ g b) (f a).length (q a) :=
      firstReaches_prefix.mpr (by rw [hlen a]; exact hfr a)
    rw [hlen a] at hfra
    obtain ⟨Ta, ra, hra0, hralast, -⟩ := firstReaches_iff.mp hfra
    have hreach_pref : M.Reaches (f a ++ g b) (M.initCfg (f a ++ g b))
        ⟨q b, m + 1, frozenTape (f a ++ g b) m⟩ := by
      rw [← hqab]
      exact ForgettingLA.reaches_iff_exists_run.mpr ⟨Ta, ra, hra0, hralast⟩
    have hlen_eq : (f b).length = (f a).length := (hlen b).trans (hlen a).symm
    have hreach_suf : M.Reaches (f a ++ g b)
        ⟨q b, m + 1, frozenTape (f b ++ g b) m⟩ (c b) :=
      ForgettingLA.reaches_transport_suffix hlen_eq (hsuf b)
    have htp_eq : frozenTape (f b ++ g b) m = frozenTape (f a ++ g b) m := by
      simpa [hlen b, hlen a] using frozenTape_agree_suffix (f b) (f a) (g b) hlen_eq
    rw [htp_eq] at hreach_suf
    rw [ForgettingLA.mem_accepts]
    refine ⟨c b, hreach_pref.trans hreach_suf, ?_⟩
    rw [ForgettingLA.isAccepting_iff]
    have hacc_b := ForgettingLA.isAccepting_iff.mp (hc_acc b)
    exact ⟨by simpa [List.length_append, hlen a, hlen b] using hacc_b.1, hacc_b.2⟩
  rcases hfool i j hij with h1 | h2
  · exact h1 (hcross i j hqij)
  · exact h2 (hcross j i hqij.symm)

/-- **Strict `> n` state lower bound for `ForgettingLA`**: if `M.accepts` is nonempty and admits an
equal-length fooling set `(f, g)` of size `n` whose prefixes `f i` all lie outside `M.accepts`,
then `M` has strictly more than `n` states. -/
theorem fla_card_gt_of_eqlen_fooling_nonmem [Fintype Q] {n m : ℕ}
    (M : ForgettingLA α Q) {w₀ : List α} (hw₀ : w₀ ∈ M.accepts)
    (f g : Fin n → List α)
    (hlen : ∀ i, (f i).length = m)
    (hmem : ∀ i, f i ++ g i ∈ M.accepts)
    (hfool : ∀ i j, i ≠ j → f i ++ g j ∉ M.accepts ∨ f j ++ g i ∉ M.accepts)
    (hnonmem : ∀ i, f i ∉ M.accepts) :
    n < Fintype.card Q := by
  obtain ⟨s_acc, qf, hqf, hδ⟩ := exists_rend_accept_state hw₀
  obtain ⟨q, hq_inj, hq_fr⟩ := exists_inj_firstReaches_of_eqlen_fooling hlen hmem hfool
  have hne : ∀ i, q i ≠ s_acc := by
    intro i heq
    have hfr : FirstReaches M (f i) (f i).length s_acc := by
      rw [hlen i, ← heq]; exact hq_fr i
    exact hnonmem i (mem_accepts_of_firstReaches_rend hfr hqf hδ)
  let emb : Option (Fin n) → Q := fun o => match o with
    | none => s_acc
    | some i => q i
  have hemb_inj : Function.Injective emb := by
    intro x y hxy
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some j => exact (hne j hxy.symm).elim
    | some i =>
      cases y with
      | none => exact (hne i hxy).elim
      | some j => exact congrArg some (hq_inj hxy)
  have hle := Fintype.card_le_of_injective emb hemb_inj
  rw [Fintype.card_option, Fintype.card_fin] at hle
  omega

/-- Helper: decomposing `FirstReaches M (u ++ [a]) (u.length + 1) q` into either a direct right
step on `a` or a left step on `a` followed by a frozen excursion `ZExcursion M (u.length + 1) 1`. -/
private lemma firstReaches_append_singleton_zExcursion {M : ForgettingLA α Q}
    {u : List α} {a : α} {q : Q} (h : FirstReaches M (u ++ [a]) (u.length + 1) q) :
    ∃ p : Q, FirstReaches M u u.length p ∧
      ((q, .right) ∈ M.δ p (.input a) ∨
        ∃ r : Q, (r, .left) ∈ M.δ p (.input a) ∧ ZExcursion M (u.length + 1) 1 r q) := by
  obtain ⟨T, r, h0, hlast, hstay⟩ := firstReaches_iff.mp h
  have hstart : (r.cfg 0).pos ≤ u.length + 1 := by rw [h0, ForgettingLA.initCfg_pos]; omega
  have hend : u.length + 1 ≤ (r.cfg (Fin.last T)).pos := by rw [hlast]; dsimp only; omega
  obtain ⟨t, ht_pos, ht_first⟩ := r.exists_first_reach hstart hend
  have ht_lt : t.val < T := by
    by_contra hge
    have heq : t = Fin.last T := Fin.ext (by simp [Fin.last]; omega)
    rw [heq, hlast] at ht_pos; dsimp only at ht_pos; omega
  have ht_tape : (r.cfg t).tape = frozenTape (u ++ [a]) u.length :=
    r.tape_eq_frozenTape_at_first_reach h0 (by simp) t ht_pos ht_first
  let p := (r.cfg t).state
  have hp_fr : FirstReaches M u u.length p := by
    rw [← firstReaches_prefix (v := [a]), firstReaches_iff]
    refine ⟨t.val, ⟨fun i => r.cfg ⟨i.val, by omega⟩, fun i => r.step_valid ⟨i.val, by omega⟩⟩,
      h0, FConfig.ext rfl ht_pos ht_tape, fun i => ht_first ⟨i.val, by omega⟩ i.isLt⟩
  refine ⟨p, hp_fr, ?_⟩
  have hstep_t := r.step_valid ⟨t.val, ht_lt⟩
  rw [ForgettingLA.step_iff] at hstep_t
  obtain ⟨d, hdir_t⟩ := hstep_t
  rw [ForgettingLA.stepDir_iff] at hdir_t
  have hc_t : r.cfg (⟨t.val, ht_lt⟩ : Fin T).castSucc =
      ⟨p, u.length + 1, frozenTape (u ++ [a]) u.length⟩ :=
    FConfig.ext rfl ht_pos ht_tape
  rw [hc_t] at hdir_t; dsimp only at hdir_t
  obtain ⟨-, hδt, hmvt, htpt⟩ := hdir_t
  have hsym_a : frozenTape (u ++ [a]) u.length (u.length + 1) = .input a := by
    rw [frozenTape_of_gt (u ++ [a]) (by simp) (by omega)]; simp
  rw [hsym_a] at hδt
  have hlen_ua : (u ++ [a]).length = u.length + 1 := by simp
  rw [ite_eq_left ⟨by omega, by omega⟩, frozenTape_update_succ (u ++ [a]) (by omega)] at htpt
  cases d with
  | right =>
    have hpos_next : (r.cfg (⟨t.val, ht_lt⟩ : Fin T).succ).pos = u.length + 2 := hmvt
    have hsucc_last : (⟨t.val, ht_lt⟩ : Fin T).succ = Fin.last T := by
      by_contra hne
      have hlt2 : t.val + 1 < T := by
        have : t.val + 1 ≠ T := fun h => hne (Fin.ext (by simp [Fin.last, h]))
        omega
      have := hstay ⟨t.val + 1, hlt2⟩
      change (r.cfg (⟨t.val, ht_lt⟩ : Fin T).succ).pos ≤ u.length + 1 at this
      omega
    rw [hsucc_last, hlast] at hδt
    exact Or.inl hδt
  | left =>
    right
    refine ⟨(r.cfg (⟨t.val, ht_lt⟩ : Fin T).succ).state, hδt, ?_⟩
    let r_after : M.Run (u ++ [a]) (T - (t.val + 1)) :=
      ⟨fun i => r.cfg ⟨t.val + 1 + i.val, by omega⟩, fun i => by
        have hs := r.step_valid ⟨t.val + 1 + i.val, by omega⟩
        have h1 : (⟨t.val + 1 + i.val, by omega⟩ : Fin T).castSucc =
            ⟨t.val + 1 + i.castSucc.val, by omega⟩ := rfl
        have h2 : (⟨t.val + 1 + i.val, by omega⟩ : Fin T).succ =
            ⟨t.val + 1 + i.succ.val, by omega⟩ := Fin.ext (by simp; omega)
        rw [h1, h2] at hs; exact hs⟩
    obtain ⟨-, z, hz⟩ := run_to_zWalk (m := u.length + 1) (k := u.length + 1) le_rfl (by omega)
      r_after htpt (fun i => hstay ⟨t.val + 1 + i.val, by omega⟩)
    rw [zExcursion_iff]
    refine ⟨T - (t.val + 1), z, ?_, ?_⟩
    · rw [hz 0]
      refine Prod.ext rfl ?_
      change (r.cfg (⟨t.val, ht_lt⟩ : Fin T).succ).pos = u.length + 1 - 1
      dsimp only at hmvt; omega
    · rw [hz (Fin.last _)]
      have hidx : (⟨t.val + 1 + (Fin.last (T - (t.val + 1))).val, by omega⟩ : Fin (T + 1)) =
          Fin.last T := Fin.ext (by simp [Fin.last]; omega)
      change ((r.cfg ⟨t.val + 1 + (Fin.last (T - (t.val + 1))).val, by omega⟩).state,
        (r.cfg ⟨t.val + 1 + (Fin.last (T - (t.val + 1))).val, by omega⟩).pos) = _
      rw [hidx, hlast]

/-- Converse: combining `FirstReaches M u u.length p`, a left step `(r, .left) ∈ M.δ p (.input a)`,
and `ZExcursion M (u.length + 1) 1 r q` gives `FirstReaches M (u ++ [a]) (u.length + 1) q`. -/
private lemma firstReaches_of_left_zExcursion {M : ForgettingLA α Q}
    {u : List α} {a : α} {p r q : Q}
    (hp : FirstReaches M u u.length p)
    (hδ : (r, .left) ∈ M.δ p (.input a))
    (hex : ZExcursion M (u.length + 1) 1 r q) :
    FirstReaches M (u ++ [a]) (u.length + 1) q := by
  have hp' : FirstReaches M (u ++ [a]) u.length p := firstReaches_prefix.mpr hp
  obtain ⟨T₁, r₁, hr1_0, hr1_last, hr1_stay⟩ := firstReaches_iff.mp hp'
  rw [zExcursion_iff] at hex
  obtain ⟨Tz, z, hz0, hzlast⟩ := hex
  have hlen_ua : (u ++ [a]).length = u.length + 1 := by simp
  obtain ⟨rz, hrz⟩ := zWalk_to_run (w := u ++ [a]) (m := u.length + 1) (k := u.length + 1)
    le_rfl (by omega) z
  have hst : M.Step (u ++ [a]) ⟨p, u.length + 1, frozenTape (u ++ [a]) u.length⟩
      ⟨r, u.length, frozenTape (u ++ [a]) (u.length + 1)⟩ := by
    rw [ForgettingLA.step_iff]; refine ⟨.left, ForgettingLA.stepDir_iff.mpr ?_⟩
    dsimp only
    have hsym_a : frozenTape (u ++ [a]) u.length (u.length + 1) = .input a := by
      rw [frozenTape_of_gt (u ++ [a]) (by omega) (by omega)]; simp
    refine ⟨by omega, by rw [hsym_a]; exact hδ, ⟨by omega, by omega⟩, ?_⟩
    rw [ite_eq_left ⟨by omega, by omega⟩, frozenTape_update_succ (u ++ [a]) (by omega)]
  have hrz0 : rz.cfg 0 = ⟨r, u.length, frozenTape (u ++ [a]) (u.length + 1)⟩ := by
    rw [hrz 0, hz0]; simp
  have hrzlast :
      rz.cfg (Fin.last Tz) = ⟨q, u.length + 2, frozenTape (u ++ [a]) (u.length + 1)⟩ := by
    rw [hrz (Fin.last Tz), hzlast]
  -- Concatenate `r₁`, single step `hst`, and `rz`
  let cfg : Fin (T₁ + 1 + Tz + 1) → FConfig α Q := fun i =>
    if h1 : i.val ≤ T₁ then r₁.cfg ⟨i.val, by omega⟩
    else rz.cfg ⟨i.val - (T₁ + 1), by omega⟩
  rw [firstReaches_iff]
  refine ⟨T₁ + 1 + Tz, ⟨cfg, ?_⟩, ?_, ?_, ?_⟩
  · intro t
    by_cases ht1 : t.val < T₁
    · have ha : t.castSucc.val ≤ T₁ := by dsimp only [Fin.val_castSucc]; omega
      have hb : t.succ.val ≤ T₁ := by dsimp only [Fin.val_succ]; omega
      simp only [cfg, ha, hb, ↓reduceDIte]
      exact r₁.step_valid ⟨t.val, ht1⟩
    · by_cases hteq : t.val = T₁
      · have ha : t.castSucc.val ≤ T₁ := by dsimp only [Fin.val_castSucc]; omega
        have hb : ¬ t.succ.val ≤ T₁ := by dsimp only [Fin.val_succ]; omega
        simp only [cfg, ha, hb, ↓reduceDIte]
        have h1 : (⟨t.castSucc.val, by omega⟩ : Fin (T₁ + 1)) = Fin.last T₁ :=
          Fin.ext (by simp [Fin.last, hteq])
        have h2 : (⟨t.succ.val - (T₁ + 1), by omega⟩ : Fin (Tz + 1)) = 0 :=
          Fin.ext (by simp [hteq])
        rw [h1, h2, hr1_last, hrz0]
        exact hst
      · have ha : ¬ t.castSucc.val ≤ T₁ := by dsimp only [Fin.val_castSucc]; omega
        have hb : ¬ t.succ.val ≤ T₁ := by dsimp only [Fin.val_succ]; omega
        simp only [cfg, ha, hb, ↓reduceDIte]
        have hidx1 : (⟨t.castSucc.val - (T₁ + 1), by omega⟩ : Fin (Tz + 1)) =
            (⟨t.val - (T₁ + 1), by omega⟩ : Fin Tz).castSucc := Fin.ext (by simp)
        have hidx2 : (⟨t.succ.val - (T₁ + 1), by omega⟩ : Fin (Tz + 1)) =
            (⟨t.val - (T₁ + 1), by omega⟩ : Fin Tz).succ := Fin.ext (by simp; omega)
        rw [hidx1, hidx2]
        exact rz.step_valid ⟨t.val - (T₁ + 1), by omega⟩
  · dsimp only [cfg]
    have h0 : (0 : Fin (T₁ + 1 + Tz + 1)).val ≤ T₁ := Nat.zero_le _
    simp only [h0, ↓reduceDIte]
    exact hr1_0
  · dsimp only [cfg]
    have hl : ¬ (Fin.last (T₁ + 1 + Tz)).val ≤ T₁ := by simp [Fin.last]; omega
    simp only [hl, ↓reduceDIte]
    have hidx : (⟨(Fin.last (T₁ + 1 + Tz)).val - (T₁ + 1), by omega⟩ : Fin (Tz + 1)) =
        Fin.last Tz := Fin.ext (by simp [Fin.last])
    rw [hidx, hrzlast]
  · intro t
    dsimp only [cfg]
    by_cases ha : t.castSucc.val ≤ T₁
    · simp only [ha, ↓reduceDIte]
      by_cases hlt : t.val < T₁
      · exact le_trans (hr1_stay ⟨t.val, hlt⟩) (Nat.le_succ _)
      · have hteq : t.val = T₁ := by dsimp only [Fin.val_castSucc] at ha; omega
        have hidx : (⟨t.castSucc.val, by omega⟩ : Fin (T₁ + 1)) = Fin.last T₁ :=
          Fin.ext (by simp [Fin.last, hteq])
        rw [hidx, hr1_last]
    · simp only [ha, ↓reduceDIte]
      have hlt_z : t.castSucc.val - (T₁ + 1) < Tz := by
        have := t.isLt; dsimp only [Fin.val_castSucc] at ha ⊢; omega
      have hidx : (⟨t.castSucc.val - (T₁ + 1), by omega⟩ : Fin (Tz + 1)) =
          (⟨t.castSucc.val - (T₁ + 1), hlt_z⟩ : Fin Tz).castSucc := rfl
      rw [hidx, hrz]
      exact (z.in_bounds ⟨t.castSucc.val - (T₁ + 1), hlt_z⟩).2

/-- **Strict `> n + 1` state lower bound for `ForgettingLA` via single-excursion pumping**:
used to disprove both Corollary 1 (`L_{13, 60}`, `n = 13, ℓ = 60`) and Corollary 3 (`J_{12, 60}`,
`n = 12, ℓ = 60`) unconditionally for arbitrary (nondeterministic, non-sweeping) `ForgettingLA`. -/
theorem fla_card_gt_succ_of_eqlen_fooling_and_period [Fintype Q] {n ℓ k : ℕ}
    (M : ForgettingLA α Q) (a₀ : α)
    (hk_big : 3 * (n + 1) ^ 2 + 3 ≤ k)
    (hk_dvd : ℓ ∣ k)
    (hP_lt : max (n + 1) (((n + 1) / 2) * (((n + 1) + 1) / 2)) < ℓ)
    (hℓ_gt2 : 2 < ℓ)
    (hdvd_all : ∀ w : List α, w ∈ M.accepts → ℓ ∣ w.length)
    (hrep_mem : List.replicate k a₀ ∈ M.accepts)
    (hfool_all : ∀ m : ℕ, k - 2 ≤ m → ¬ ℓ ∣ m →
      ∃ f g : Fin n → List α,
        (∀ i, (f i).length = m) ∧
        (∀ i, f i ++ g i ∈ M.accepts) ∧
        (∀ i j, i ≠ j → f i ++ g j ∉ M.accepts ∨ f j ++ g i ∉ M.accepts)) :
    n + 1 < Fintype.card Q := by
  classical
  by_contra hle
  push Not at hle
  -- Step 1: Extract an accepting pre-state `s_acc` on `.rend`
  obtain ⟨s_acc, qf, hqf, hδ_acc⟩ := exists_rend_accept_state hrep_mem
  have hnot_dvd_sub1 : ¬ ℓ ∣ (k - 1) := by
    intro h
    have h1 : ℓ ∣ k - (k - 1) := Nat.dvd_sub hk_dvd h
    have hkeq : k - (k - 1) = 1 := by omega
    rw [hkeq] at h1
    have := Nat.le_of_dvd Nat.zero_lt_one h1
    omega
  have hnot_dvd_sub2 : ¬ ℓ ∣ (k - 2) := by
    intro h
    have h1 : ℓ ∣ k - (k - 2) := Nat.dvd_sub hk_dvd h
    have hkeq : k - (k - 2) = 2 := by omega
    rw [hkeq] at h1
    have := Nat.le_of_dvd (by omega) h1
    omega
  -- Step 2: For any `m ≥ k - 2` with `¬ ℓ ∣ m`, no state first-reached by `f i` accepts on
  -- `.rend`, so `s_acc` is the unique accepting pre-state and every `u ≠ s_acc` is reached.
  have hsurj_nonacc : ∀ (m : ℕ), k - 2 ≤ m → ¬ ℓ ∣ m →
      (∀ s qf', qf' ∈ M.accept → (qf', .right) ∈ M.δ s .rend → s = s_acc) ∧
      (∀ u : Q, u ≠ s_acc → ∃ w : List α, w.length = m ∧ FirstReaches M w m u) := by
    intro m hm hndvd
    obtain ⟨f, g, hflen, hfmem, hffool⟩ := hfool_all m hm hndvd
    obtain ⟨q, hq_inj, hq_fr⟩ := exists_inj_firstReaches_of_eqlen_fooling hflen hfmem hffool
    have hnot_acc : ∀ i s qf', qf' ∈ M.accept → (qf', .right) ∈ M.δ s .rend → q i ≠ s := by
      intro i s qf' hqf' hδ' heq
      have hfr : FirstReaches M (f i) (f i).length s := by rw [hflen i, ← heq]; exact hq_fr i
      have hmem_fi := mem_accepts_of_firstReaches_rend hfr hqf' hδ'
      have hd := hdvd_all (f i) hmem_fi
      rw [hflen i] at hd
      exact hndvd hd
    let emb : Option (Fin n) → Q := fun o => match o with | none => s_acc | some i => q i
    have hemb_inj : Function.Injective emb := by
      intro x y hxy
      cases x with
      | none =>
        cases y with
        | none => rfl
        | some j => exact (hnot_acc j s_acc qf hqf hδ_acc hxy.symm).elim
      | some i =>
        cases y with
        | none => exact (hnot_acc i s_acc qf hqf hδ_acc hxy).elim
        | some j => exact congrArg some (hq_inj hxy)
    have hcard_eq : Fintype.card Q = n + 1 := by
      have hge := Fintype.card_le_of_injective emb hemb_inj
      rw [Fintype.card_option, Fintype.card_fin] at hge
      omega
    have hemb_bij : Function.Bijective emb :=
      (Fintype.bijective_iff_injective_and_card emb).mpr
        ⟨hemb_inj, by rw [Fintype.card_option, Fintype.card_fin, hcard_eq]⟩
    constructor
    · intro s qf' hqf' hδ'
      obtain ⟨o, ho⟩ := hemb_bij.2 s
      cases o with
      | none => exact ho.symm
      | some i => exact (hnot_acc i s qf' hqf' hδ' ho).elim
    · intro u hu
      obtain ⟨o, ho⟩ := hemb_bij.2 u
      cases o with
      | none => exact (hu ho.symm).elim
      | some i => exact ⟨f i, hflen i, ho ▸ hq_fr i⟩
  have ⟨huniq_acc, _⟩ := hsurj_nonacc (k - 1) (by omega) hnot_dvd_sub1
  -- Step 3: Decompose the accepting run on `List.replicate k a₀`
  have hrep_len : (List.replicate k a₀).length = k := List.length_replicate
  obtain ⟨q_end, hq_end_fr, hq_end_acc⟩ := mem_accepts_iff_firstReaches.mp hrep_mem
  rw [hrep_len] at hq_end_fr hq_end_acc
  have hk_bigQ : 3 * (Fintype.card Q) ^ 2 + 3 ≤ k := by
    have hsq : (Fintype.card Q) ^ 2 ≤ (n + 1) ^ 2 := Nat.pow_le_pow_left hle 2
    omega
  have hP_mono : max (Fintype.card Q) ((Fintype.card Q / 2) * ((Fintype.card Q + 1) / 2)) < ℓ := by
    have h1 : Fintype.card Q ≤ n + 1 := hle
    have h2 : Fintype.card Q / 2 ≤ (n + 1) / 2 := Nat.div_le_div_right hle
    have h3 : (Fintype.card Q + 1) / 2 ≤ ((n + 1) + 1) / 2 := Nat.div_le_div_right (by omega)
    have h4 : (Fintype.card Q / 2) * ((Fintype.card Q + 1) / 2) ≤
        ((n + 1) / 2) * (((n + 1) + 1) / 2) := Nat.mul_le_mul h2 h3
    exact lt_of_le_of_lt (max_le_max h1 h4) hP_lt
  by_cases hq_eq : q_end = s_acc
  · -- Case 1: `a₀^k` first-reaches cell `k + 1` directly in `s_acc`
    rw [hq_eq] at hq_end_fr
    have hrep_split : List.replicate k a₀ = List.replicate (k - 1) a₀ ++ [a₀] := by
      have : k = (k - 1) + 1 := by omega
      conv_lhs => rw [this, List.replicate_succ']
    have hfr_app : FirstReaches M (List.replicate (k - 1) a₀ ++ [a₀])
        ((List.replicate (k - 1) a₀).length + 1) s_acc := by
      rw [← hrep_split, List.length_replicate, show k - 1 + 1 = k by omega]
      exact hq_end_fr
    obtain ⟨p, hp_fr, hp_step⟩ := firstReaches_append_singleton_zExcursion hfr_app
    have hp_ne : p ≠ s_acc := by
      intro heq
      subst heq
      have hmem_sub1 := mem_accepts_of_firstReaches_rend hp_fr hqf hδ_acc
      have hd := hdvd_all _ hmem_sub1
      rw [List.length_replicate] at hd
      exact hnot_dvd_sub1 hd
    rcases hp_step with hδ_right | ⟨r, hδ_left, hex⟩
    · -- Subcase 1a: direct `.right` step on `a₀` from `p` to `s_acc`
      obtain ⟨w', hw'_len, hw'_fr⟩ := (hsurj_nonacc (k - 2) le_rfl hnot_dvd_sub2).2 p hp_ne
      have hfr_next : FirstReaches M (w' ++ [a₀]) (w' ++ [a₀]).length s_acc := by
        rw [List.length_append, List.length_singleton]
        exact firstReaches_append_singleton.mpr
          ⟨p, by rw [hw'_len]; exact hw'_fr, cellAdvance_iff.mpr (Or.inl hδ_right)⟩
      have hmem_next := mem_accepts_of_firstReaches_rend hfr_next hqf hδ_acc
      have hd := hdvd_all _ hmem_next
      rw [List.length_append, List.length_singleton, hw'_len, show k - 2 + 1 = k - 1 by omega] at hd
      exact hnot_dvd_sub1 hd
    · -- Subcase 1b: `.left` step on `a₀` from `p` to `r` followed by `ZExcursion M k 1 r s_acc`
      rw [List.length_replicate, show k - 1 + 1 = k by omega] at hex
      obtain ⟨P, hP_pos, hP_le, hP_pump⟩ := zExcursion_pump_small hk_bigQ le_rfl hex
      -- Choose shift `S ∈ {P, 2 * P}` so that `2 ≤ S < ℓ` (avoiding `k + S - 1 = k`)
      let mult : ℕ := if P = 1 then 2 else 1
      let S : ℕ := mult * P
      have hS_ge2 : 2 ≤ S := by dsimp only [S, mult]; split_ifs <;> omega
      have hS_lt : S < ℓ := by
        dsimp only [S, mult]
        split_ifs with hP1
        · omega
        · omega
      have hex_pumped : ZExcursion M (k + S) 1 r s_acc := hP_pump mult
      have hndvd_m : ¬ ℓ ∣ (k + S - 1) := by
        intro h
        have h1 : ℓ ∣ (k + S - 1) - k := Nat.dvd_sub h hk_dvd
        have heq : (k + S - 1) - k = S - 1 := by omega
        rw [heq] at h1
        have := Nat.le_of_dvd (by omega) h1
        omega
      have hndvd_next : ¬ ℓ ∣ (k + S) := by
        intro h
        have h1 : ℓ ∣ (k + S) - k := Nat.dvd_sub h hk_dvd
        have heq : (k + S) - k = S := by omega
        rw [heq] at h1
        have := Nat.le_of_dvd (by omega) h1
        omega
      obtain ⟨w'', hw''_len, hw''_fr⟩ := (hsurj_nonacc (k + S - 1) (by omega) hndvd_m).2 p hp_ne
      have hex_w : ZExcursion M (w''.length + 1) 1 r s_acc := by
        rw [hw''_len, show k + S - 1 + 1 = k + S by omega]; exact hex_pumped
      have hfr_next : FirstReaches M (w'' ++ [a₀]) (w'' ++ [a₀]).length s_acc := by
        rw [List.length_append, List.length_singleton]
        exact firstReaches_of_left_zExcursion (by rw [hw''_len]; exact hw''_fr) hδ_left hex_w
      have hmem_next := mem_accepts_of_firstReaches_rend hfr_next hqf hδ_acc
      have hd := hdvd_all _ hmem_next
      rw [List.length_append, List.length_singleton, hw''_len,
        show k + S - 1 + 1 = k + S by omega] at hd
      exact hndvd_next hd
  · -- Case 2: `q_end ≠ s_acc`, so `acceptsFromRend` makes `≥ 1` excursion from `◁` before `s_acc`
    obtain ⟨s₂, qf₂, hchain, hδ₂, hqf₂⟩ := acceptsFromRend_iff.mp hq_end_acc
    have hs2_eq : s₂ = s_acc := huniq_acc s₂ qf₂ hqf₂ hδ₂
    rw [hs2_eq] at hchain hδ₂
    -- Find a step `u → s_acc` in `hchain` with `u ≠ s_acc`
    have hex_step : ∃ u r : Q, u ≠ s_acc ∧ (r, .left) ∈ M.δ u .rend ∧ transTable M k r s_acc := by
      suffices ∀ a b,
          Relation.ReflTransGen
            (fun u v => ∃ r', (r', .left) ∈ M.δ u .rend ∧ transTable M k r' v) a b →
          a ≠ s_acc → b = s_acc →
          ∃ u r : Q, u ≠ s_acc ∧ (r, .left) ∈ M.δ u .rend ∧ transTable M k r s_acc from
        this q_end s_acc hchain hq_eq rfl
      intro a b hab
      induction hab using Relation.ReflTransGen.head_induction_on with
      | refl => intro hne heq; exact (hne heq).elim
      | @head x y hxy hrest ih =>
        intro hx hb
        by_cases hy : y = s_acc
        · subst hy; obtain ⟨r, hδr, htau⟩ := hxy; exact ⟨x, r, hx, hδr, htau⟩
        · exact ih hy hb
    obtain ⟨u, r, hu_ne, hδ_u, htau_u⟩ := hex_step
    rw [transTable_eq_zExcursion] at htau_u
    obtain ⟨P, hP_pos, hP_le, hP_pump⟩ := zExcursion_pump_small hk_bigQ (Nat.zero_le 1) htau_u
    have hP_lt_ℓ : P < ℓ := lt_of_le_of_lt hP_le hP_mono
    have hndvd_P : ¬ ℓ ∣ (k + P) := by
      intro h
      have h1 : ℓ ∣ (k + P) - k := Nat.dvd_sub h hk_dvd
      have heq : (k + P) - k = P := by omega
      rw [heq] at h1
      have := Nat.le_of_dvd hP_pos h1
      omega
    have htau_pumped : transTable M (k + P) r s_acc := by
      rw [transTable_eq_zExcursion]
      simpa using hP_pump 1
    obtain ⟨w'', hw''_len, hw''_fr⟩ := (hsurj_nonacc (k + P) (by omega) hndvd_P).2 u hu_ne
    have hmem_w'' : w'' ∈ M.accepts := by
      rw [mem_accepts_iff_firstReaches]
      refine ⟨u, by rw [hw''_len]; exact hw''_fr, acceptsFromRend_iff.mpr ⟨s_acc, qf,
        Relation.ReflTransGen.single ⟨r, hδ_u, by rw [hw''_len]; exact htau_pumped⟩, hδ_acc, hqf⟩⟩
    have hd := hdvd_all w'' hmem_w''
    rw [hw''_len] at hd
    exact hndvd_P hd

end Papers.arxiv_2307_16700
