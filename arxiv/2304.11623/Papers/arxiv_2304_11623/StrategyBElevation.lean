module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milad Abolpour, MohammadJavad Salehi, Antti
   Tölli, "Cache-Aided Communications in MISO Networks with Dynamic User Behavior: A Universal
   Solution", arXiv:2304.11623 (v1), https://arxiv.org/abs/2304.11623. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11623.Basic

import PaperLib.Algebra.Order.FloorDiv

/-!
# Transmission Strategy B Parameters and Elevation

Combinatorial parameters, phantom-user elevation, circular-shift indicators, and profile-set
indexing for Transmission Strategy B in dynamic shared-cache MISO networks (`α > η̂` with
non-integer `α / η̂`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2304_11623.theta`, `nu1`, `nu2`: remainder and circular-shift combinatorial
  parameters (`ceil_div_eq_div_add_one`, `mul_nu1_eq_mul_nu2`).
- `Papers.arxiv_2304_11623.strategyBY`, `strategyBERealUsers`, `strategyBE_user_count`:
  phantom-user elevation vector `𝒴_r` and circularly shifted real-user windows `ℰ_r^m`.
- `Papers.arxiv_2304_11623.strategyBKShift`, `card_filter_strategyBKShift_s`,
  `card_filter_strategyBKShift_n`: circular shift activity indicator `𝒦_{r,s}^{m,u}(n) ≠ f*`.
- `Papers.arxiv_2304_11623.skipProfile`, `strategyBI`, `strategyBB`, `sum_strategyBB_eq`:
  remaining-profile enumeration `[P] \ {r}`, tail-profile subset collections `ℐ_c^r`, and
  subset-sum transport over `(Q - 1)`-element profile sets `ℬ_{r,c,I}`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2304.11623v1`):
- Strategy B parameters and elevation (Section `\label{subsection: strategy B}`):
  `theta`, `nu1`, `nu2`, `strategyBY`, `strategyBERealUsers`, `strategyBKShift`, `skipProfile`,
  `strategyBI`, `strategyBB`.
- Multiplicity counting identities (Appendix `\label{subsection: proof B}`):
  `strategyBE_user_count`, `card_filter_strategyBKShift_s`, `card_filter_strategyBKShift_n`,
  `sum_strategyBB_eq`.
-/

namespace Papers.arxiv_2304_11623

public section

section StrategyBParameters

/-- Remainder of spatial multiplexing gain `alpha` modulo delivery parameter `etaHat`. -/
def theta (alpha etaHat : ℕ) : ℕ := alpha % etaHat

theorem theta_def : theta = fun alpha etaHat ↦ alpha % etaHat := by rfl

@[simp]
theorem theta_apply (alpha etaHat : ℕ) : theta alpha etaHat = alpha % etaHat := by rfl

theorem theta_lt {alpha etaHat : ℕ} (h : 0 < etaHat) : theta alpha etaHat < etaHat :=
  Nat.mod_lt alpha h

theorem theta_le {alpha etaHat : ℕ} (h : 0 < etaHat) : theta alpha etaHat ≤ etaHat :=
  le_of_lt (theta_lt h)

theorem etaHat_mul_div_add_theta (alpha etaHat : ℕ) :
    etaHat * (alpha / etaHat) + theta alpha etaHat = alpha := by
  rw [theta_apply]
  exact Nat.div_add_mod alpha etaHat

/-- When `etaHat` does not divide `alpha`, `⌈alpha / etaHat⌉₊ = alpha / etaHat + 1`. -/
theorem ceil_div_eq_div_add_one {alpha etaHat : ℕ} (hpos : 0 < etaHat)
    (hndiv : ¬ etaHat ∣ alpha) :
    ⌈(alpha : ℝ) / (etaHat : ℝ)⌉₊ = alpha / etaHat + 1 := by
  rw [Nat.ceil_div_eq_add_sub_one_div]
  have hmod_pos : 0 < alpha % etaHat :=
    Nat.pos_of_ne_zero (fun h ↦ hndiv (Nat.dvd_of_mod_eq_zero h))
  have hmod_lt : alpha % etaHat < etaHat := Nat.mod_lt alpha hpos
  have hdiv : alpha = etaHat * (alpha / etaHat) + alpha % etaHat :=
    (Nat.div_add_mod alpha etaHat).symm
  have hnum : alpha + etaHat - 1 = etaHat * (alpha / etaHat + 1) + (alpha % etaHat - 1) := by
    calc alpha + etaHat - 1
        = etaHat * (alpha / etaHat) + alpha % etaHat + etaHat - 1 := by rw [← hdiv]
      _ = etaHat * (alpha / etaHat + 1) + (alpha % etaHat - 1) := by
          rw [mul_add, mul_one]
          omega
  have hrem_div : (alpha % etaHat - 1) / etaHat = 0 :=
    Nat.div_eq_of_lt (by omega)
  rw [hnum, Nat.mul_add_div hpos, hrem_div, add_zero]

/-- Number of active shifts per user from the `r`-th profile:
`ν₁ = (Q - 2).choose (Q - t - 2)`. -/
def nu1 (Q t : ℕ) : ℕ := (Q - 2).choose (Q - t - 2)

theorem nu1_def : nu1 = fun Q t ↦ (Q - 2).choose (Q - t - 2) := by rfl

@[simp]
theorem nu1_apply (Q t : ℕ) : nu1 Q t = (Q - 2).choose (Q - t - 2) := by rfl

/-- Total number of `𝒞(n)` profile subsets: `ν₂ = (Q - 1).choose (Q - t - 1)`. -/
def nu2 (Q t : ℕ) : ℕ := (Q - 1).choose (Q - t - 1)

theorem nu2_def : nu2 = fun Q t ↦ (Q - 1).choose (Q - t - 1) := by rfl

@[simp]
theorem nu2_apply (Q t : ℕ) : nu2 Q t = (Q - 1).choose (Q - t - 1) := by rfl

theorem nu1_eq_choose_t {Q t : ℕ} (htQ : t + 2 ≤ Q) : nu1 Q t = (Q - 2).choose t := by
  rw [nu1_apply, ← Nat.choose_symm (by omega)]
  congr 1
  omega

theorem nu2_eq_choose_t {Q t : ℕ} (htQ : t + 1 ≤ Q) : nu2 Q t = (Q - 1).choose t := by
  rw [nu2_apply, ← Nat.choose_symm (by omega)]
  congr 1
  omega

theorem nu1_pos (Q t : ℕ) : 0 < nu1 Q t := by
  rw [nu1_apply]
  exact Nat.choose_pos (by omega)

theorem nu2_pos (Q t : ℕ) : 0 < nu2 Q t := by
  rw [nu2_apply]
  exact Nat.choose_pos (by omega)

theorem nu1_le_nu2 {Q t : ℕ} (htQ : t + 2 ≤ Q) : nu1 Q t ≤ nu2 Q t := by
  rw [nu1_eq_choose_t htQ, nu2_eq_choose_t (by omega)]
  exact Nat.choose_le_choose t (by omega)

theorem mul_nu1_eq_mul_nu2 {Q t : ℕ} (htQ : t + 2 ≤ Q) :
    (Q - 1) * nu1 Q t = (Q - t - 1) * nu2 Q t := by
  rw [nu1_apply, nu2_apply]
  have h := mul_choose_eq (P := Q - 1) (Q := Q - t - 1) (by omega) (by omega)
  have h1 : Q - 1 - 1 = Q - 2 := by omega
  have h2 : Q - t - 1 - 1 = Q - t - 2 := by omega
  rwa [h1, h2] at h

end StrategyBParameters

section StrategyBElevation

/-- Padded CC user vector `𝒴_r` of length `etaHat` for profile `r`, using `none` for phantom
users `f*` when `delta etaHat eta r < etaHat`. -/
def strategyBY {P : ℕ} (etaHat : ℕ) (eta : Fin P → ℕ) (r : Fin P)
    (j : Fin etaHat) : Option (User eta) :=
  if hj : j.1 < delta etaHat eta r then some (ccUser etaHat eta r ⟨j.1, hj⟩) else none

theorem strategyBY_def {P : ℕ} (etaHat : ℕ) (eta : Fin P → ℕ) (r : Fin P) :
    strategyBY etaHat eta r = fun j ↦
      if hj : j.1 < delta etaHat eta r then some (ccUser etaHat eta r ⟨j.1, hj⟩) else none := by
  rfl

theorem strategyBY_eq_some_iff {P : ℕ} (etaHat : ℕ) (eta : Fin P → ℕ) (r : Fin P)
    (j : Fin etaHat) (u : User eta) :
    strategyBY etaHat eta r j = some u ↔
      u.1 = r ∧ u.2.1 = j.1 ∧ j.1 < delta etaHat eta r := by
  rw [strategyBY_def]
  dsimp only
  split_ifs with hj
  · constructor
    · intro h
      have h' : ccUser etaHat eta r ⟨j.1, hj⟩ = u := Option.some.inj h
      refine ⟨?_, ?_, hj⟩
      · rw [← h', ccUser_fst]
      · rw [← h', ccUser_snd_val]
    · rintro ⟨hp, hjval, _⟩
      congr 1
      refine Sigma.ext (by rw [ccUser_fst, hp]) ?_
      refine (Fin.heq_ext_iff (by rw [ccUser_fst, hp])).mpr ?_
      rw [ccUser_snd_val, hjval]
  · exact ⟨False.elim, fun h ↦ absurd h.2.2 hj⟩

theorem strategyBY_injective_some {P : ℕ} {etaHat : ℕ} {eta : Fin P → ℕ} {r : Fin P}
    {j₁ j₂ : Fin etaHat} {u : User eta}
    (h₁ : strategyBY etaHat eta r j₁ = some u)
    (h₂ : strategyBY etaHat eta r j₂ = some u) : j₁ = j₂ := by
  rw [strategyBY_eq_some_iff] at h₁ h₂
  ext
  exact h₁.2.1.symm.trans h₂.2.1

/-- Real users `ℰ_r^m` selected from the circular shift `m` of `𝒴_r` over window length
`theta`. -/
def strategyBERealUsers {P : ℕ} (etaHat theta : ℕ) (eta : Fin P → ℕ) (r : Fin P)
    (m : Fin etaHat) : Finset (User eta) :=
  (Finset.univ : Finset (Fin theta)).biUnion fun i ↦
    Option.elim (strategyBY etaHat eta r ⟨(i.1 + m.1) % etaHat, Nat.mod_lt _ m.pos⟩)
      ∅ singleton

theorem strategyBERealUsers_def {P : ℕ} (etaHat theta : ℕ) (eta : Fin P → ℕ) (r : Fin P)
    (m : Fin etaHat) :
    strategyBERealUsers etaHat theta eta r m =
      (Finset.univ : Finset (Fin theta)).biUnion fun i ↦
        Option.elim (strategyBY etaHat eta r ⟨(i.1 + m.1) % etaHat, Nat.mod_lt _ m.pos⟩)
          ∅ singleton := by
  rfl

@[simp]
theorem mem_strategyBERealUsers_iff {P : ℕ} (etaHat theta : ℕ) (eta : Fin P → ℕ) (r : Fin P)
    (m : Fin etaHat) (u : User eta) :
    u ∈ strategyBERealUsers etaHat theta eta r m ↔
      ∃ i : Fin theta,
        strategyBY etaHat eta r ⟨(i.1 + m.1) % etaHat, Nat.mod_lt _ m.pos⟩ = some u := by
  rw [strategyBERealUsers_def, Finset.mem_biUnion]
  constructor
  · rintro ⟨i, _, hi⟩
    cases hopt : strategyBY etaHat eta r ⟨(i.1 + m.1) % etaHat, Nat.mod_lt _ m.pos⟩ with
    | none => simp [hopt] at hi
    | some v =>
      rw [hopt, Option.elim_some, Finset.mem_singleton] at hi
      exact ⟨i, hi ▸ hopt⟩
  · rintro ⟨i, hi⟩
    refine ⟨i, Finset.mem_univ i, ?_⟩
    rw [hi, Option.elim_some, Finset.mem_singleton]

theorem strategyBERealUsers_subset_ccProfileUsers {P : ℕ} (etaHat theta : ℕ)
    (eta : Fin P → ℕ) (r : Fin P) (m : Fin etaHat) :
    strategyBERealUsers etaHat theta eta r m ⊆ ccProfileUsers etaHat eta r := by
  intro u hu
  rw [mem_strategyBERealUsers_iff] at hu
  rcases hu with ⟨i, hi⟩
  rw [strategyBY_eq_some_iff] at hi
  rcases hi with ⟨hp, hval, hlt⟩
  rw [mem_ccProfileUsers_iff]
  exact ⟨hp, hval.symm ▸ hlt⟩

theorem strategyBERealUsers_fst_eq {P : ℕ} {etaHat theta : ℕ} {eta : Fin P → ℕ}
    {r : Fin P} {m : Fin etaHat} {u : User eta}
    (hu : u ∈ strategyBERealUsers etaHat theta eta r m) : u.1 = r :=
  ((mem_ccProfileUsers_iff etaHat eta r u).mp
    (strategyBERealUsers_subset_ccProfileUsers etaHat theta eta r m hu)).1

theorem card_strategyBERealUsers_le {P : ℕ} (etaHat theta : ℕ) (eta : Fin P → ℕ)
    (r : Fin P) (m : Fin etaHat) :
    (strategyBERealUsers etaHat theta eta r m).card ≤ theta := by
  rw [strategyBERealUsers_def]
  calc
    ((Finset.univ : Finset (Fin theta)).biUnion fun i ↦
        Option.elim (strategyBY etaHat eta r ⟨(i.1 + m.1) % etaHat, Nat.mod_lt _ m.pos⟩)
          ∅ singleton).card
      ≤ ∑ i : Fin theta, (Option.elim
          (strategyBY etaHat eta r ⟨(i.1 + m.1) % etaHat, Nat.mod_lt _ m.pos⟩)
          (∅ : Finset (User eta)) singleton).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin theta, 1 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        cases strategyBY etaHat eta r ⟨(i.1 + m.1) % etaHat, Nat.mod_lt _ m.pos⟩ <;> simp
    _ = theta := by simp

private theorem add_sub_add_mod {a b n : ℕ} (ha : a < n) (hb : b < n) :
    ((a + n - b) % n + b) % n = a := by
  rcases le_or_gt b a with hle | hgt
  · have hsub : a + n - b = n + (a - b) := by omega
    have hlt : a - b < n := by omega
    have hmod : (a + n - b) % n = a - b := by
      rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
    rw [hmod]
    have hadd : a - b + b = a := by omega
    rw [hadd, Nat.mod_eq_of_lt ha]
  · have hlt : a + n - b < n := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have hadd : a + n - b + b = n + a := by omega
    rw [hadd, Nat.add_mod_left, Nat.mod_eq_of_lt ha]

private theorem add_mod_add_sub_mod {a b n : ℕ} (ha : a < n) (hb : b < n) :
    ((a + b) % n + n - b) % n = a := by
  rcases lt_or_ge (a + b) n with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt]
    have hadd : a + b + n - b = n + a := by omega
    rw [hadd, Nat.add_mod_left, Nat.mod_eq_of_lt ha]
  · have hlt2 : a + b - n < n := by omega
    have hmod : (a + b) % n = a + b - n := by
      have hsum : a + b = n + (a + b - n) := by omega
      calc (a + b) % n = (n + (a + b - n)) % n := by rw [← hsum]
        _ = (a + b - n) % n := Nat.add_mod_left _ _
        _ = a + b - n := Nat.mod_eq_of_lt hlt2
    rw [hmod]
    have hsub : a + b - n + n - b = a := by omega
    rw [hsub, Nat.mod_eq_of_lt ha]

private theorem add_mod_eq_iff_eq_sub_mod {a b c n : ℕ} (ha : a < n) (hb : b < n) (hc : c < n) :
    (a + b) % n = c ↔ b = (c + n - a) % n := by
  constructor
  · intro h
    rw [← h, add_comm a b]
    exact (add_mod_add_sub_mod hb ha).symm
  · intro h
    rw [h, add_comm a ((c + n - a) % n)]
    exact add_sub_add_mod hc ha

/-- Each CC user in profile `r` appears in `strategyBERealUsers ... r m` for exactly `theta`
shifts `m : Fin etaHat` when `theta ≤ etaHat`. -/
theorem strategyBE_user_count {P : ℕ} {etaHat theta : ℕ} (htheta : theta ≤ etaHat)
    (eta : Fin P → ℕ) (r : Fin P) {u : User eta} (hu : u ∈ ccProfileUsers etaHat eta r) :
    (Finset.univ.filter fun m : Fin etaHat ↦
      u ∈ strategyBERealUsers etaHat theta eta r m).card = theta := by
  rw [mem_ccProfileUsers_iff] at hu
  rcases hu with ⟨hur, hud⟩
  have hue : u.2.1 < etaHat := lt_of_lt_of_le hud (delta_le_etaHat etaHat eta r)
  have hpos : 0 < etaHat := Nat.zero_lt_of_lt hue
  let f : Fin theta → Fin etaHat := fun i ↦
    ⟨(u.2.1 + etaHat - i.1) % etaHat, Nat.mod_lt _ hpos⟩
  have hf_inj : Function.Injective f := by
    intro i₁ i₂ hEq
    have hmod : (u.2.1 + etaHat - i₁.1) % etaHat = (u.2.1 + etaHat - i₂.1) % etaHat :=
      congrArg Fin.val hEq
    have hi₁ : i₁.1 < etaHat := lt_of_lt_of_le i₁.2 htheta
    have hi₂ : i₂.1 < etaHat := lt_of_lt_of_le i₂.2 htheta
    have hm1 : (i₁.1 + (f i₂).1) % etaHat = u.2.1 :=
      (add_mod_eq_iff_eq_sub_mod hi₁ (f i₂).2 hue).mpr hmod.symm
    have hm2 : (i₂.1 + (f i₂).1) % etaHat = u.2.1 :=
      (add_mod_eq_iff_eq_sub_mod hi₂ (f i₂).2 hue).mpr rfl
    rw [add_comm i₁.1 (f i₂).1] at hm1
    rw [add_comm i₂.1 (f i₂).1] at hm2
    have h1 := (add_mod_eq_iff_eq_sub_mod (f i₂).2 hi₁ hue).mp hm1
    have h2 := (add_mod_eq_iff_eq_sub_mod (f i₂).2 hi₂ hue).mp hm2
    exact Fin.ext (h1.trans h2.symm)
  have himg :
      (Finset.univ : Finset (Fin theta)).image f =
        Finset.univ.filter fun m : Fin etaHat ↦
          u ∈ strategyBERealUsers etaHat theta eta r m := by
    ext m
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter,
      mem_strategyBERealUsers_iff]
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨i, ?_⟩
      rw [strategyBY_eq_some_iff]
      have hi : i.1 < etaHat := lt_of_lt_of_le i.2 htheta
      have hstep : (i.1 + (u.2.1 + etaHat - i.1) % etaHat) % etaHat = u.2.1 := by
        rw [add_comm]
        exact add_sub_add_mod hue hi
      refine ⟨hur, ?_, ?_⟩
      · exact hstep.symm
      · exact lt_of_eq_of_lt hstep hud
    · rintro ⟨i, hi⟩
      rw [strategyBY_eq_some_iff] at hi
      rcases hi with ⟨_, huval, _⟩
      dsimp only [Fin.val_mk] at huval
      have hi' : i.1 < etaHat := lt_of_lt_of_le i.2 htheta
      refine ⟨i, Fin.ext ?_⟩
      exact ((add_mod_eq_iff_eq_sub_mod hi' m.2 hue).mp huval.symm).symm
  rw [← himg, Finset.card_image_of_injective _ hf_inj, Finset.card_fin]

/-- Circular shift indicator `𝒦_{r,s}^{m,u}(n) ≠ f*`: `true` when position `n` under shift `s`
falls inside the `nu1` active slots out of `nu2`. -/
def strategyBKShift (nu1 nu2 : ℕ) (s n : Fin nu2) : Bool :=
  decide ((n.1 + nu2 - s.1) % nu2 < nu1)

theorem strategyBKShift_def :
    strategyBKShift = fun nu1 nu2 (s n : Fin nu2) ↦ decide ((n.1 + nu2 - s.1) % nu2 < nu1) := by
  rfl

@[simp]
theorem strategyBKShift_eq_true (nu1 nu2 : ℕ) (s n : Fin nu2) :
    strategyBKShift nu1 nu2 s n = true ↔ (n.1 + nu2 - s.1) % nu2 < nu1 := by
  simp [strategyBKShift_def]

theorem card_filter_strategyBKShift_s {nu1 nu2 : ℕ} (hnu : nu1 ≤ nu2) (n : Fin nu2) :
    (Finset.univ.filter fun s : Fin nu2 ↦ strategyBKShift nu1 nu2 s n = true).card = nu1 := by
  let g : Fin nu2 → Fin nu2 := fun k ↦ ⟨(n.1 + nu2 - k.1) % nu2, Nat.mod_lt _ n.pos⟩
  have hg_invol : Function.Involutive g := by
    intro k
    ext
    dsimp only [g]
    have hmod : ((g k).1 + k.1) % nu2 = n.1 := add_sub_add_mod n.2 k.2
    exact ((add_mod_eq_iff_eq_sub_mod (g k).2 k.2 n.2).mp hmod).symm
  have himg :
      (Finset.univ.filter fun k : Fin nu2 ↦ k.1 < nu1).image g =
        Finset.univ.filter fun s : Fin nu2 ↦ strategyBKShift nu1 nu2 s n = true := by
    ext s
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      strategyBKShift_eq_true]
    constructor
    · rintro ⟨k, hk, rfl⟩
      have h := congrArg Fin.val (hg_invol k)
      dsimp only [g] at h
      rwa [h]
    · intro hs
      refine ⟨g s, hs, hg_invol s⟩
  rw [← himg, Finset.card_image_of_injective _ hg_invol.injective]
  have hlt :
      (Finset.univ.filter fun k : Fin nu2 ↦ k.1 < nu1) =
        (Finset.range nu1).attach.map
          ⟨fun x ↦ ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) hnu⟩,
            fun a b h ↦ by ext; simpa using Fin.mk.inj h⟩ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Finset.mem_attach, Finset.mem_range, Subtype.exists]
    constructor
    · intro hk
      exact ⟨k.1, hk, by ext; rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact hx
  rw [hlt, Finset.card_map, Finset.card_attach, Finset.card_range]

theorem card_filter_strategyBKShift_n {nu1 nu2 : ℕ} (hnu : nu1 ≤ nu2) (s : Fin nu2) :
    (Finset.univ.filter fun n : Fin nu2 ↦ strategyBKShift nu1 nu2 s n = true).card = nu1 := by
  let f : Fin nu2 → Fin nu2 := fun n ↦ ⟨(n.1 + nu2 - s.1) % nu2, Nat.mod_lt _ s.pos⟩
  let fInv : Fin nu2 → Fin nu2 := fun k ↦ ⟨(k.1 + s.1) % nu2, Nat.mod_lt _ s.pos⟩
  have hleft : Function.LeftInverse fInv f := by
    intro n
    ext
    dsimp only [f, fInv]
    exact add_sub_add_mod n.2 s.2
  have hright : Function.RightInverse fInv f := by
    intro k
    ext
    dsimp only [f, fInv]
    exact add_mod_add_sub_mod k.2 s.2
  have himg :
      (Finset.univ.filter fun k : Fin nu2 ↦ k.1 < nu1).image fInv =
        Finset.univ.filter fun n : Fin nu2 ↦ strategyBKShift nu1 nu2 s n = true := by
    ext n
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      strategyBKShift_eq_true]
    constructor
    · rintro ⟨k, hk, rfl⟩
      have h := congrArg Fin.val (hright k)
      dsimp only [f, fInv] at h
      rwa [h]
    · intro hn
      exact ⟨f n, hn, hleft n⟩
  rw [← himg, Finset.card_image_of_injective _ hright.injective]
  have hlt :
      (Finset.univ.filter fun k : Fin nu2 ↦ k.1 < nu1) =
        (Finset.range nu1).attach.map
          ⟨fun x ↦ ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) hnu⟩,
            fun a b h ↦ by ext; simpa using Fin.mk.inj h⟩ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Finset.mem_attach, Finset.mem_range, Subtype.exists]
    constructor
    · intro hk
      exact ⟨k.1, hk, by ext; rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact hx
  rw [hlt, Finset.card_map, Finset.card_attach, Finset.card_range]

/-- Order-preserving enumeration `Fin (P - 1) → Fin P` of the remaining profiles
`overline{𝒫}_r = [P] \ {r}` via `Fin.succAbove`. -/
def skipProfile {P : ℕ} (r : Fin P) (j : Fin (P - 1)) : Fin P :=
  Fin.cast (Nat.sub_add_cancel r.pos)
    ((Fin.cast (Nat.sub_add_cancel r.pos).symm r).succAbove j)

theorem skipProfile_def {P : ℕ} (r : Fin P) (j : Fin (P - 1)) :
    skipProfile r j =
      Fin.cast (Nat.sub_add_cancel r.pos)
        ((Fin.cast (Nat.sub_add_cancel r.pos).symm r).succAbove j) := by
  rfl

theorem strictMono_skipProfile {P : ℕ} (r : Fin P) : StrictMono (skipProfile r) := by
  intro a b hab
  rw [skipProfile_def, skipProfile_def]
  exact Fin.strictMono_succAbove _ hab

theorem skipProfile_injective {P : ℕ} (r : Fin P) : Function.Injective (skipProfile r) :=
  (strictMono_skipProfile r).injective

theorem skipProfile_ne {P : ℕ} (r : Fin P) (j : Fin (P - 1)) : skipProfile r j ≠ r := by
  intro h
  have h' :
      (Fin.cast (Nat.sub_add_cancel r.pos).symm r).succAbove j =
        Fin.cast (Nat.sub_add_cancel r.pos).symm r := by
    ext
    simpa [skipProfile_def] using congrArg Fin.val h
  exact Fin.succAbove_ne _ _ h'

theorem image_skipProfile_univ {P : ℕ} (r : Fin P) :
    (Finset.univ : Finset (Fin (P - 1))).image (skipProfile r) = Finset.univ.erase r := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro p hp
    rw [Finset.mem_image] at hp
    rcases hp with ⟨j, _, rfl⟩
    exact Finset.mem_erase.mpr ⟨skipProfile_ne r j, Finset.mem_univ _⟩
  · rw [Finset.card_image_of_injective _ (skipProfile_injective r), Finset.card_fin,
      Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_fin]

/-- Collection `ℐ_c^r` of `(Q - 2)`-subsets of remaining tail profiles strictly after `c` in
`Fin (P - 1)`. -/
def strategyBI (P Q : ℕ) (c : Fin (P - 1)) : Finset (Finset (Fin (P - 1))) :=
  (tailProfiles c).powersetCard (Q - 2)

theorem strategyBI_def (P Q : ℕ) (c : Fin (P - 1)) :
    strategyBI P Q c = (tailProfiles c).powersetCard (Q - 2) := by
  rfl

theorem card_strategyBI (P Q : ℕ) (c : Fin (P - 1)) :
    (strategyBI P Q c).card = (P - c.1 - 2).choose (Q - 2) := by
  rw [strategyBI_def, Finset.card_powersetCard, card_tailProfiles]
  congr 1
  omega

/-- Profile set `ℬ_{r,c,I}` of size `Q - 1` embedded into `Fin P \ {r}`. -/
def strategyBB {P : ℕ} (r : Fin P) (c : Fin (P - 1))
    (I : Finset (Fin (P - 1))) : Finset (Fin P) :=
  insert (skipProfile r c) (I.image (skipProfile r))

theorem strategyBB_def {P : ℕ} (r : Fin P) (c : Fin (P - 1)) (I : Finset (Fin (P - 1))) :
    strategyBB r c I = insert (skipProfile r c) (I.image (skipProfile r)) := by
  rfl

theorem strategyBB_eq_image_insert {P : ℕ} (r : Fin P) (c : Fin (P - 1))
    (I : Finset (Fin (P - 1))) :
    strategyBB r c I = (insert c I).image (skipProfile r) := by
  rw [strategyBB_def, Finset.image_insert]

theorem card_strategyBB {P Q : ℕ} {r : Fin P} {c : Fin (P - 1)}
    {I : Finset (Fin (P - 1))} (hQ : 2 ≤ Q) (hI : I ∈ strategyBI P Q c) :
    (strategyBB r c I).card = Q - 1 := by
  rw [strategyBI_def, Finset.mem_powersetCard] at hI
  have hcI : c ∉ I := fun hc ↦ by
    have := (mem_tailProfiles_iff c c).mp (hI.1 hc)
    exact lt_irrefl c this
  rw [strategyBB_eq_image_insert, Finset.card_image_of_injective _ (skipProfile_injective r),
    Finset.card_insert_of_notMem hcI, hI.2]
  omega

theorem strategyBB_not_mem_self {P : ℕ} (r : Fin P) (c : Fin (P - 1))
    (I : Finset (Fin (P - 1))) : r ∉ strategyBB r c I := by
  rw [strategyBB_eq_image_insert, Finset.mem_image]
  rintro ⟨x, _, hx⟩
  exact skipProfile_ne r x hx

/-- Transport any sum over `(c, I)` with `c : Fin (P - Q + 1)` and `I ∈ strategyBI P Q c'`
directly to a sum over all `(Q - 1)`-subsets `B` of `Finset.univ.erase r`. -/
theorem sum_strategyBB_eq {P Q : ℕ} {M : Type*} [AddCommMonoid M]
    (hQ : 2 ≤ Q) (hQP : Q ≤ P) (r : Fin P) (f : Finset (Fin P) → M) :
    ∑ c : Fin (P - Q + 1),
      ∑ I ∈ strategyBI P Q (Fin.castLE (by omega) c),
        f (strategyBB r (Fin.castLE (by omega) c) I) =
      ∑ B ∈ (Finset.univ.erase r).powersetCard (Q - 1), f B := by
  have hQ1 : 1 ≤ Q - 1 := by omega
  have hQP1 : Q - 1 ≤ P - 1 := by omega
  have hc_img :
      (Finset.univ : Finset (Fin (P - Q + 1))).image
          (Fin.castLE (by omega) : Fin (P - Q + 1) → Fin (P - 1)) =
        Finset.univ.filter fun c' : Fin (P - 1) ↦ c'.1 ≤ (P - 1) - (Q - 1) := by
    ext c'
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨c, rfl⟩
      simp only [Fin.val_castLE]
      omega
    · intro hc'
      refine ⟨⟨c'.1, by omega⟩, by ext; rfl⟩
  have hstep1 :
      ∑ c : Fin (P - Q + 1),
        ∑ I ∈ strategyBI P Q (Fin.castLE (by omega) c),
          f (strategyBB r (Fin.castLE (by omega) c) I) =
        ∑ c' ∈ Finset.univ.filter (fun c' : Fin (P - 1) ↦ c'.1 ≤ (P - 1) - (Q - 1)),
          ∑ A ∈ ((tailProfiles c').powersetCard ((Q - 1) - 1)).image (insert c'),
            f (A.image (skipProfile r)) := by
    rw [← hc_img, Finset.sum_image (fun a _ b _ h ↦ Fin.castLE_injective _ h)]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    set c' : Fin (P - 1) := Fin.castLE (by omega) c
    have hinj :
        (↑((tailProfiles c').powersetCard ((Q - 1) - 1)) :
          Set (Finset (Fin (P - 1)))).InjOn (insert c') := by
      intro I₁ hI₁ I₂ hI₂ hEq
      have hc₁ : c' ∉ I₁ := fun hc ↦ lt_irrefl c' ((mem_tailProfiles_iff c' c').mp
        ((Finset.mem_powersetCard.mp hI₁).1 hc))
      have hc₂ : c' ∉ I₂ := fun hc ↦ lt_irrefl c' ((mem_tailProfiles_iff c' c').mp
        ((Finset.mem_powersetCard.mp hI₂).1 hc))
      have h1 : (insert c' I₁).erase c' = I₁ := Finset.erase_insert hc₁
      have h2 : (insert c' I₂).erase c' = I₂ := Finset.erase_insert hc₂
      rw [← h1, ← h2, hEq]
    rw [Finset.sum_image hinj]
    have hQsub : Q - 2 = (Q - 1) - 1 := by omega
    rw [strategyBI_def, hQsub]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [strategyBB_eq_image_insert]
  rw [hstep1]
  have hdisj :
      ((Finset.univ.filter fun c' : Fin (P - 1) ↦ c'.1 ≤ (P - 1) - (Q - 1) :
          Finset (Fin (P - 1))) : Set (Fin (P - 1))).PairwiseDisjoint
        (fun c' ↦ ((tailProfiles c').powersetCard ((Q - 1) - 1)).image (insert c')) :=
    (pairwiseDisjoint_insert_tailPowerset (P := P - 1) (Q := Q - 1)).subset
      (Finset.coe_subset.mpr (Finset.subset_univ _))
  rw [← Finset.sum_biUnion hdisj, ← powersetCard_eq_biUnion_min hQ1 hQP1]
  have hAimg :
      ((Finset.univ : Finset (Fin (P - 1))).powersetCard (Q - 1)).image
          (Finset.image (skipProfile r)) =
        (Finset.univ.erase r).powersetCard (Q - 1) := by
    ext B
    simp only [Finset.mem_image, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    constructor
    · rintro ⟨A, hAcard, rfl⟩
      refine ⟨?_, ?_⟩
      · intro p hp
        rw [Finset.mem_image] at hp
        rcases hp with ⟨x, _, rfl⟩
        exact Finset.mem_erase.mpr ⟨skipProfile_ne r x, Finset.mem_univ _⟩
      · rw [Finset.card_image_of_injective _ (skipProfile_injective r), hAcard]
    · rintro ⟨hBsub, hBcard⟩
      let A : Finset (Fin (P - 1)) := Finset.univ.filter (fun x ↦ skipProfile r x ∈ B)
      have hAB : A.image (skipProfile r) = B := by
        ext p
        simp only [A, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact hx
        · intro hp
          have hpe : p ∈ Finset.univ.erase r := hBsub hp
          rw [← image_skipProfile_univ, Finset.mem_image] at hpe
          rcases hpe with ⟨x, _, rfl⟩
          exact ⟨x, hp, rfl⟩
      refine ⟨A, ?_, hAB⟩
      rw [← Finset.card_image_of_injective A (skipProfile_injective r), hAB, hBcard]
  have hAinj :
      (↑((Finset.univ : Finset (Fin (P - 1))).powersetCard (Q - 1)) :
        Set (Finset (Fin (P - 1)))).InjOn (Finset.image (skipProfile r)) := by
    intro A₁ _ A₂ _ hEq
    ext x
    have : skipProfile r x ∈ A₁.image (skipProfile r) ↔
        skipProfile r x ∈ A₂.image (skipProfile r) := by rw [hEq]
    simpa [Finset.mem_image, (skipProfile_injective r).eq_iff] using this
  rw [← hAimg, Finset.sum_image hAinj]

end StrategyBElevation

end

end Papers.arxiv_2304_11623
