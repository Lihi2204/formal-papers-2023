module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xusheng Zhang, Werner Krauth, "Diameters of
   symmetric and lifted simple exclusion models", arXiv:2311.17346 (v1),
   https://arxiv.org/abs/2311.17346, DOI: https://doi.org/10.1007/s10955-024-03312-w. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_17346.LiftedTasepLower

/-!
# Lifted TASEP Shift Invariance and Stages 1–2 Upper Bounds

Formalization under standard Lean axioms of cyclic shift invariance for extended directed
distances in `liftedTasepDigraph N L`, Stage 1 (`edist x configB' ≤ N * (L - N) + 3 * L`), and
Stage 2 (`edist configB' configA ≤ N ^ 2` and `edist configB' (shift configA) ≤ N ^ 2 + L`) of
the four-stage upper bound construction for the lifted TASEP diameter.

## Main declarations

- `Papers.«arxiv-2311.17346».edist_le_shiftLiftedTasep`: cyclic shift inequality for extended
  directed distance in `liftedTasepDigraph N L`.
- `Papers.«arxiv-2311.17346».edist_to_configB'_le`: Stage 1 upper bound
  `edist x (configB' N L hN hNL.le) ≤ N * (L - N) + 3 * L`.
- `Papers.«arxiv-2311.17346».edist_configB'_to_configA_le`,
  `Papers.«arxiv-2311.17346».edist_configB'_to_configA_shift_le`: Stage 2 upper bounds
  from `configB'` to `configA` (`≤ N ^ 2`) and its counterclockwise one-site shift (`≤ N ^ 2 + L`).

## Source correspondence

- `LTASEPDiameterArxiv.tex`:
  - Section 2.2, `\label{thm:LT}` (Stages 1 and 2 of the four-stage proof):
    `edist_le_shiftLiftedTasep`, `edist_to_configB'_le`, `edist_configB'_to_configA_le`,
    `edist_configB'_to_configA_shift_le`.
-/

@[expose] public section

open Finset Function Relation
open scoped BigOperators

namespace Papers.arxiv_2311_17346

/-! ### 1. Shared step, iteration, and Finset helpers -/

/-- One forward step changes extended distance by at most `1`. -/
lemma liftedTasep_edist_forwardStep_le {N L : ℕ} (c : LiftedTasepConfig N L) :
    (liftedTasepDigraph N L).edist c (forwardStep c) ≤ 1 :=
  Digraph.edist_le_of_adj (Or.inl rfl)

/-- One pullback step changes extended distance by at most `1`. -/
lemma liftedTasep_edist_pullbackStep_le {N L : ℕ} (c : LiftedTasepConfig N L) :
    (liftedTasepDigraph N L).edist c (pullbackStep c) ≤ 1 :=
  Digraph.edist_le_of_adj (Or.inr rfl)

/-- Iterating `forwardStep` `k` times increases extended distance by at most `k`. -/
lemma liftedTasep_edist_forwardStep_iterate_le {N L : ℕ} (c : LiftedTasepConfig N L) (k : ℕ) :
    (liftedTasepDigraph N L).edist c (forwardStep^[k] c) ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (liftedTasepDigraph N L).edist_triangle _ _ _ |>.trans
      (add_le_add ih (liftedTasep_edist_forwardStep_le _)) |>.trans_eq (by simp)

/-- Iterating `forwardStep.symm` `k` times is right-inverse to iterating `forwardStep` `k` times. -/
lemma forwardStep_iterate_symm_cancel {N L : ℕ} (k : ℕ) (y : LiftedTasepConfig N L) :
    forwardStep^[k] (forwardStep.symm^[k] y) = y := by
  induction k generalizing y with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', forwardStep.apply_symm_apply]
    exact ih y

/-- Simplification for erasing an element after inserting into `S.erase a`. -/
lemma erase_insert_erase_eq {α : Type*} [DecidableEq α] {S : Finset α} {a x y : α}
    (ha : a ∈ S) (hxy : x = y) (hy : y = a ∨ y ∉ S) :
    (insert x (S.erase a)).erase y = S.erase a := by
  subst hxy
  rcases hy with rfl | hy
  · rw [Finset.insert_erase ha]
  · exact Finset.erase_insert (fun h ↦ hy (Finset.erase_subset _ _ h))

/-- Cardinality of `{s : Fin L | a ≤ s.val < b}` when `b ≤ L`. -/
lemma card_filter_Ico_fin {L : ℕ} (a b : ℕ) (hb : b ≤ L) :
    (Finset.univ.filter fun s : Fin L ↦ a ≤ s.val ∧ s.val < b).card = b - a := by
  trans (Finset.univ : Finset (Fin (b - a))).card
  · refine Finset.card_bij
      (fun s hs ↦ ⟨s.val - a, by have := (Finset.mem_filter.mp hs).2; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun s₁ hs₁ s₂ hs₂ h ↦ Fin.ext (by
        have h1 := (Finset.mem_filter.mp hs₁).2
        have h2 := (Finset.mem_filter.mp hs₂).2
        have := Fin.mk.inj h
        omega))
      (fun i _ ↦ ⟨⟨a + i.val, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
        Fin.ext (by dsimp; omega)⟩)
  · simp

/-- Cardinality of `{s : Fin L | s.val < b}` when `b ≤ L`. -/
private lemma card_filter_lt_fin {L : ℕ} (b : ℕ) (hb : b ≤ L) :
    (Finset.univ.filter fun s : Fin L ↦ s.val < b).card = b := by
  simpa using card_filter_Ico_fin (L := L) 0 b hb

/-- Non-wrapping `nextSite` formula. -/
lemma nextSite_eq_succ {L : ℕ} (s : Fin L) (hs : s.val + 1 < L) :
    nextSite s = ⟨s.val + 1, hs⟩ :=
  Fin.ext (Nat.mod_eq_of_lt hs)

/-- Non-wrapping `prevSite` formula. -/
lemma prevSite_eq_pred {L : ℕ} (s : Fin L) (hs : 0 < s.val) :
    prevSite s = ⟨s.val - 1, by omega⟩ := by
  ext
  have := s.isLt
  change (s.val + L - 1) % L = s.val - 1
  rw [show s.val + L - 1 = (s.val - 1) + L by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]

/-- Modular reduction of a natural number into `Fin L` when `0 < L`. -/
def siteOfNat {L : ℕ} (hL : 0 < L) (n : ℕ) : Fin L :=
  ⟨n % L, Nat.mod_lt n hL⟩

/-- Successor law for `siteOfNat`. -/
lemma siteOfNat_succ {L : ℕ} (hL : 0 < L) (n : ℕ) :
    siteOfNat hL (n + 1) = nextSite (siteOfNat hL n) := by
  ext
  change (n + 1) % L = (n % L + 1) % L
  simp [Nat.add_mod]

/-- Iterating `forwardStep` across a block of occupied sites advances only the pointer. -/
lemma forwardStep_iterate_blocked {N L : ℕ} (c : LiftedTasepConfig N L) (k : ℕ)
    (hk : c.active.val + k < L)
    (hmem : ∀ (j : ℕ) (_hj : j < k),
      (⟨c.active.val + j + 1, by omega⟩ : Fin L) ∈ c.config.sites) :
    (forwardStep^[k] c).config = c.config ∧
      (forwardStep^[k] c).active = ⟨c.active.val + k, hk⟩ := by
  induction k with
  | zero => exact ⟨rfl, Fin.ext rfl⟩
  | succ k ih =>
    obtain ⟨hc, ha⟩ := ih (by omega) (fun j hj ↦ hmem j (by omega))
    have hnext : nextSite (forwardStep^[k] c).active = ⟨c.active.val + k + 1, hk⟩ := by
      rw [ha]
      exact nextSite_eq_succ ⟨c.active.val + k, by omega⟩ hk
    have hnextMem : nextSite (forwardStep^[k] c).active ∈ (forwardStep^[k] c).config.sites := by
      rw [hnext, hc]
      exact hmem k (Nat.lt_succ_self k)
    rw [Function.iterate_succ_apply', forwardStep_coe, forwardStepFun_of_mem hnextMem]
    exact ⟨hc, hnext⟩

/-- Iterating `forwardStep` across unblocked sites modulo `L` transports the active particle. -/
lemma forwardStep_iterate_unblocked_mod {N L : ℕ} (hL : 0 < L)
    (c : LiftedTasepConfig N L) (k : ℕ) (hk : k < L)
    (hnot : ∀ (j : ℕ) (_hj1 : 1 ≤ j) (_hjk : j ≤ k),
      siteOfNat hL (c.active.val + j) ∉ c.config.sites) :
    (forwardStep^[k] c).config.sites =
        insert (siteOfNat hL (c.active.val + k)) (c.config.sites.erase c.active) ∧
      (forwardStep^[k] c).active = siteOfNat hL (c.active.val + k) := by
  induction k with
  | zero =>
    have ha : siteOfNat hL (c.active.val + 0) = c.active := by
      ext
      simp [siteOfNat, Nat.mod_eq_of_lt c.active.isLt]
    rw [ha, Finset.insert_erase c.active_mem]
    exact ⟨rfl, rfl⟩
  | succ k ih =>
    obtain ⟨hsites, ha⟩ := ih (by omega) (fun j hj1 hjk ↦ hnot j hj1 (by omega))
    have hnext : nextSite (forwardStep^[k] c).active = siteOfNat hL (c.active.val + (k + 1)) := by
      rw [ha, ← siteOfNat_succ, add_assoc]
    have hnextNot : nextSite (forwardStep^[k] c).active ∉ (forwardStep^[k] c).config.sites := by
      rw [hnext, hsites, Finset.mem_insert]
      push Not
      refine ⟨fun heq ↦ ?_,
        fun hmem ↦ hnot (k + 1) (by omega) le_rfl (Finset.erase_subset _ _ hmem)⟩
      have hval : (c.active.val + (k + 1)) % L = (c.active.val + k) % L := Fin.ext_iff.mp heq
      set r := (c.active.val + k) % L
      have hr : r < L := Nat.mod_lt _ hL
      have h1 : (r + 1) % L = r :=
        (by rw [← add_assoc, Nat.add_mod (c.active.val + k) 1 L]; simp [r] :
          (c.active.val + (k + 1)) % L = (r + 1) % L).symm.trans hval
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt hr) with hlt1 | heq1
      · rw [Nat.mod_eq_of_lt hlt1] at h1
        omega
      · have heq1' : r + 1 = L := heq1
        rw [heq1', Nat.mod_self] at h1
        omega
    have hfb := forwardStepFun_of_notMem hnextNot
    rw [Function.iterate_succ_apply', forwardStep_coe]
    refine ⟨?_, hfb.2.trans hnext⟩
    rw [hfb.1, hnext, ha, hsites]
    congr 1
    refine Finset.erase_insert ?_
    rcases eq_or_ne k 0 with rfl | hk0
    · have h0 : siteOfNat hL (c.active.val + 0) = c.active := by
        ext
        simp [siteOfNat, Nat.mod_eq_of_lt c.active.isLt]
      rw [h0]
      exact Finset.notMem_erase _ _
    · exact fun h ↦ hnot k (by omega) (by omega) (Finset.erase_subset _ _ h)

/-- Non-wrapping specialization of `forwardStep_iterate_unblocked_mod`. -/
lemma forwardStep_iterate_unblocked {N L : ℕ} (c : LiftedTasepConfig N L) (k : ℕ)
    (hk : c.active.val + k < L)
    (hnot : ∀ (j : ℕ) (_hj1 : 1 ≤ j) (_hjk : j ≤ k),
      (⟨c.active.val + j, by omega⟩ : Fin L) ∉ c.config.sites) :
    (forwardStep^[k] c).config.sites =
        insert ⟨c.active.val + k, hk⟩ (c.config.sites.erase c.active) ∧
      (forwardStep^[k] c).active = ⟨c.active.val + k, hk⟩ := by
  have hL : 0 < L := lt_of_le_of_lt (Nat.zero_le _) hk
  have hsite : siteOfNat hL (c.active.val + k) = ⟨c.active.val + k, hk⟩ :=
    Fin.ext (Nat.mod_eq_of_lt hk)
  have hit := forwardStep_iterate_unblocked_mod hL c k (by omega) (fun j hj1 hjk ↦ by
    have hj : siteOfNat hL (c.active.val + j) = ⟨c.active.val + j, by omega⟩ :=
      Fin.ext (Nat.mod_eq_of_lt (by omega))
    rw [hj]
    exact hnot j hj1 hjk)
  rwa [hsite] at hit

/-! ### 2. Cyclic shift invariance of directed distance -/

private def cycDist {L : ℕ} (b x : Fin L) : ℕ :=
  (b.val + L - x.val) % L

private lemma cycDist_shiftSite {L : ℕ} (s b x : Fin L) :
    cycDist (shiftSite s b) (shiftSite s x) = cycDist b x := by
  have hb := b.isLt
  have hx := x.isLt
  have hs := s.isLt
  change ((b.val + s.val) % L + L - (x.val + s.val) % L) % L = (b.val + L - x.val) % L
  rcases lt_or_ge (b.val + s.val) L with hbs | hbs <;>
    rcases lt_or_ge (x.val + s.val) L with hxs | hxs
  · rw [Nat.mod_eq_of_lt hbs, Nat.mod_eq_of_lt hxs]
    congr 1
    omega
  · have hxs' : (x.val + s.val) % L = x.val + s.val - L := by
      rw [Nat.mod_eq_sub_mod hxs, Nat.mod_eq_of_lt (by omega)]
    rw [Nat.mod_eq_of_lt hbs, hxs',
      show b.val + s.val + L - (x.val + s.val - L) = (b.val + L - x.val) + L by omega,
      Nat.add_mod_right]
  · have hbs' : (b.val + s.val) % L = b.val + s.val - L := by
      rw [Nat.mod_eq_sub_mod hbs, Nat.mod_eq_of_lt (by omega)]
    rw [hbs', Nat.mod_eq_of_lt hxs,
      show b.val + s.val - L + L - (x.val + s.val) = b.val - x.val by omega,
      show b.val + L - x.val = (b.val - x.val) + L by omega, Nat.add_mod_right]
  · have hbs' : (b.val + s.val) % L = b.val + s.val - L := by
      rw [Nat.mod_eq_sub_mod hbs, Nat.mod_eq_of_lt (by omega)]
    have hxs' : (x.val + s.val) % L = x.val + s.val - L := by
      rw [Nat.mod_eq_sub_mod hxs, Nat.mod_eq_of_lt (by omega)]
    rw [hbs', hxs']
    congr 1
    omega

private lemma cycDist_lt_of_lt {L : ℕ} {b x : Fin L} (hxb : x < b) :
    cycDist b x = b.val - x.val := by
  have hb := b.isLt
  have hxb' : x.val < b.val := hxb
  change (b.val + L - x.val) % L = b.val - x.val
  rw [show b.val + L - x.val = (b.val - x.val) + L by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]

private lemma cycDist_gt_of_gt {L : ℕ} {b x : Fin L} (hbx : b < x) :
    cycDist b x = b.val + L - x.val := by
  have hx := x.isLt
  have hbx' : b.val < x.val := hbx
  change (b.val + L - x.val) % L = b.val + L - x.val
  exact Nat.mod_eq_of_lt (by omega)

private lemma cycDist_prevIn_le {L : ℕ} {S : Finset (Fin L)} {b x : Fin L}
    (hx : x ∈ S.erase b) :
    cycDist b (prevIn S b) ≤ cycDist b x ∧
      (cycDist b x ≤ cycDist b (prevIn S b) → x = prevIn S b) := by
  have hne : x ≠ b := (Finset.mem_erase.mp hx).1
  have hr : (S.erase b).Nonempty := ⟨x, hx⟩
  by_cases h1 : ((S.erase b).filter (· < b)).Nonempty
  · obtain ⟨p, hp_mem⟩ := h1
    have hp_max := Finset.max'_mem _ ⟨p, hp_mem⟩
    have hplt : ((S.erase b).filter (· < b)).max' ⟨p, hp_mem⟩ < b :=
      (Finset.mem_filter.mp hp_max).2
    have hp_eq : prevIn S b = ((S.erase b).filter (· < b)).max' ⟨p, hp_mem⟩ :=
      prevIn_eq_max'_below S b _ (Finset.mem_filter.mp hp_max).1 hplt
        (fun s hs hsb ↦ Finset.le_max' _ s (Finset.mem_filter.mpr ⟨hs, hsb⟩))
    have hplt' : prevIn S b < b := hp_eq ▸ hplt
    have hdp : cycDist b (prevIn S b) = b.val - (prevIn S b).val := cycDist_lt_of_lt hplt'
    rcases lt_or_gt_of_ne hne with hxb | hbx
    · have hxle : x ≤ prevIn S b :=
        hp_eq ▸ Finset.le_max' _ x (Finset.mem_filter.mpr ⟨hx, hxb⟩)
      have hxle' : x.val ≤ (prevIn S b).val := hxle
      have hplt'' : (prevIn S b).val < b.val := hplt'
      rw [hdp, cycDist_lt_of_lt hxb]
      exact ⟨by omega, fun hle ↦ Fin.ext (by omega)⟩
    · have hxLt := x.isLt
      have hplt'' : (prevIn S b).val < b.val := hplt'
      rw [hdp, cycDist_gt_of_gt hbx]
      exact ⟨by omega, fun hle ↦ by omega⟩
  · have hnone : ∀ s ∈ S.erase b, ¬ s < b :=
      fun s hs hsb ↦ h1 ⟨s, Finset.mem_filter.mpr ⟨hs, hsb⟩⟩
    have hp_max := Finset.max'_mem (S.erase b) hr
    have hp_eq : prevIn S b = (S.erase b).max' hr :=
      prevIn_eq_max'_above S b _ hp_max hnone (fun s hs ↦ Finset.le_max' _ s hs)
    have hpmem : prevIn S b ∈ S.erase b := hp_eq ▸ hp_max
    have hpgt : b < prevIn S b :=
      lt_of_le_of_ne (not_lt.mp (hnone _ hpmem)) (Finset.mem_erase.mp hpmem).1.symm
    have hxgt : b < x := lt_of_le_of_ne (not_lt.mp (hnone x hx)) hne.symm
    have hxle : x ≤ prevIn S b := hp_eq ▸ Finset.le_max' (S.erase b) x hx
    have hxle' : x.val ≤ (prevIn S b).val := hxle
    have hpLt := (prevIn S b).isLt
    rw [cycDist_gt_of_gt hpgt, cycDist_gt_of_gt hxgt]
    exact ⟨by omega, fun hle ↦ Fin.ext (by omega)⟩

private lemma prevIn_image_shiftSite {L : ℕ} (s : Fin L) (S : Finset (Fin L)) (b : Fin L) :
    prevIn (S.image (shiftSite s)) (shiftSite s b) = shiftSite s (prevIn S b) := by
  by_cases hr : (S.erase b).Nonempty
  · have hp_mem : prevIn S b ∈ S.erase b := prevIn_mem_erase hr
    have hsp_mem : shiftSite s (prevIn S b) ∈ (S.image (shiftSite s)).erase (shiftSite s b) :=
      Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hp_mem).1 (shiftSite_injective s h),
        Finset.mem_image.mpr ⟨prevIn S b, (Finset.mem_erase.mp hp_mem).2, rfl⟩⟩
    have hr' : ((S.image (shiftSite s)).erase (shiftSite s b)).Nonempty := ⟨_, hsp_mem⟩
    have hp'_mem : prevIn (S.image (shiftSite s)) (shiftSite s b) ∈
        (S.image (shiftSite s)).erase (shiftSite s b) := prevIn_mem_erase hr'
    have h1 := (cycDist_prevIn_le hsp_mem).1
    rw [Finset.mem_erase, Finset.mem_image] at hp'_mem
    obtain ⟨x, hxS, hx_eq⟩ := hp'_mem.2
    have h2 := cycDist_prevIn_le
      (Finset.mem_erase.mpr ⟨fun h ↦ hp'_mem.1 (hx_eq ▸ congrArg (shiftSite s) h), hxS⟩)
    have hle : cycDist b x ≤ cycDist b (prevIn S b) := by
      rw [← cycDist_shiftSite s b x, ← cycDist_shiftSite s b (prevIn S b), hx_eq]
      exact h1
    rw [← hx_eq, h2.2 hle]
  · rw [Finset.not_nonempty_iff_eq_empty] at hr
    have hr' : (S.image (shiftSite s)).erase (shiftSite s b) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun y hy ↦ by
        rw [Finset.mem_erase, Finset.mem_image] at hy
        obtain ⟨x, hxS, rfl⟩ := hy.2
        have hmem : x ∈ S.erase b :=
          Finset.mem_erase.mpr ⟨fun h ↦ hy.1 (congrArg (shiftSite s) h), hxS⟩
        rw [hr] at hmem
        exact Finset.notMem_empty x hmem
    rw [prevIn_of_erase_eq_empty hr, prevIn_of_erase_eq_empty hr']

private lemma nextSite_shiftSite {L : ℕ} (s x : Fin L) :
    nextSite (shiftSite s x) = shiftSite s (nextSite x) := by
  ext
  change ((x.val + s.val) % L + 1) % L = ((x.val + 1) % L + s.val) % L
  rw [Nat.add_mod ((x.val + s.val) % L) 1 L, Nat.mod_mod, ← Nat.add_mod,
    Nat.add_mod ((x.val + 1) % L) s.val L, Nat.mod_mod, ← Nat.add_mod]
  ring_nf

/-- Membership in the occupied sites of a spatially shifted configuration. -/
@[simp]
theorem mem_shiftLiftedTasep_sites_iff {N L : ℕ} (s : Fin L)
    (c : LiftedTasepConfig N L) (x : Fin L) :
    shiftSite s x ∈ (shiftLiftedTasep s c).config.sites ↔ x ∈ c.config.sites :=
  (shiftSite_injective s).mem_finset_image

private lemma shiftLiftedTasep_forwardStep {N L : ℕ} (s : Fin L) (c : LiftedTasepConfig N L) :
    shiftLiftedTasep s (forwardStep c) = forwardStep (shiftLiftedTasep s c) := by
  by_cases hb : nextSite c.active ∈ c.config.sites
  · have hb' : nextSite (shiftLiftedTasep s c).active ∈ (shiftLiftedTasep s c).config.sites := by
      change nextSite (shiftSite s c.active) ∈ (shiftLiftedTasep s c).config.sites
      rw [nextSite_shiftSite, mem_shiftLiftedTasep_sites_iff]
      exact hb
    rw [forwardStep_coe, forwardStepFun_of_mem hb, forwardStep_coe, forwardStepFun_of_mem hb']
    exact LiftedTasepConfig.ext rfl (nextSite_shiftSite s c.active).symm
  · have hb' : nextSite (shiftLiftedTasep s c).active ∉ (shiftLiftedTasep s c).config.sites := by
      change nextSite (shiftSite s c.active) ∉ (shiftLiftedTasep s c).config.sites
      rw [nextSite_shiftSite, mem_shiftLiftedTasep_sites_iff]
      exact hb
    have hfb := forwardStepFun_of_notMem hb
    have hfb' := forwardStepFun_of_notMem hb'
    apply LiftedTasepConfig.ext
    · apply SsepConfig.ext
      change (forwardStepFun c).config.sites.image (shiftSite s) =
        (forwardStepFun (shiftLiftedTasep s c)).config.sites
      rw [hfb.1, hfb'.1]
      change (insert (nextSite c.active) (c.config.sites.erase c.active)).image (shiftSite s) =
        insert (nextSite (shiftSite s c.active))
          ((c.config.sites.image (shiftSite s)).erase (shiftSite s c.active))
      rw [Finset.image_insert, Finset.image_erase (shiftSite_injective s), nextSite_shiftSite]
    · change shiftSite s (forwardStepFun c).active = (forwardStepFun (shiftLiftedTasep s c)).active
      rw [hfb.2, hfb'.2]
      exact (nextSite_shiftSite s c.active).symm

private lemma shiftLiftedTasep_pullbackStep {N L : ℕ} (s : Fin L) (c : LiftedTasepConfig N L) :
    shiftLiftedTasep s (pullbackStep c) = pullbackStep (shiftLiftedTasep s c) := by
  by_cases hb : nextSite c.active ∈ c.config.sites
  · have hb' : nextSite (shiftLiftedTasep s c).active ∈ (shiftLiftedTasep s c).config.sites := by
      change nextSite (shiftSite s c.active) ∈ (shiftLiftedTasep s c).config.sites
      rw [nextSite_shiftSite, mem_shiftLiftedTasep_sites_iff]
      exact hb
    rw [pullbackStep_coe, pullbackStepFun_of_mem hb, pullbackStep_coe,
      pullbackStepFun_of_mem hb']
  · have hb' : nextSite (shiftLiftedTasep s c).active ∉ (shiftLiftedTasep s c).config.sites := by
      change nextSite (shiftSite s c.active) ∉ (shiftLiftedTasep s c).config.sites
      rw [nextSite_shiftSite, mem_shiftLiftedTasep_sites_iff]
      exact hb
    have hpb := pullbackStepFun_of_notMem hb
    have hpb' := pullbackStepFun_of_notMem hb'
    have hsites :
        (insert (nextSite c.active) (c.config.sites.erase c.active)).image (shiftSite s) =
          insert (nextSite (shiftLiftedTasep s c).active)
            ((shiftLiftedTasep s c).config.sites.erase (shiftLiftedTasep s c).active) := by
      change (insert (nextSite c.active) (c.config.sites.erase c.active)).image (shiftSite s) =
        insert (nextSite (shiftSite s c.active))
          ((c.config.sites.image (shiftSite s)).erase (shiftSite s c.active))
      rw [Finset.image_insert, Finset.image_erase (shiftSite_injective s), nextSite_shiftSite]
    apply LiftedTasepConfig.ext
    · apply SsepConfig.ext
      change (pullbackStepFun c).config.sites.image (shiftSite s) =
        (pullbackStepFun (shiftLiftedTasep s c)).config.sites
      rw [hpb.1, hpb'.1]
      exact hsites
    · change shiftSite s (pullbackStepFun c).active =
        (pullbackStepFun (shiftLiftedTasep s c)).active
      rw [hpb.2, hpb'.2, ← hsites]
      change shiftSite s
          (prevIn (insert (nextSite c.active) (c.config.sites.erase c.active))
            (nextSite c.active)) =
        prevIn ((insert (nextSite c.active) (c.config.sites.erase c.active)).image (shiftSite s))
          (nextSite (shiftSite s c.active))
      rw [nextSite_shiftSite]
      exact (prevIn_image_shiftSite s _ _).symm

/-- Spatial shift by `s` does not decrease extended directed distance in `liftedTasepDigraph N L`.
-/
theorem edist_le_shiftLiftedTasep {N L : ℕ} (s : Fin L) (x y : LiftedTasepConfig N L) :
    (liftedTasepDigraph N L).edist x y ≤
      (liftedTasepDigraph N L).edist (shiftLiftedTasep s x) (shiftLiftedTasep s y) := by
  rcases eq_or_ne ((liftedTasepDigraph N L).edist (shiftLiftedTasep s x) (shiftLiftedTasep s y)) ⊤
    with htop | hne
  · rw [htop]
    exact le_top
  · set n : ℕ :=
      ((liftedTasepDigraph N L).edist (shiftLiftedTasep s x) (shiftLiftedTasep s y)).toNat
    have hn : (n : ℕ∞) =
        (liftedTasepDigraph N L).edist (shiftLiftedTasep s x) (shiftLiftedTasep s y) :=
      ENat.natCast_toNat hne
    obtain ⟨p, hp⟩ := Digraph.edist_le_iff_exists_arrowWalk.mp hn.symm.le
    have hwalk : ∀ {z : LiftedTasepConfig N L}
        (q : TauCeti.ArrowWalk (liftedTasepDigraph N L).AdjHom (shiftLiftedTasep s x) z),
        ∃ u : LiftedTasepConfig N L,
          shiftLiftedTasep s u = z ∧ (liftedTasepDigraph N L).edist x u ≤ q.length := by
      intro z q
      induction q with
      | nil => exact ⟨x, rfl, by simp⟩
      | @cons a b _ hab ih =>
        obtain ⟨u, rfl, hu⟩ := ih
        rcases hab.down with hfwd | hpb
        · exact ⟨forwardStep u, (shiftLiftedTasep_forwardStep s u).trans hfwd.symm,
            (liftedTasepDigraph N L).edist_triangle _ _ _ |>.trans
              (add_le_add hu (liftedTasep_edist_forwardStep_le u)) |>.trans_eq (by simp)⟩
        · exact ⟨pullbackStep u, (shiftLiftedTasep_pullbackStep s u).trans hpb.symm,
            (liftedTasepDigraph N L).edist_triangle _ _ _ |>.trans
              (add_le_add hu (liftedTasep_edist_pullbackStep_le u)) |>.trans_eq (by simp)⟩
    obtain ⟨y', hy'_eq, hy'_ed⟩ := hwalk p
    have hinj : Function.Injective (shiftLiftedTasep (N := N) (L := L) s) := fun a b hab ↦ by
      apply LiftedTasepConfig.ext
      · exact SsepConfig.ext (Finset.image_injective (shiftSite_injective s)
          (congrArg (fun c ↦ c.config.sites) hab))
      · exact shiftSite_injective s (congrArg (fun c ↦ c.active) hab)
    obtain rfl : y' = y := hinj hy'_eq
    exact hy'_ed.trans (Nat.cast_le.mpr hp) |>.trans_eq hn

/-! ### 3. Stage 1: Reaching `configB'` from any configuration -/

/-- Largest unoccupied site in `c` when `N < L`. -/
lemma exists_maxEmpty {N L : ℕ} (hNL : N < L) (c : LiftedTasepConfig N L) :
    ∃ e : Fin L, e ∉ c.config.sites ∧ ∀ s : Fin L, e < s → s ∈ c.config.sites := by
  let emptySites : Finset (Fin L) := Finset.univ \ c.config.sites
  have hcard : emptySites.card = L - N := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, c.config.card_eq]
  have hne : emptySites.Nonempty := Finset.card_pos.mp (by omega)
  let e : Fin L := emptySites.max' hne
  refine ⟨e, (Finset.mem_sdiff.mp (Finset.max'_mem emptySites hne)).2, fun s hes ↦ ?_⟩
  by_contra hs
  exact absurd (hes.trans_le (Finset.le_max' emptySites s
    (Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, hs⟩))) (lt_irrefl _)

private lemma exists_active_lt_empty {N L : ℕ} (hNL : N < L) (x : LiftedTasepConfig N L) :
    ∃ x₁ : LiftedTasepConfig N L,
      (liftedTasepDigraph N L).edist x x₁ ≤ L ∧
      ∃ e₁ : Fin L, e₁ ∉ x₁.config.sites ∧ x₁.active < e₁ ∧
        ∀ s : Fin L, e₁ < s → s ∈ x₁.config.sites := by
  obtain ⟨e, he_not, he_gt⟩ := exists_maxEmpty hNL x
  by_cases hlt : x.active < e
  · exact ⟨x, by simp, e, he_not, hlt, he_gt⟩
  · have hne : x.active ≠ e := fun h ↦ he_not (h ▸ x.active_mem)
    have hgt' : e.val < x.active.val :=
      lt_of_le_of_ne (le_of_not_gt hlt) (Fin.val_ne_of_ne hne.symm)
    have hxLt := x.active.isLt
    let k₁ : ℕ := L - x.active.val
    let c' : LiftedTasepConfig N L := forwardStep^[k₁ - 1] x
    have hit : c'.config = x.config ∧ c'.active = ⟨x.active.val + (k₁ - 1), by omega⟩ :=
      forwardStep_iterate_blocked x (k₁ - 1) (by omega) (fun j hj ↦
        he_gt ⟨x.active.val + j + 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)))
    let x₁ : LiftedTasepConfig N L := forwardStep c'
    have hx₁_eq : x₁ = forwardStep^[k₁] x := by
      have hk1 : k₁ = (k₁ - 1) + 1 := by omega
      rw [hk1, Function.iterate_succ_apply']
    have hed : (liftedTasepDigraph N L).edist x x₁ ≤ L :=
      hx₁_eq ▸ (liftedTasep_edist_forwardStep_iterate_le x k₁).trans (Nat.cast_le.mpr (by omega))
    have hc'_act : c'.active = ⟨L - 1, by omega⟩ := by
      rw [hit.2]
      ext
      dsimp
      omega
    have hnext : nextSite c'.active = ⟨0, by omega⟩ := by
      rw [hc'_act]
      ext
      have heq : (L - 1) + 1 = L := by omega
      change ((L - 1) + 1) % L = 0
      rw [heq, Nat.mod_self]
    by_cases h0 : (⟨0, by omega⟩ : Fin L) ∈ c'.config.sites
    · have h0' : nextSite c'.active ∈ c'.config.sites := hnext ▸ h0
      have hx₁_fun : x₁ = ⟨c'.config, nextSite c'.active, h0'⟩ :=
        (forwardStep_coe c').trans (forwardStepFun_of_mem h0')
      have he0' : 0 ≠ e.val :=
        fun h ↦ he_not (hit.1 ▸ (Fin.ext h : (⟨0, by omega⟩ : Fin L) = e) ▸ h0)
      refine ⟨x₁, hed, e, hx₁_fun ▸ hit.1 ▸ he_not, ?_,
        fun s hes ↦ hx₁_fun ▸ hit.1 ▸ he_gt s hes⟩
      rw [hx₁_fun]
      change nextSite c'.active < e
      rw [hnext]
      exact Fin.mk_lt_mk.mpr (by omega)
    · have hfb := forwardStepFun_of_notMem (fun h ↦ h0 (hnext ▸ h))
      let e₁ : Fin L := ⟨L - 1, by omega⟩
      refine ⟨x₁, hed, e₁, ?_, ?_, fun s hes ↦ by
        have := s.isLt
        have : L - 1 < s.val := hes
        omega⟩
      · change e₁ ∉ (forwardStepFun c').config.sites
        rw [hfb.1, hnext, hc'_act, Finset.mem_insert]
        push Not
        refine ⟨fun heq ↦ ?_, Finset.notMem_erase _ _⟩
        have hval := Fin.ext_iff.mp heq
        dsimp [e₁] at hval
        omega
      · change (forwardStepFun c').active < e₁
        rw [hfb.2, hnext]
        exact Fin.mk_lt_mk.mpr (by omega)

private def SuffixReady {N L : ℕ} (hNL : N < L) (c : LiftedTasepConfig N L) (m : ℕ) : Prop :=
  1 ≤ m ∧ m ≤ N ∧
    (∀ s : Fin L, L - (N - m) ≤ s.val → s ∈ c.config.sites) ∧
    (⟨L - (N - m) - 1, by omega⟩ : Fin L) ∉ c.config.sites ∧
    c.active.val < L - (N - m) - 1 ∧
    (∀ s : Fin L, c.active.val < s.val → s.val ≤ L - (N - m) - 1 → s ∉ c.config.sites)

private lemma exists_suffixReady_of_active_lt {N L : ℕ} (hNL : N < L)
    (x₁ : LiftedTasepConfig N L) (e₁ : Fin L)
    (he₁_not : e₁ ∉ x₁.config.sites) (hact_lt : x₁.active < e₁)
    (he₁_gt : ∀ s : Fin L, e₁ < s → s ∈ x₁.config.sites) :
    ∃ x₂ : LiftedTasepConfig N L,
      (liftedTasepDigraph N L).edist x₁ x₂ ≤ L ∧
      ∃ m : ℕ, SuffixReady hNL x₂ m := by
  let below : Finset (Fin L) := x₁.config.sites.filter (· < e₁)
  have hbelow_ne : below.Nonempty := ⟨x₁.active, Finset.mem_filter.mpr ⟨x₁.active_mem, hact_lt⟩⟩
  let p : Fin L := below.max' hbelow_ne
  have hp_mem : p ∈ x₁.config.sites := (Finset.mem_filter.mp (Finset.max'_mem below hbelow_ne)).1
  have hp_lt' : p.val < e₁.val := (Finset.mem_filter.mp (Finset.max'_mem below hbelow_ne)).2
  have he₁_Lt := e₁.isLt
  have hact_le_p' : x₁.active.val ≤ p.val :=
    Finset.le_max' below x₁.active (Finset.mem_filter.mpr ⟨x₁.active_mem, hact_lt⟩)
  let k₂ : ℕ := p.val - x₁.active.val
  have hinv : ∀ (j : ℕ) (hj : j ≤ k₂),
      (forwardStep^[j] x₁).active = ⟨x₁.active.val + j, by omega⟩ ∧
      (∀ s : Fin L, p.val < s.val → s.val ≤ e₁.val → s ∉ (forwardStep^[j] x₁).config.sites) ∧
      (∀ s : Fin L, e₁.val < s.val → s ∈ (forwardStep^[j] x₁).config.sites) ∧
      p ∈ (forwardStep^[j] x₁).config.sites := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨Fin.ext rfl, fun s hps hse₁ hs ↦ ?_, fun s hes ↦ he₁_gt s hes, hp_mem⟩
      rcases lt_or_eq_of_le hse₁ with hse₁' | hse₁'
      · have hs_le : s.val ≤ p.val :=
          Finset.le_max' below s (Finset.mem_filter.mpr ⟨hs, hse₁'⟩)
        omega
      · exact he₁_not (Fin.ext hse₁' ▸ hs)
    | succ j ih =>
      intro hj
      obtain ⟨ha, hmid, hhi, hpm⟩ := ih (by omega)
      have hj_lt : x₁.active.val + j + 1 < L := by dsimp [k₂] at hj; omega
      have hnext : nextSite (forwardStep^[j] x₁).active = ⟨x₁.active.val + j + 1, hj_lt⟩ := by
        rw [ha]
        exact nextSite_eq_succ ⟨x₁.active.val + j, by omega⟩ hj_lt
      by_cases hb : nextSite (forwardStep^[j] x₁).active ∈ (forwardStep^[j] x₁).config.sites
      · rw [Function.iterate_succ_apply', forwardStep_coe, forwardStepFun_of_mem hb]
        exact ⟨hnext, hmid, hhi, hpm⟩
      · have hfb := forwardStepFun_of_notMem hb
        rw [Function.iterate_succ_apply', forwardStep_coe]
        refine ⟨?_, fun s hps hse₁ hs ↦ ?_, fun s hes ↦ ?_, ?_⟩
        · rw [hfb.2, hnext]
          ext
          dsimp
          omega
        · rw [hfb.1, hnext, Finset.mem_insert] at hs
          rcases hs with heq | hs
          · have := Fin.ext_iff.mp heq
            dsimp [k₂] at hj this
            omega
          · exact hmid s hps hse₁ (Finset.erase_subset _ _ hs)
        · rw [hfb.1]
          refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun heq ↦ ?_, hhi s hes⟩)
          rw [ha] at heq
          have := Fin.ext_iff.mp heq
          dsimp [k₂] at hj this
          omega
        · rw [hfb.1, hnext, Finset.mem_insert]
          by_cases hpb : p = ⟨x₁.active.val + j + 1, hj_lt⟩
          · exact Or.inl hpb
          · refine Or.inr (Finset.mem_erase.mpr ⟨fun heq ↦ ?_, hpm⟩)
            rw [ha] at heq
            have := Fin.ext_iff.mp heq
            dsimp [k₂] at hj this
            omega
  obtain ⟨hx₂_act, hx₂_mid, hx₂_hi, hx₂_p⟩ := hinv k₂ le_rfl
  let x₂ : LiftedTasepConfig N L := forwardStep^[k₂] x₁
  have hx₂_act' : x₂.active = p := by
    rw [hx₂_act]
    ext
    dsimp [k₂]
    omega
  let hiSet : Finset (Fin L) :=
    Finset.univ.filter (fun s : Fin L ↦ e₁.val + 1 ≤ s.val ∧ s.val < L)
  have hhi_sub : insert p hiSet ⊆ x₂.config.sites := fun s hs ↦ by
    rw [Finset.mem_insert, Finset.mem_filter] at hs
    rcases hs with rfl | ⟨_, hes, _⟩
    · exact hx₂_p
    · exact hx₂_hi s (by omega)
  have hcard_le : (L - (e₁.val + 1)) + 1 ≤ N := by
    have h1 := Finset.card_le_card hhi_sub
    rw [Finset.card_insert_of_notMem (by rw [Finset.mem_filter]; omega),
      card_filter_Ico_fin _ L le_rfl, x₂.config.card_eq] at h1
    exact h1
  let m : ℕ := N - (L - 1 - e₁.val)
  have hm1 : 1 ≤ m := by omega
  have hmN : m ≤ N := Nat.sub_le N _
  have hm_sub_eq : L - (N - m) - 1 = e₁.val := by omega
  refine ⟨x₂, (liftedTasep_edist_forwardStep_iterate_le x₁ k₂).trans (Nat.cast_le.mpr (by omega)),
    m, hm1, hmN, fun s hs ↦ hx₂_hi s (by omega), ?_, ?_, ?_⟩
  · exact (Fin.ext hm_sub_eq : (⟨L - (N - m) - 1, by omega⟩ : Fin L) = e₁) ▸
      fun hmem ↦ hx₂_mid e₁ hp_lt' le_rfl hmem
  · rw [hx₂_act', hm_sub_eq]
    exact hp_lt'
  · intro s hact hs
    rw [hx₂_act'] at hact
    rw [hm_sub_eq] at hs
    exact hx₂_mid s hact hs

private lemma suffixReady_gap_le {N L m : ℕ} (hNL : N < L) {c : LiftedTasepConfig N L}
    (hc : SuffixReady hNL c m) :
    (L - (N - m) - 1) - c.active.val ≤ L - N ∧
      (c.config.sites.filter (fun s : Fin L ↦ s.val ≤ c.active.val)).card = m := by
  rcases hc with ⟨hm1, hmN, hhi, he_not, hact_lt, hmid⟩
  let S_hi : Finset (Fin L) := c.config.sites.filter (fun s : Fin L ↦ L - (N - m) ≤ s.val)
  let S_lo : Finset (Fin L) := c.config.sites.filter (fun s : Fin L ↦ s.val ≤ c.active.val)
  have hS_hi_eq :
      S_hi = Finset.univ.filter (fun s : Fin L ↦ L - (N - m) ≤ s.val ∧ s.val < L) := by
    ext s
    simp only [S_hi, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ ⟨h.2, s.isLt⟩, fun h ↦ ⟨hhi s h.1, h.1⟩⟩
  have hS_hi_card : S_hi.card = N - m := by
    rw [hS_hi_eq, card_filter_Ico_fin _ L le_rfl]
    omega
  have hdisj : Disjoint S_lo S_hi := Finset.disjoint_left.mpr fun s hs1 hs2 ↦ by
    rw [Finset.mem_filter] at hs1 hs2
    omega
  have hunion : S_lo ∪ S_hi = c.config.sites := by
    ext s
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    refine ⟨by rintro (h | h) <;> exact h.1, fun hs ↦ ?_⟩
    by_cases hle : s.val ≤ c.active.val
    · exact Or.inl ⟨hs, hle⟩
    · by_cases hle2 : s.val ≤ L - (N - m) - 1
      · exact False.elim (hmid s (by omega) hle2 hs)
      · exact Or.inr ⟨hs, by omega⟩
  have hS_lo_card : S_lo.card = m := by
    have h1 : (S_lo ∪ S_hi).card = N := hunion ▸ c.config.card_eq
    rw [Finset.card_union_of_disjoint hdisj, hS_hi_card] at h1
    omega
  have hm_le : m ≤ c.active.val + 1 := by
    have hactLt := c.active.isLt
    have h1 := Finset.card_le_card (fun s hs ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ s, by have := (Finset.mem_filter.mp hs).2; omega⟩ :
      S_lo ⊆ Finset.univ.filter (fun s : Fin L ↦ s.val < c.active.val + 1))
    rw [hS_lo_card, card_filter_lt_fin (c.active.val + 1) (by omega)] at h1
    exact h1
  exact ⟨by omega, hS_lo_card⟩

private lemma edist_configB'_of_suffixReady {N L : ℕ} (hN : 0 < N) (hNL : N < L) (m : ℕ) :
    ∀ c : LiftedTasepConfig N L, SuffixReady hNL c m →
      (liftedTasepDigraph N L).edist c (configB' N L hN hNL.le) ≤
        ((m * (L - N) + (N - 1) : ℕ) : ℕ∞) := by
  induction m with
  | zero =>
    intro c hc
    rcases hc with ⟨hm1, _⟩
    exact False.elim (by omega)
  | succ k ih =>
    intro c hc
    obtain ⟨hgap, hlo_card⟩ := suffixReady_gap_le hNL hc
    rcases hc with ⟨hm1, hmN, hhi, he_not, hact_lt, hmid⟩
    rcases eq_or_ne k 0 with rfl | hk0
    · let g : ℕ := (L - N) - c.active.val
      have hactLt := c.active.isLt
      have hk1 : c.active.val + g < L := by dsimp [g]; omega
      have hit₁ := forwardStep_iterate_unblocked c g hk1 (fun j hj1 hjk ↦
        hmid ⟨c.active.val + j, by omega⟩ (by dsimp; omega) (by dsimp [g] at *; omega))
      let c₁ : LiftedTasepConfig N L := forwardStep^[g] c
      have hc₁_sites : c₁.config.sites = (ssepRightPacked N L hNL.le).sites := by
        rw [hit₁.1]
        ext s
        have hs1 : (s = ⟨c.active.val + g, hk1⟩) ↔ s.val = L - N := by
          rw [Fin.ext_iff]
          dsimp [g]
          omega
        have hs2 : (s = c.active) ↔ s.val = c.active.val := Fin.ext_iff
        rw [Finset.mem_insert, Finset.mem_erase, ne_eq, mem_ssepRightPacked_iff, hs1, hs2]
        constructor
        · rintro (h | ⟨hne, hs⟩)
          · omega
          · by_cases hle : L - N ≤ s.val
            · exact hle
            · exfalso
              by_cases hgt : c.active.val < s.val
              · exact hmid s hgt (by omega) hs
              · have hsub : insert s ({c.active} : Finset (Fin L)) ⊆
                    c.config.sites.filter (fun u : Fin L ↦ u.val ≤ c.active.val) := fun u hu ↦ by
                  rw [Finset.mem_insert, Finset.mem_singleton] at hu
                  rcases hu with rfl | rfl
                  · exact Finset.mem_filter.mpr ⟨hs, by omega⟩
                  · exact Finset.mem_filter.mpr ⟨c.active_mem, le_rfl⟩
                have hcard2 := Finset.card_le_card hsub
                rw [Finset.card_insert_of_notMem
                  (Finset.notMem_singleton.mpr (fun h ↦ hne (congrArg Fin.val h))),
                  Finset.card_singleton, hlo_card] at hcard2
                omega
        · intro hle
          rcases eq_or_lt_of_le hle with heq | hlt
          · exact Or.inl heq.symm
          · exact Or.inr ⟨by omega, hhi s (by omega)⟩
      have hk2 : c₁.active.val + (N - 1) < L := by rw [hit₁.2]; dsimp [g]; omega
      have hit₂ := forwardStep_iterate_blocked c₁ (N - 1) hk2 (fun j hj ↦ by
        rw [hc₁_sites, mem_ssepRightPacked_iff]
        change L - N ≤ c₁.active.val + j + 1
        rw [hit₁.2]
        dsimp [g]
        omega)
      have hc₂_eq : forwardStep^[N - 1] c₁ = configB' N L hN hNL.le := by
        apply LiftedTasepConfig.ext
        · exact SsepConfig.ext (hit₂.1 ▸ hc₁_sites)
        · rw [hit₂.2]
          ext
          change c₁.active.val + (N - 1) = L - 1
          rw [hit₁.2]
          dsimp [g]
          omega
      calc (liftedTasepDigraph N L).edist c (configB' N L hN hNL.le)
          = (liftedTasepDigraph N L).edist c (forwardStep^[N - 1] c₁) := by rw [hc₂_eq]
        _ ≤ (liftedTasepDigraph N L).edist c c₁ +
              (liftedTasepDigraph N L).edist c₁ (forwardStep^[N - 1] c₁) :=
            (liftedTasepDigraph N L).edist_triangle _ _ _
        _ ≤ ((g : ℕ) : ℕ∞) + ((N - 1 : ℕ) : ℕ∞) :=
            add_le_add (liftedTasep_edist_forwardStep_iterate_le c g)
              (liftedTasep_edist_forwardStep_iterate_le c₁ (N - 1))
        _ ≤ (((0 + 1) * (L - N) + (N - 1) : ℕ) : ℕ∞) := by norm_cast; omega
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      let e : Fin L := ⟨L - (N - (k + 1)) - 1, by omega⟩
      have he_val : e.val = L - N + k := by dsimp [e]; omega
      have hact_lt_e : c.active.val < e.val := hact_lt
      let g : ℕ := e.val - c.active.val
      have hactLt := c.active.isLt
      have hk_lt : c.active.val + (g - 1) < L := by dsimp [g]; omega
      have hit := forwardStep_iterate_unblocked c (g - 1) hk_lt (fun j hj1 hjk ↦
        hmid ⟨c.active.val + j, by omega⟩ (by dsimp; omega) (by dsimp [g] at *; omega))
      let c₁ : LiftedTasepConfig N L := forwardStep^[g - 1] c
      have hnext : nextSite c₁.active = e := by
        rw [hit.2, nextSite_eq_succ _ (by dsimp [g]; omega)]
        ext
        dsimp [g]
        omega
      have hnotMem : nextSite c₁.active ∉ c₁.config.sites := by
        rw [hnext, hit.1, Finset.mem_insert]
        push Not
        exact ⟨fun heq ↦ by have := Fin.ext_iff.mp heq; dsimp [g] at this; omega,
          fun h ↦ he_not (Finset.erase_subset _ _ h)⟩
      have hpb := pullbackStepFun_of_notMem hnotMem
      let c₂ : LiftedTasepConfig N L := pullbackStep c₁
      have hc₂_sites : c₂.config.sites = insert e (c.config.sites.erase c.active) := by
        dsimp only [c₂]
        rw [pullbackStep_coe, hpb.1, hnext, hit.1]
        congr 1
        refine erase_insert_erase_eq c.active_mem hit.2.symm ?_
        rw [hit.2]
        rcases eq_or_ne (g - 1) 0 with hg0 | hg0
        · left
          ext
          dsimp
          omega
        · right
          exact hmid ⟨c.active.val + (g - 1), hk_lt⟩ (by dsimp; omega) (by dsimp [g]; omega)
      let S_lo : Finset (Fin L) := c.config.sites.filter (fun s : Fin L ↦ s.val ≤ c.active.val)
      have hlo_mem : c.active ∈ S_lo := Finset.mem_filter.mpr ⟨c.active_mem, le_rfl⟩
      have hlo_er_card : (S_lo.erase c.active).card = k := by
        rw [Finset.card_erase_of_mem hlo_mem, hlo_card]
        omega
      have hlo_er_ne : (S_lo.erase c.active).Nonempty := Finset.card_pos.mp (by omega)
      have hm_mem := Finset.max'_mem _ hlo_er_ne
      rw [Finset.mem_erase, Finset.mem_filter] at hm_mem
      have hm_le : ((S_lo.erase c.active).max' hlo_er_ne).val ≤ c.active.val := hm_mem.2.2
      have hm_ne : ((S_lo.erase c.active).max' hlo_er_ne).val ≠ c.active.val :=
        fun h ↦ hm_mem.1 (Fin.ext h)
      have hc₂_act_eq : c₂.active = (S_lo.erase c.active).max' hlo_er_ne := by
        dsimp only [c₂]
        rw [pullbackStep_coe, hpb.2]
        have hset : insert (nextSite c₁.active) (c₁.config.sites.erase c₁.active) =
            c₂.config.sites := by
          rw [← hpb.1, ← pullbackStep_coe]
        rw [hset, hnext]
        have hmax_lt : ((S_lo.erase c.active).max' hlo_er_ne).val < e.val := by omega
        have hp_lt : (S_lo.erase c.active).max' hlo_er_ne < e := Fin.mk_lt_mk.mpr hmax_lt
        have hp_mem : (S_lo.erase c.active).max' hlo_er_ne ∈ c₂.config.sites.erase e :=
          Finset.mem_erase.mpr ⟨hp_lt.ne, hc₂_sites ▸ Finset.mem_insert_of_mem
            (Finset.mem_erase.mpr ⟨hm_mem.1, hm_mem.2.1⟩)⟩
        refine prevIn_eq_max'_below c₂.config.sites e _ hp_mem hp_lt fun s hs hse ↦ ?_
        rw [Finset.mem_erase, hc₂_sites, Finset.mem_insert, Finset.mem_erase] at hs
        rcases hs.2 with rfl | ⟨hsact, hsc⟩
        · exact False.elim (hs.1 rfl)
        · refine Finset.le_max' _ s
            (Finset.mem_erase.mpr ⟨hsact, Finset.mem_filter.mpr ⟨hsc, ?_⟩⟩)
          by_contra hgt
          have hse' : s.val < e.val := hse
          exact hmid s (by omega) (by omega) hsc
      have hc₂_act_lt : c₂.active.val < c.active.val := by rw [hc₂_act_eq]; omega
      have hk_sub : (⟨L - (N - k) - 1, by omega⟩ : Fin L).val = e.val - 1 := by dsimp; omega
      have hready₂ : SuffixReady hNL c₂ k := by
        refine ⟨hk1, by omega, fun s hs ↦ ?_, fun hmem ↦ ?_, by omega, fun s hact hs ↦ ?_⟩
        · rw [hc₂_sites, Finset.mem_insert]
          rcases eq_or_lt_of_le (by omega : e.val ≤ s.val) with heq | hlt
          · exact Or.inl (Fin.ext heq.symm)
          · exact Or.inr (Finset.mem_erase.mpr
              ⟨by intro h; rw [h] at hlt; omega, hhi s (by omega)⟩)
        · rw [hc₂_sites, Finset.mem_insert, Finset.mem_erase] at hmem
          rcases hmem with heq | ⟨hne, hs⟩
          · have := Fin.ext_iff.mp heq
            omega
          · by_cases hle2 : (⟨L - (N - k) - 1, by omega⟩ : Fin L).val ≤ c.active.val
            · have hle_act : (⟨L - (N - k) - 1, by omega⟩ : Fin L) ≤ c₂.active :=
                hc₂_act_eq ▸ Finset.le_max' _ _
                  (Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨hs, hle2⟩⟩)
              have hle_act' :
                  (⟨L - (N - k) - 1, by omega⟩ : Fin L).val ≤ c₂.active.val := hle_act
              omega
            · exact hmid ⟨L - (N - k) - 1, by omega⟩ (by omega) (by omega) hs
        · rw [hc₂_sites, Finset.mem_insert, Finset.mem_erase]
          push Not
          refine ⟨fun h ↦ by rw [h] at hs; omega, fun hne hsc ↦ ?_⟩
          by_cases hs_le : s.val ≤ c.active.val
          · have hle_act : s ≤ c₂.active := hc₂_act_eq ▸ Finset.le_max' _ _
              (Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨hsc, hs_le⟩⟩)
            have hle_act' : s.val ≤ c₂.active.val := hle_act
            omega
          · exact hmid s (by omega) (by omega) hsc
      have hed_step : (liftedTasepDigraph N L).edist c c₂ ≤ ((L - N : ℕ) : ℕ∞) :=
        (liftedTasepDigraph N L).edist_triangle _ c₁ _ |>.trans
          (add_le_add (liftedTasep_edist_forwardStep_iterate_le c (g - 1))
            (liftedTasep_edist_pullbackStep_le c₁)) |>.trans
          (Nat.cast_le.mpr (by dsimp [g, e]; omega))
      calc (liftedTasepDigraph N L).edist c (configB' N L hN hNL.le)
          ≤ (liftedTasepDigraph N L).edist c c₂ +
              (liftedTasepDigraph N L).edist c₂ (configB' N L hN hNL.le) :=
            (liftedTasepDigraph N L).edist_triangle _ _ _
        _ ≤ ((L - N : ℕ) : ℕ∞) + ((k * (L - N) + (N - 1) : ℕ) : ℕ∞) :=
            add_le_add hed_step (ih c₂ hready₂)
        _ = (((k + 1) * (L - N) + (N - 1) : ℕ) : ℕ∞) := by norm_cast; ring

/-- Stage 1: every lifted TASEP configuration reaches the right-packed configuration with active
last site in at most `N * (L - N) + 3 * L` steps. -/
theorem edist_to_configB'_le {N L : ℕ} (hN : 0 < N) (hNL : N < L)
    (x : LiftedTasepConfig N L) :
    (liftedTasepDigraph N L).edist x (configB' N L hN hNL.le) ≤ N * (L - N) + 3 * L := by
  obtain ⟨x₁, hed₁, e₁, he₁_not, hact_lt, he₁_gt⟩ := exists_active_lt_empty hNL x
  obtain ⟨x₂, hed₂, m, hready⟩ :=
    exists_suffixReady_of_active_lt hNL x₁ e₁ he₁_not hact_lt he₁_gt
  have hmN : m ≤ N := hready.2.1
  have hle3 : ((m * (L - N) + (N - 1) : ℕ) : ℕ∞) ≤ ((N * (L - N) + L : ℕ) : ℕ∞) := by
    norm_cast
    have := Nat.mul_le_mul_right (L - N) hmN
    omega
  calc (liftedTasepDigraph N L).edist x (configB' N L hN hNL.le)
      ≤ (liftedTasepDigraph N L).edist x x₁ +
          ((liftedTasepDigraph N L).edist x₁ x₂ +
            (liftedTasepDigraph N L).edist x₂ (configB' N L hN hNL.le)) :=
        (liftedTasepDigraph N L).edist_triangle _ _ _ |>.trans
          (add_le_add_right ((liftedTasepDigraph N L).edist_triangle _ _ _) _)
    _ ≤ (L : ℕ∞) + ((L : ℕ∞) + ((N * (L - N) + L : ℕ) : ℕ∞)) :=
        add_le_add hed₁
          (add_le_add hed₂ ((edist_configB'_of_suffixReady hN hNL m x₂ hready).trans hle3))
    _ = ((N * (L - N) + 3 * L : ℕ) : ℕ∞) := by norm_cast; omega
    _ = N * (L - N) + 3 * L := by
        rw [ENat.natCast_add, ENat.natCast_mul, ENat.natCast_sub, ENat.natCast_mul]
        rfl

/-! ### 4. Stage 2: Reaching `configA` and its one-site shift from `configB'` -/

private def stage2Sites (N L m : ℕ) : Finset (Fin L) :=
  Finset.univ.filter fun s : Fin L ↦
    (m ≤ s.val ∧ s.val < min N (L - N)) ∨
      (L - N ≤ s.val ∧ s.val < L - min N (L - N) + m)

private lemma mem_stage2Sites_iff {N L m : ℕ} (s : Fin L) :
    s ∈ stage2Sites N L m ↔
      (m ≤ s.val ∧ s.val < min N (L - N)) ∨
        (L - N ≤ s.val ∧ s.val < L - min N (L - N) + m) := by
  simp [stage2Sites]

private lemma card_stage2Sites {N L m : ℕ} (hm : m ≤ min N (L - N)) (hNL : N < L) :
    (stage2Sites N L m).card = N := by
  let M : ℕ := min N (L - N)
  let S₁ : Finset (Fin L) := Finset.univ.filter fun s : Fin L ↦ m ≤ s.val ∧ s.val < M
  let S₂ : Finset (Fin L) :=
    Finset.univ.filter fun s : Fin L ↦ L - N ≤ s.val ∧ s.val < L - M + m
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun s hs1 hs2 ↦ by
    rw [Finset.mem_filter] at hs1 hs2
    omega
  have hunion : stage2Sites N L m = S₁ ∪ S₂ := by
    ext s
    rw [Finset.mem_union, mem_stage2Sites_iff, Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    rfl
  rw [hunion, Finset.card_union_of_disjoint hdisj,
    card_filter_Ico_fin m M (by omega), card_filter_Ico_fin (L - N) (L - M + m) (by omega)]
  omega

private def stage2Config (N L m : ℕ) (hm1 : 1 ≤ m) (hmM : m ≤ min N (L - N))
    (hNL : N < L) : LiftedTasepConfig N L where
  config := ⟨stage2Sites N L m, card_stage2Sites hmM hNL⟩
  active := ⟨L - min N (L - N) + m - 1, by omega⟩
  active_mem := (mem_stage2Sites_iff _).mpr (Or.inr (by dsimp; omega))

private lemma prevIn_stage2Sites {N L m : ℕ} (hm1 : 1 ≤ m) (hmM : m + 1 ≤ min N (L - N))
    (hNL : N < L) :
    prevIn (stage2Sites N L m) ⟨m, by omega⟩ = ⟨L - min N (L - N) + m - 1, by omega⟩ := by
  let b : Fin L := ⟨m, by omega⟩
  let p : Fin L := ⟨L - min N (L - N) + m - 1, by omega⟩
  have hMLN : min N (L - N) ≤ L - N := min_le_right N (L - N)
  have hp_lt : b < p := by
    rw [Fin.lt_def]
    dsimp [b, p]
    omega
  refine prevIn_eq_max'_above (stage2Sites N L m) b p
    (Finset.mem_erase.mpr ⟨hp_lt.ne', (mem_stage2Sites_iff p).mpr (Or.inr (by dsimp [p]; omega))⟩)
    (fun s hs hsb ↦ by
      rw [Finset.mem_erase, mem_stage2Sites_iff] at hs
      have hsb' : s.val < m := hsb
      omega)
    (fun s hs ↦ by
      rw [Finset.mem_erase, mem_stage2Sites_iff] at hs
      rw [Fin.le_def]
      dsimp [p]
      omega)

private lemma edist_stage2Config_step {N L m : ℕ} (hm1 : 1 ≤ m)
    (hmM : m + 1 ≤ min N (L - N)) (hNL : N < L) :
    (liftedTasepDigraph N L).edist
      (stage2Config N L (m + 1) (by omega) hmM hNL)
      (stage2Config N L m hm1 (by omega) hNL) ≤ ((min N (L - N) : ℕ) : ℕ∞) := by
  let M : ℕ := min N (L - N)
  have hm1' : 1 ≤ m := hm1
  have hMN : M ≤ N := min_le_left N (L - N)
  have hMLN : M ≤ L - N := min_le_right N (L - N)
  have hM1 : 1 ≤ M := by omega
  have hML : M ≤ L := le_trans hMLN (Nat.sub_le L N)
  have heq_act : L - M + m + (M - 1) = (m - 1) + L := by omega
  let c := stage2Config N L (m + 1) (by omega) hmM hNL
  have hL : 0 < L := by omega
  have hact : c.active.val = L - M + m := rfl
  have hit := forwardStep_iterate_unblocked_mod hL c (M - 1) (by omega) (fun j hj1 hjk ↦ by
    change siteOfNat hL (c.active.val + j) ∉ stage2Sites N L (m + 1)
    rw [mem_stage2Sites_iff, hact]
    change ¬ ((m + 1 ≤ (L - M + m + j) % L ∧ (L - M + m + j) % L < M) ∨
      (L - N ≤ (L - M + m + j) % L ∧ (L - M + m + j) % L < L - M + (m + 1)))
    rcases lt_or_ge (L - M + m + j) L with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt]
      omega
    · rw [show L - M + m + j = (m + j - M) + L by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
      omega)
  let c₁ := forwardStep^[M - 1] c
  have hc₁_act : c₁.active = ⟨m - 1, by omega⟩ := by
    rw [hit.2]
    ext
    change (c.active.val + (M - 1)) % L = m - 1
    rw [hact, heq_act, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hnext : nextSite c₁.active = ⟨m, by omega⟩ := by
    rw [hc₁_act]
    ext
    change ((m - 1) + 1) % L = m
    rw [Nat.sub_add_cancel hm1', Nat.mod_eq_of_lt (by omega)]
  have hnotMem : nextSite c₁.active ∉ c₁.config.sites := by
    rw [hit.1, Finset.mem_insert]
    push Not
    refine ⟨fun heq ↦ ?_, fun hmem ↦ ?_⟩
    · have hval := congrArg Fin.val (heq.trans (hit.2.symm.trans hc₁_act))
      rw [hnext] at hval
      dsimp at hval
      omega
    · have hsub : nextSite c₁.active ∈ stage2Sites N L (m + 1) := Finset.erase_subset _ _ hmem
      rw [hnext, mem_stage2Sites_iff] at hsub
      dsimp at hsub
      omega
  have hpb := pullbackStepFun_of_notMem hnotMem
  have hsites_eq : (pullbackStep c₁).config.sites = stage2Sites N L m := by
    rw [pullbackStep_coe, hpb.1, hnext, hit.1]
    rw [erase_insert_erase_eq c.active_mem hit.2.symm ?_]
    · ext s
      have hcs : s ∈ c.config.sites ↔ s ∈ stage2Sites N L (m + 1) := Iff.rfl
      have hc_act : c.active = ⟨L - M + m, by omega⟩ := rfl
      have hs1 : (s = ⟨m, by omega⟩) ↔ s.val = m := Fin.ext_iff
      have hs2 : (s = ⟨L - M + m, by omega⟩) ↔ s.val = L - M + m := Fin.ext_iff
      rw [Finset.mem_insert, Finset.mem_erase, ne_eq, hc_act, hcs, mem_stage2Sites_iff,
        mem_stage2Sites_iff, hs1, hs2]
      omega
    · change c₁.active = c.active ∨ c₁.active ∉ c.config.sites
      rcases eq_or_ne (M - 1) 0 with hM0 | hM0
      · left
        rw [hc₁_act]
        ext
        change m - 1 = L - M + m
        omega
      · right
        rw [hc₁_act]
        change (⟨m - 1, by omega⟩ : Fin L) ∉ stage2Sites N L (m + 1)
        rw [mem_stage2Sites_iff]
        dsimp
        omega
  have hpb_eq : pullbackStep c₁ = stage2Config N L m hm1 (by omega) hNL := by
    apply LiftedTasepConfig.ext
    · exact SsepConfig.ext hsites_eq
    · rw [pullbackStep_coe]
      change (pullbackStepFun c₁).active = ⟨L - M + m - 1, _⟩
      rw [hpb.2]
      have h1 : insert (nextSite c₁.active) (c₁.config.sites.erase c₁.active) =
          stage2Sites N L m := by
        rw [← hpb.1, ← pullbackStep_coe]
        exact hsites_eq
      rw [h1, hnext]
      exact prevIn_stage2Sites hm1 hmM hNL
  calc (liftedTasepDigraph N L).edist c (stage2Config N L m hm1 (by omega) hNL)
      = (liftedTasepDigraph N L).edist c (pullbackStep c₁) := by rw [hpb_eq]
    _ ≤ (liftedTasepDigraph N L).edist c c₁ +
          (liftedTasepDigraph N L).edist c₁ (pullbackStep c₁) :=
        (liftedTasepDigraph N L).edist_triangle _ _ _
    _ ≤ ((M - 1 : ℕ) : ℕ∞) + ((1 : ℕ) : ℕ∞) :=
        add_le_add (liftedTasep_edist_forwardStep_iterate_le c (M - 1))
          (liftedTasep_edist_pullbackStep_le c₁)
    _ = ((M : ℕ) : ℕ∞) := by norm_cast; omega

private lemma edist_stage2Config_chain {N L : ℕ} (hN : 0 < N) (hNL : N < L) (r : ℕ)
    (hr : r ≤ min N (L - N) - 1) :
    (liftedTasepDigraph N L).edist
      (stage2Config N L (min N (L - N)) (by omega) le_rfl hNL)
      (stage2Config N L (min N (L - N) - r) (by omega) (by omega) hNL) ≤
        ((r * min N (L - N) : ℕ) : ℕ∞) := by
  induction r with
  | zero => simp
  | succ r ih =>
    let M : ℕ := min N (L - N)
    have hstep := edist_stage2Config_step (N := N) (L := L) (m := M - (r + 1))
      (by omega) (by omega) hNL
    have hrew : M - (r + 1) + 1 = M - r := by omega
    have hmid_eq :
        stage2Config N L (M - (r + 1) + 1) (by omega) (by omega) hNL =
          stage2Config N L (M - r) (by omega) (by omega) hNL := by
      apply LiftedTasepConfig.ext
      · exact SsepConfig.ext (by simp [hrew])
      · ext
        simp [hrew]
    rw [hmid_eq] at hstep
    calc (liftedTasepDigraph N L).edist
          (stage2Config N L M (by omega) le_rfl hNL)
          (stage2Config N L (M - (r + 1)) (by omega) (by omega) hNL)
        ≤ (liftedTasepDigraph N L).edist
            (stage2Config N L M (by omega) le_rfl hNL)
            (stage2Config N L (M - r) (by omega) (by omega) hNL) +
          (liftedTasepDigraph N L).edist
            (stage2Config N L (M - r) (by omega) (by omega) hNL)
            (stage2Config N L (M - (r + 1)) (by omega) (by omega) hNL) :=
          (liftedTasepDigraph N L).edist_triangle _ _ _
      _ ≤ ((r * M : ℕ) : ℕ∞) + ((M : ℕ) : ℕ∞) := add_le_add (ih (by omega)) hstep
      _ = (((r + 1) * M : ℕ) : ℕ∞) := by norm_cast; rw [Nat.add_mul, Nat.one_mul]

private lemma edist_stage2Config_one_to_configA {N L : ℕ} (hN : 0 < N) (hNL : N < L) :
    (liftedTasepDigraph N L).edist
      (stage2Config N L 1 le_rfl (by omega) hNL)
      (configA N L hN hNL.le) ≤ ((min N (L - N) : ℕ) : ℕ∞) := by
  let M : ℕ := min N (L - N)
  have hMN : M ≤ N := min_le_left N (L - N)
  have hMLN : M ≤ L - N := min_le_right N (L - N)
  have hML : M ≤ L := le_trans hMLN (Nat.sub_le L N)
  have heq1 : L - M + M = L := by omega
  let c := stage2Config N L 1 le_rfl (by omega) hNL
  have hL : 0 < L := by omega
  have hact : c.active.val = L - M := rfl
  have hit := forwardStep_iterate_unblocked_mod hL c M (by omega) (fun j hj1 hjk ↦ by
    change siteOfNat hL (c.active.val + j) ∉ stage2Sites N L 1
    rw [mem_stage2Sites_iff, hact]
    rcases lt_or_eq_of_le hjk with hjM | rfl
    · have hlt : L - M + j < L := by omega
      change ¬ ((1 ≤ (L - M + j) % L ∧ (L - M + j) % L < M) ∨
        (L - N ≤ (L - M + j) % L ∧ (L - M + j) % L < L - M + 1))
      rw [Nat.mod_eq_of_lt hlt]
      omega
    · change ¬ ((1 ≤ (L - M + M) % L ∧ (L - M + M) % L < M) ∨
        (L - N ≤ (L - M + M) % L ∧ (L - M + M) % L < L - M + 1))
      rw [heq1, Nat.mod_self]
      omega)
  have heq : forwardStep^[M] c = configA N L hN hNL.le := by
    apply LiftedTasepConfig.ext
    · apply SsepConfig.ext
      rw [hit.1]
      ext s
      have hact' : c.active = ⟨L - M, by omega⟩ := rfl
      have hsite : siteOfNat hL (c.active.val + M) = ⟨0, by omega⟩ := by
        ext
        rw [hact']
        change (L - M + M) % L = 0
        rw [heq1, Nat.mod_self]
      have hcs : s ∈ c.config.sites ↔ s ∈ stage2Sites N L 1 := Iff.rfl
      have hs1 : (s = ⟨0, by omega⟩) ↔ s.val = 0 := Fin.ext_iff
      have hs2 : (s = ⟨L - M, by omega⟩) ↔ s.val = L - M := Fin.ext_iff
      rw [hsite, Finset.mem_insert, Finset.mem_erase, ne_eq, hact', hcs, mem_stage2Sites_iff,
        mem_configA_sites_iff, hs1, hs2]
      omega
    · rw [hit.2]
      ext
      change (c.active.val + M) % L = 0
      rw [hact, heq1, Nat.mod_self]
  exact heq ▸ liftedTasep_edist_forwardStep_iterate_le c M

/-- Stage 2a: reaching `configA` from `configB'` takes at most `N ^ 2` steps. -/
theorem edist_configB'_to_configA_le {N L : ℕ} (hN : 0 < N) (hNL : N < L) :
    (liftedTasepDigraph N L).edist (configB' N L hN hNL.le) (configA N L hN hNL.le) ≤ N ^ 2 := by
  let M : ℕ := min N (L - N)
  have hMN : M ≤ N := min_le_left N (L - N)
  have hMLN : M ≤ L - N := min_le_right N (L - N)
  have htop_eq : stage2Config N L M (by omega) le_rfl hNL = configB' N L hN hNL.le := by
    apply LiftedTasepConfig.ext
    · apply SsepConfig.ext
      ext s
      change s ∈ stage2Sites N L M ↔ s ∈ (configB' N L hN hNL.le).config.sites
      rw [mem_stage2Sites_iff, mem_configB'_sites_iff]
      omega
    · ext
      change L - M + M - 1 = L - 1
      omega
  have h1 := edist_stage2Config_chain hN hNL (M - 1) le_rfl
  have hrew : M - (M - 1) = 1 := by omega
  have hone_eq : stage2Config N L (M - (M - 1)) (by omega) (by omega) hNL =
      stage2Config N L 1 le_rfl (by omega) hNL := by
    apply LiftedTasepConfig.ext
    · exact SsepConfig.ext (by simp [hrew])
    · ext
      simp [hrew]
  rw [htop_eq, hone_eq] at h1
  have hmul : (M - 1) * M + M ≤ N ^ 2 := by
    have hmul1 : (M - 1) * M + M = M * M := by
      calc (M - 1) * M + M = (M - 1) * M + 1 * M := by rw [Nat.one_mul]
        _ = (M - 1 + 1) * M := (Nat.add_mul (M - 1) 1 M).symm
        _ = M * M := by rw [Nat.sub_add_cancel (by omega)]
    rw [hmul1, sq]
    exact Nat.mul_le_mul hMN hMN
  calc (liftedTasepDigraph N L).edist (configB' N L hN hNL.le) (configA N L hN hNL.le)
      ≤ (liftedTasepDigraph N L).edist (configB' N L hN hNL.le)
          (stage2Config N L 1 le_rfl (by omega) hNL) +
        (liftedTasepDigraph N L).edist (stage2Config N L 1 le_rfl (by omega) hNL)
          (configA N L hN hNL.le) :=
        (liftedTasepDigraph N L).edist_triangle _ _ _
    _ ≤ (((M - 1) * M : ℕ) : ℕ∞) + ((M : ℕ) : ℕ∞) :=
        add_le_add h1 (edist_stage2Config_one_to_configA hN hNL)
    _ ≤ ((N ^ 2 : ℕ) : ℕ∞) := by norm_cast
    _ = N ^ 2 := Nat.cast_pow N 2

/-- Occupied sites of the counterclockwise one-site shift of `configA`. -/
lemma mem_sites_configA_shift {N L : ℕ} (hN : 0 < N) (hNL : N < L) (s : Fin L) :
    s ∈ (shiftLiftedTasep ⟨L - 1, by omega⟩ (configA N L hN hNL.le)).config.sites ↔
      s.val = L - 1 ∨ s.val < N - 1 := by
  let s₀ : Fin L := ⟨L - 1, by omega⟩
  change s ∈ (configA N L hN hNL.le).config.sites.image (shiftSite s₀) ↔
    s.val = L - 1 ∨ s.val < N - 1
  rw [Finset.mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [mem_configA_sites_iff] at ht
    rcases eq_or_ne t.val 0 with ht0 | ht0
    · left
      change (t.val + (L - 1)) % L = L - 1
      rw [ht0, zero_add, Nat.mod_eq_of_lt (by omega)]
    · right
      change (t.val + (L - 1)) % L < N - 1
      rw [show t.val + (L - 1) = (t.val - 1) + L by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
      omega
  · rintro (hslast | hslt)
    · refine ⟨⟨0, by omega⟩, (mem_configA_sites_iff hN hNL.le _).mpr hN, ?_⟩
      ext
      change (0 + (L - 1)) % L = s.val
      rw [zero_add, Nat.mod_eq_of_lt (by omega), hslast]
    · let t : Fin L := ⟨s.val + 1, by omega⟩
      refine ⟨t, (mem_configA_sites_iff hN hNL.le t).mpr (by dsimp [t]; omega), ?_⟩
      ext
      change ((s.val + 1) + (L - 1)) % L = s.val
      rw [show (s.val + 1) + (L - 1) = s.val + L by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt s.isLt]

private lemma edist_configA_to_configA_shift_le {N L : ℕ} (hN : 0 < N) (hNL : N < L) :
    (liftedTasepDigraph N L).edist (configA N L hN hNL.le)
      (shiftLiftedTasep ⟨L - 1, by omega⟩ (configA N L hN hNL.le)) ≤ ((L - 1 : ℕ) : ℕ∞) := by
  let cA := configA N L hN hNL.le
  have hcA_act : cA.active.val = 0 := rfl
  let c₁ := forwardStep^[N - 1] cA
  have hit₁ : c₁.config = cA.config ∧ c₁.active = ⟨0 + (N - 1), by omega⟩ :=
    forwardStep_iterate_blocked cA (N - 1) (by omega)
      (fun j hj ↦ (mem_configA_sites_iff hN hNL.le _).mpr (by dsimp; omega))
  have hc₁_act : c₁.active = ⟨N - 1, by omega⟩ := by
    rw [hit₁.2]
    ext
    dsimp
    omega
  have hc₁_val : c₁.active.val = N - 1 := congrArg Fin.val hc₁_act
  have hk2 : c₁.active.val + (L - N) < L := by rw [hc₁_val]; omega
  have hit₂ := forwardStep_iterate_unblocked c₁ (L - N) hk2 (fun j hj1 hjk ↦ by
    rw [hit₁.1, mem_configA_sites_iff]
    change ¬ (c₁.active.val + j < N)
    rw [hc₁_val]
    omega)
  let s₀ : Fin L := ⟨L - 1, by omega⟩
  have heq : forwardStep^[L - N] c₁ = shiftLiftedTasep s₀ cA := by
    apply LiftedTasepConfig.ext
    · apply SsepConfig.ext
      rw [hit₂.1, hit₁.1]
      ext u
      rw [mem_sites_configA_shift hN hNL u]
      have hs1 : (u = ⟨c₁.active.val + (L - N), hk2⟩) ↔ u.val = L - 1 := by
        rw [Fin.ext_iff]
        dsimp
        rw [hc₁_val]
        omega
      have hs2 : (u = c₁.active) ↔ u.val = N - 1 := by rw [Fin.ext_iff, hc₁_val]
      rw [Finset.mem_insert, Finset.mem_erase, ne_eq, mem_configA_sites_iff, hs1, hs2]
      omega
    · ext
      have h1 := congrArg Fin.val hit₂.2
      dsimp at h1
      change ((forwardStep^[L - N] c₁).active).val = (0 + (L - 1)) % L
      rw [h1, hc₁_val, zero_add, Nat.mod_eq_of_lt (by omega)]
      omega
  calc (liftedTasepDigraph N L).edist cA (shiftLiftedTasep s₀ cA)
      = (liftedTasepDigraph N L).edist cA (forwardStep^[L - N] c₁) := by rw [heq]
    _ ≤ (liftedTasepDigraph N L).edist cA c₁ +
          (liftedTasepDigraph N L).edist c₁ (forwardStep^[L - N] c₁) :=
        (liftedTasepDigraph N L).edist_triangle _ _ _
    _ ≤ ((N - 1 : ℕ) : ℕ∞) + ((L - N : ℕ) : ℕ∞) :=
        add_le_add (liftedTasep_edist_forwardStep_iterate_le cA (N - 1))
          (liftedTasep_edist_forwardStep_iterate_le c₁ (L - N))
    _ = ((L - 1 : ℕ) : ℕ∞) := by norm_cast; omega

/-- Stage 2b: reaching the counterclockwise one-site shift of `configA` from `configB'` takes at
most `N ^ 2 + L` steps. -/
theorem edist_configB'_to_configA_shift_le {N L : ℕ} (hN : 0 < N) (hNL : N < L) :
    (liftedTasepDigraph N L).edist (configB' N L hN hNL.le)
      (shiftLiftedTasep ⟨L - 1, by omega⟩ (configA N L hN hNL.le)) ≤ N ^ 2 + L := by
  let cB' := configB' N L hN hNL.le
  let cA := configA N L hN hNL.le
  let cA' := shiftLiftedTasep ⟨L - 1, by omega⟩ cA
  have h1 : (liftedTasepDigraph N L).edist cB' cA ≤ ((N ^ 2 : ℕ) : ℕ∞) :=
    (edist_configB'_to_configA_le hN hNL).trans_eq (Nat.cast_pow N 2).symm
  rw [← natCast_enat_stage2_val N L]
  · calc (liftedTasepDigraph N L).edist cB' cA'
        ≤ (liftedTasepDigraph N L).edist cB' cA + (liftedTasepDigraph N L).edist cA cA' :=
          (liftedTasepDigraph N L).edist_triangle _ _ _
      _ ≤ ((N ^ 2 : ℕ) : ℕ∞) + ((L - 1 : ℕ) : ℕ∞) :=
          add_le_add h1 (edist_configA_to_configA_shift_le hN hNL)
      _ ≤ ((N ^ 2 + L : ℕ) : ℕ∞) := by norm_cast; omega
where
  natCast_enat_stage2_val (N L : ℕ) : ((N ^ 2 + L : ℕ) : ℕ∞) = N ^ 2 + L := by
    rw [ENat.natCast_add, Nat.cast_pow]

end Papers.arxiv_2311_17346
