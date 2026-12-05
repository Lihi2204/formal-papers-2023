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

public import Papers.arxiv_2311_17346.LiftedTasepStages

/-!
# Lifted TASEP Ancestor Construction and Stages 3–4 Upper Bounds

Formalization under standard Lean axioms of Stages 3 and 4 of the four-stage upper bound
construction for the lifted TASEP diameter: constructing an ancestor `C_y` of any configuration `y`
whose backmost particle is active (`edist C_y y ≤ L - 1`), and reaching `C_y` from `configA` (or
its counterclockwise one-site shift) in at most `N * (L - N) + L` steps, together with the concrete
`N = 5, L = 8` ancestor witness from the paper.

## Main declarations

- `Papers.«arxiv-2311.17346».exists_ancestor_backmost_active_aux`,
  `Papers.«arxiv-2311.17346».exists_ancestor_backmost_active`: Stage 4 ancestor construction
  with backmost particle active (`edist C_y y ≤ L - 1`).
- `Papers.«arxiv-2311.17346».edist_to_ancestor_le`: Stage 3 upper bound
  `edist ≤ N * (L - N) + L` from `configA` (or its one-site shift) to `C_y`.
- `Papers.«arxiv-2311.17346».liftedTasep_ancestor_witness_five_eight`: concrete verification of
  the paper's `N = 5, L = 8` ancestor example.

## Source correspondence

- `LTASEPDiameterArxiv.tex`:
  - Section 2.2, `\label{thm:LT}` (Stages 3 and 4 of the four-stage proof):
    `exists_ancestor_backmost_active`, `edist_to_ancestor_le`, and
    `liftedTasep_ancestor_witness_five_eight`.
-/

@[expose] public section

open Finset Function Relation
open scoped BigOperators

namespace Papers.arxiv_2311_17346

/-! ### 1. Stage 4: Ancestor with backmost particle active -/

/-- Auxiliary Stage 4 ancestor construction preserving vacancy at site `L - 1`. -/
lemma exists_ancestor_backmost_active_aux {N L : ℕ} (hN : 0 < N) (hNL : N < L)
    (y : LiftedTasepConfig N L) :
    ∃ C_y : LiftedTasepConfig N L,
      C_y.active = C_y.config.pos ⟨0, hN⟩ ∧
      (liftedTasepDigraph N L).edist C_y y ≤ ((L - 1 : ℕ) : ℕ∞) ∧
      ((⟨L - 1, by omega⟩ : Fin L) ∉ y.config.sites →
        (⟨L - 1, by omega⟩ : Fin L) ∉ C_y.config.sites) := by
  let q₀ : Fin L := y.config.pos ⟨0, hN⟩
  have hq₀_le : q₀.val ≤ y.active.val := by
    obtain ⟨i, hi⟩ : y.active ∈ Set.range y.config.pos := y.config.range_pos ▸ y.active_mem
    exact hi ▸ y.config.strictMono_pos.monotone (Fin.mk_le_mk.mpr (Nat.zero_le i.val))
  let k : ℕ := y.active.val - q₀.val
  have hk_le : k ≤ L - 1 := by have := y.active.isLt; omega
  have hinv : ∀ (j : ℕ) (hj : j ≤ k),
      (forwardStep.symm^[j] y).active = ⟨y.active.val - j, by omega⟩ ∧
      (∀ s ∈ (forwardStep.symm^[j] y).config.sites, q₀.val ≤ s.val) ∧
      q₀ ∈ (forwardStep.symm^[j] y).config.sites ∧
      ((⟨L - 1, by omega⟩ : Fin L) ∉ y.config.sites →
        (⟨L - 1, by omega⟩ : Fin L) ∉ (forwardStep.symm^[j] y).config.sites) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨Fin.ext rfl, fun s hs ↦ ?_, y.config.pos_mem ⟨0, hN⟩, id⟩
      obtain ⟨i, rfl⟩ : s ∈ Set.range y.config.pos := y.config.range_pos ▸ hs
      exact y.config.strictMono_pos.monotone (Fin.mk_le_mk.mpr (Nat.zero_le i.val))
    | succ j ih =>
      intro hj
      obtain ⟨ha, hge, hqmem, hlast⟩ := ih (by omega)
      let c := forwardStep.symm^[j] y
      have hact_pos : 0 < c.active.val := by rw [ha]; dsimp; omega
      have h1 : (prevSite c.active).val = c.active.val - 1 :=
        congrArg Fin.val (prevSite_eq_pred c.active hact_pos)
      have h2 : c.active.val = y.active.val - j := congrArg Fin.val ha
      have hprev_val : (prevSite c.active).val = y.active.val - (j + 1) := by omega
      rw [Function.iterate_succ_apply', forwardStep_symm_coe]
      by_cases hp : prevSite c.active ∈ c.config.sites
      · rw [forwardStepInvFun_of_mem hp]
        exact ⟨Fin.ext hprev_val, hge, hqmem, hlast⟩
      · obtain ⟨hsites_c, hact_c⟩ := forwardStepInvFun_of_notMem hp
        refine ⟨Fin.ext (by rw [hact_c, hprev_val]), fun s hs ↦ ?_, ?_, fun hnot ↦ ?_⟩
        · rw [hsites_c, Finset.mem_insert] at hs
          rcases hs with rfl | hs
          · omega
          · exact hge s (Finset.erase_subset _ _ hs)
        · rw [hsites_c]
          refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun heq ↦ ?_, hqmem⟩)
          have := Fin.ext_iff.mp heq
          rw [h2] at this
          omega
        · rw [hsites_c, Finset.mem_insert]
          push Not
          refine ⟨fun heq ↦ ?_, fun hmem ↦ hlast hnot (Finset.erase_subset _ _ hmem)⟩
          have hy_ne : y.active ≠ ⟨L - 1, by omega⟩ := fun h ↦ hnot (h ▸ y.active_mem)
          have hy_lt : y.active.val < L - 1 := by
            have := y.active.isLt
            have : y.active.val ≠ L - 1 := fun h ↦ hy_ne (Fin.ext h)
            omega
          have hval : (prevSite c.active).val = L - 1 := (Fin.ext_iff.mp heq).symm
          omega
  obtain ⟨hC_act, hC_ge, hC_qmem, hC_last⟩ := hinv k le_rfl
  let C_y := forwardStep.symm^[k] y
  have hC_act_eq : C_y.active = q₀ := by
    rw [hC_act]
    ext
    dsimp [k]
    omega
  have hq₀_pos : C_y.config.pos ⟨0, hN⟩ = q₀ := by
    apply le_antisymm
    · obtain ⟨i, hi⟩ : q₀ ∈ Set.range C_y.config.pos := C_y.config.range_pos ▸ hC_qmem
      exact (C_y.config.strictMono_pos.monotone (Fin.mk_le_mk.mpr (Nat.zero_le i.val))).trans_eq hi
    · exact hC_ge (C_y.config.pos ⟨0, hN⟩) (C_y.config.pos_mem ⟨0, hN⟩)
  refine ⟨C_y, hC_act_eq.trans hq₀_pos.symm, ?_, hC_last⟩
  calc (liftedTasepDigraph N L).edist C_y y
      = (liftedTasepDigraph N L).edist C_y (forwardStep^[k] C_y) := by
          rw [forwardStep_iterate_symm_cancel]
    _ ≤ ((k : ℕ) : ℕ∞) := liftedTasep_edist_forwardStep_iterate_le C_y k
    _ ≤ ((L - 1 : ℕ) : ℕ∞) := Nat.cast_le.mpr hk_le

/-- Stage 4: every lifted TASEP configuration `y` has an ancestor `C_y` whose backmost particle is
active and which reaches `y` in at most `L - 1` forward steps. -/
theorem exists_ancestor_backmost_active {N L : ℕ} (hN : 0 < N) (hNL : N < L)
    (y : LiftedTasepConfig N L) :
    ∃ C_y : LiftedTasepConfig N L,
      C_y.active = C_y.config.pos ⟨0, hN⟩ ∧
      (liftedTasepDigraph N L).edist C_y y ≤ L - 1 := by
  obtain ⟨C_y, hact, hed, _⟩ := exists_ancestor_backmost_active_aux hN hNL y
  exact ⟨C_y, hact, hed.trans_eq (by rw [ENat.natCast_sub]; rfl)⟩

/-! ### 2. Stage 3: Reaching the ancestor `C_y` from `configA` or its shift -/

private lemma val_pos_add_le_of_notMem_last {N L : ℕ} (hN : 0 < N) (hNL : N < L)
    (x : SsepConfig N L) (hlast : (⟨L - 1, by omega⟩ : Fin L) ∉ x.sites) (i : Fin N) :
    (x.pos i).val + (N - 1 - i.val) ≤ L - 2 := by
  have hmono : ∀ a b : Fin N, a ≤ b → (x.pos a).val + (b.val - a.val) ≤ (x.pos b).val := by
    intro a b hab
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
    induction d generalizing a b with
    | zero => simp_all
    | succ d ih =>
      let b' : Fin N := ⟨a.val + d, by omega⟩
      have hstep := x.pos.strictMono (Fin.mk_lt_mk.mpr (by omega) : b' < b)
      have hih := ih a b' (Fin.mk_le_mk.mpr (by omega)) rfl
      dsimp [b'] at hih hstep
      omega
  have h1 := hmono i ⟨N - 1, by omega⟩ (Fin.mk_le_mk.mpr (by omega))
  have hne : x.pos ⟨N - 1, by omega⟩ ≠ ⟨L - 1, by omega⟩ :=
    fun h ↦ hlast (h ▸ x.pos_mem ⟨N - 1, by omega⟩)
  have hlt : (x.pos ⟨N - 1, by omega⟩).val < L := (x.pos ⟨N - 1, by omega⟩).isLt
  have hne' : (x.pos ⟨N - 1, by omega⟩).val ≠ L - 1 := fun h ↦ hne (Fin.ext h)
  dsimp at h1
  omega

private def stage3Sites (N L δ : ℕ) (q : Fin N → ℕ) (m : ℕ) : Finset (Fin L) :=
  Finset.univ.filter fun s : Fin L ↦
    (δ = 1 ∧ s.val = L - 1) ∨ s.val + δ < m ∨ ∃ i : Fin N, m ≤ i.val ∧ s.val = q i

private lemma mem_stage3Sites_iff {N L δ : ℕ} (q : Fin N → ℕ) (m : ℕ) (s : Fin L) :
    s ∈ stage3Sites N L δ q m ↔
      (δ = 1 ∧ s.val = L - 1) ∨ s.val + δ < m ∨ ∃ i : Fin N, m ≤ i.val ∧ s.val = q i := by
  simp [stage3Sites]

private lemma card_stage3Sites {N L δ : ℕ} (hNL : N < L) (hδ : δ ≤ 1) {q : Fin N → ℕ}
    (hq_mono : StrictMono q) (hq_lt : ∀ i : Fin N, q i < L)
    (hq_last : δ = 1 → ∀ i : Fin N, q i < L - 1)
    (hq_ge : ∀ i : Fin N, i.val + 1 ≤ q i + δ) {m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ N) :
    (stage3Sites N L δ q m).card = N := by
  let S₀ : Finset (Fin L) := Finset.univ.filter fun s : Fin L ↦ δ = 1 ∧ s.val = L - 1
  let S₁ : Finset (Fin L) := Finset.univ.filter fun s : Fin L ↦ 0 ≤ s.val ∧ s.val < m - δ
  let S₂ : Finset (Fin L) :=
    (Finset.univ.filter fun i : Fin N ↦ m ≤ i.val).image (fun i : Fin N ↦ ⟨q i, hq_lt i⟩)
  have hdisj12 : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun s hs1 hs2 ↦ by
    rw [Finset.mem_filter] at hs1
    rw [Finset.mem_image] at hs2
    obtain ⟨i, hi, rfl⟩ := hs2
    have him : m ≤ i.val := (Finset.mem_filter.mp hi).2
    have hqi := hq_ge i
    dsimp at hs1
    omega
  have hdisj0 : Disjoint S₀ (S₁ ∪ S₂) := Finset.disjoint_left.mpr fun s hs0 hs12 ↦ by
    rw [Finset.mem_filter] at hs0
    obtain ⟨_, rfl, hslast⟩ := hs0
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_image] at hs12
    rcases hs12 with hs1 | ⟨i, _, heq⟩
    · omega
    · have h1 := Fin.ext_iff.mp heq
      have h2 := hq_last rfl i
      dsimp at h1
      omega
  have hunion : stage3Sites N L δ q m = S₀ ∪ (S₁ ∪ S₂) := by
    ext s
    simp only [stage3Sites, S₀, S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
      Finset.mem_univ, true_and, Nat.zero_le, true_and]
    constructor
    · rintro (h | h | ⟨i, hi, hsi⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr ⟨i, hi, Fin.ext hsi.symm⟩)
    · rintro (h | h | ⟨i, hi, rfl⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr ⟨i, hi, rfl⟩)
  have hc0 : S₀.card = δ := by
    rcases eq_or_ne δ 1 with rfl | hδ0
    · have hS₀ : S₀ = Finset.univ.filter fun s : Fin L ↦ L - 1 ≤ s.val ∧ s.val < L := by
        ext s
        simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ ⟨by omega, s.isLt⟩, fun h ↦ by omega⟩
      rw [hS₀, card_filter_Ico_fin (L - 1) L le_rfl]
      omega
    · have hδ0' : δ = 0 := by omega
      subst hδ0'
      have hS₀ : S₀ = ∅ := by ext s; simp [S₀]
      simp [hS₀]
  have hc2 : S₂.card = N - m := by
    rw [Finset.card_image_of_injective _ (fun i₁ i₂ h ↦ hq_mono.injective (Fin.mk.inj h))]
    trans (Finset.univ : Finset (Fin (N - m))).card
    · refine Finset.card_bij
        (fun i hi ↦ ⟨i.val - m, by have := (Finset.mem_filter.mp hi).2; have := i.isLt; omega⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun i₁ hi₁ i₂ hi₂ h ↦ Fin.ext (by
          have h1 := (Finset.mem_filter.mp hi₁).2
          have h2 := (Finset.mem_filter.mp hi₂).2
          have := Fin.mk.inj h
          omega))
        (fun j _ ↦ ⟨⟨m + j.val, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
          Fin.ext (by dsimp; omega)⟩)
    · simp
  rw [hunion, Finset.card_union_of_disjoint hdisj0, Finset.card_union_of_disjoint hdisj12,
    hc0, card_filter_Ico_fin 0 (m - δ) (by omega), hc2]
  omega

private def stage3Config {N L δ : ℕ} (hNL : N < L) (hδ : δ ≤ 1) (q : Fin N → ℕ)
    (hq_mono : StrictMono q) (hq_lt : ∀ i : Fin N, q i < L)
    (hq_last : δ = 1 → ∀ i : Fin N, q i < L - 1)
    (hq_ge : ∀ i : Fin N, i.val + 1 ≤ q i + δ) (m : ℕ) (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    LiftedTasepConfig N L where
  config := ⟨stage3Sites N L δ q m, card_stage3Sites hNL hδ hq_mono hq_lt hq_last hq_ge hm1 hmN⟩
  active := ⟨(L - δ + (m - 1)) % L, Nat.mod_lt _ (by omega)⟩
  active_mem := by
    rw [mem_stage3Sites_iff]
    by_cases hcase : δ = 1 ∧ m = 1
    · left
      refine ⟨hcase.1, ?_⟩
      dsimp
      rw [hcase.1, hcase.2, Nat.sub_self, add_zero, Nat.mod_eq_of_lt (by omega)]
    · right
      left
      have heq : L - δ + (m - 1) = (m - 1 - δ) + L := by omega
      dsimp
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega

private lemma prevIn_stage3Sites {N L δ : ℕ} (hNL : N < L) (hδ : δ ≤ 1) (q : Fin N → ℕ)
    (hq_mono : StrictMono q) (hq_lt : ∀ i : Fin N, q i < L)
    (hq_last : δ = 1 → ∀ i : Fin N, q i < L - 1)
    (hq_ge : ∀ i : Fin N, i.val + 1 ≤ q i + δ) (m : ℕ) (hm1 : 1 ≤ m) (hmN : m < N) :
    prevIn (stage3Sites N L δ q m) ⟨q ⟨m, hmN⟩, hq_lt ⟨m, hmN⟩⟩ =
      ⟨(L - δ + (m - 1)) % L, Nat.mod_lt _ (by omega)⟩ := by
  have hqm_ge : m + 1 ≤ q ⟨m, hmN⟩ + δ := hq_ge ⟨m, hmN⟩
  let b : Fin L := ⟨q ⟨m, hmN⟩, hq_lt ⟨m, hmN⟩⟩
  by_cases hcase : δ = 1 ∧ m = 1
  · rcases hcase with ⟨rfl, rfl⟩
    have hqm_last : q ⟨1, hmN⟩ < L - 1 := hq_last rfl ⟨1, hmN⟩
    have hp_eq : (⟨(L - 1 + (1 - 1)) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
        ⟨L - 1, by omega⟩ := by
      ext
      change (L - 1 + (1 - 1)) % L = L - 1
      rw [Nat.sub_self, add_zero, Nat.mod_eq_of_lt (by omega)]
    rw [hp_eq]
    have hp_gt : b < ⟨L - 1, by omega⟩ := Fin.mk_lt_mk.mpr (by omega)
    refine prevIn_eq_max'_above (stage3Sites N L 1 q 1) b ⟨L - 1, by omega⟩
      (Finset.mem_erase.mpr ⟨hp_gt.ne', (mem_stage3Sites_iff q 1 _).mpr (Or.inl ⟨rfl, rfl⟩)⟩)
      (fun s hs hsb ↦ by
        rw [Finset.mem_erase, mem_stage3Sites_iff] at hs
        have hsb' : s.val < q ⟨1, hmN⟩ := hsb
        rcases hs.2 with ⟨_, hslast⟩ | hs0 | ⟨i, him, hsi⟩
        · omega
        · omega
        · have hle_q : q ⟨1, hmN⟩ ≤ q i := hq_mono.monotone (Fin.mk_le_mk.mpr him)
          omega)
      (fun s hs ↦ by
        rw [Finset.mem_erase, mem_stage3Sites_iff] at hs
        rcases hs.2 with ⟨_, hslast⟩ | hs0 | ⟨i, _, hsi⟩
        · exact Fin.mk_le_mk.mpr (by omega)
        · omega
        · have := hq_last rfl i
          exact Fin.mk_le_mk.mpr (by omega))
  · have hp_eq : (⟨(L - δ + (m - 1)) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
        ⟨m - 1 - δ, by omega⟩ := by
      ext
      change (L - δ + (m - 1)) % L = m - 1 - δ
      rw [show L - δ + (m - 1) = (m - 1 - δ) + L by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [hp_eq]
    have hp_lt : (⟨m - 1 - δ, by omega⟩ : Fin L) < b := Fin.mk_lt_mk.mpr (by omega)
    have hp_mem : (⟨m - 1 - δ, by omega⟩ : Fin L) ∈ stage3Sites N L δ q m :=
      (mem_stage3Sites_iff q m _).mpr (Or.inr (Or.inl (by dsimp; omega)))
    refine prevIn_eq_max'_below (stage3Sites N L δ q m) b ⟨m - 1 - δ, by omega⟩
      (Finset.mem_erase.mpr ⟨hp_lt.ne, hp_mem⟩)
      hp_lt (fun s hs hsb ↦ by
        rw [Finset.mem_erase, mem_stage3Sites_iff] at hs
        have hsb' : s.val < q ⟨m, hmN⟩ := hsb
        rcases hs.2 with ⟨rfl, hslast⟩ | hsm | ⟨i, him, hsi⟩
        · have := hq_last rfl ⟨m, hmN⟩
          omega
        · exact Fin.mk_le_mk.mpr (by omega)
        · have hle_q : q ⟨m, hmN⟩ ≤ q i := hq_mono.monotone (Fin.mk_le_mk.mpr him)
          omega)

private def tailCost {N : ℕ} (f : Fin N → ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => tailCost f r + if hr : N - (r + 1) < N then f ⟨N - (r + 1), hr⟩ else 0

private lemma tailCost_le {N : ℕ} (f : Fin N → ℕ) (B : ℕ)
    (hf : ∀ i : Fin N, 1 ≤ i.val → f i ≤ B) (r : ℕ) (hr : r ≤ N - 1) :
    tailCost f r ≤ r * B := by
  induction r with
  | zero => simp [tailCost]
  | succ r ih =>
    have hlt : N - (r + 1) < N := by omega
    have h1 := ih (by omega)
    have h2 := hf ⟨N - (r + 1), hlt⟩ (by dsimp; omega)
    change tailCost f r + (if h : N - (r + 1) < N then f ⟨N - (r + 1), h⟩ else 0) ≤ (r + 1) * B
    rw [dite_eq_left hlt, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add h1 h2

private lemma edist_stage3Config_step {N L δ : ℕ} (hNL : N < L) (hδ : δ ≤ 1) (q : Fin N → ℕ)
    (hq_mono : StrictMono q) (hq_lt : ∀ i : Fin N, q i < L)
    (hq_last : δ = 1 → ∀ i : Fin N, q i < L - 1)
    (hq_ge : ∀ i : Fin N, i.val + 1 ≤ q i + δ) (m : ℕ) (hm1 : 1 ≤ m) (hmN : m + 1 ≤ N) :
    (liftedTasepDigraph N L).edist
      (stage3Config hNL hδ q hq_mono hq_lt hq_last hq_ge (m + 1) (by omega) hmN)
      (stage3Config hNL hδ q hq_mono hq_lt hq_last hq_ge m hm1 (by omega)) ≤
        ((q ⟨m, by omega⟩ + δ - m : ℕ) : ℕ∞) := by
  have hm1' : 1 ≤ m := hm1
  have hδ' : δ ≤ 1 := hδ
  let c := stage3Config hNL hδ q hq_mono hq_lt hq_last hq_ge (m + 1) (by omega) hmN
  have hc_act_val : c.active.val = m - δ := by
    change (L - δ + ((m + 1) - 1)) % L = m - δ
    rw [show L - δ + ((m + 1) - 1) = (m - δ) + L by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  set qm : ℕ := q ⟨m, by omega⟩
  have hqm_ge : m + 1 ≤ qm + δ := hq_ge ⟨m, by omega⟩
  have hqm_lt : qm < L := hq_lt ⟨m, by omega⟩
  have hqm_plus_lt : qm + δ < L := by
    rcases eq_or_ne δ 1 with rfl | hδ0
    · have := hq_last rfl ⟨m, by omega⟩
      change qm < L - 1 at this
      omega
    · omega
  let k : ℕ := qm + δ - (m + 1)
  have hk_eq : c.active.val + k = qm - 1 := by
    rw [hc_act_val]
    dsimp [k]
    rcases eq_or_ne δ 0 with rfl | hδ1
    · omega
    · obtain rfl : δ = 1 := by omega
      omega
  have hk_lt : c.active.val + k < L := by rw [hk_eq]; omega
  have hit := forwardStep_iterate_unblocked c k hk_lt (fun j hj1 hjk ↦ by
    change (⟨c.active.val + j, _⟩ : Fin L) ∉ stage3Sites N L δ q (m + 1)
    rw [mem_stage3Sites_iff]
    dsimp
    rw [hc_act_val]
    dsimp [k] at *
    push Not
    refine ⟨fun hδ1 ↦ ?_, by omega, fun i him heq ↦ ?_⟩
    · have := hq_last hδ1 ⟨m, by omega⟩
      change qm < L - 1 at this
      omega
    · have hle_q : qm ≤ q i := hq_mono.monotone (Fin.mk_le_mk.mpr (by omega))
      omega)
  let c₁ := forwardStep^[k] c
  have hc₁_act : c₁.active = ⟨qm - 1, by omega⟩ := by
    rw [hit.2]
    ext
    exact hk_eq
  have hnext : nextSite c₁.active = ⟨qm, hqm_lt⟩ := by
    rw [hc₁_act]
    ext
    change ((qm - 1) + 1) % L = qm
    rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hqm_lt]
  have hnotMem : nextSite c₁.active ∉ c₁.config.sites := by
    rw [hnext, hit.1, Finset.mem_insert]
    push Not
    refine ⟨fun heq ↦ ?_, fun hmem ↦ ?_⟩
    · have hval := congrArg Fin.val heq
      dsimp at hval
      rw [hk_eq] at hval
      omega
    · have hsub : (⟨qm, hqm_lt⟩ : Fin L) ∈ stage3Sites N L δ q (m + 1) :=
        Finset.erase_subset _ _ hmem
      rw [mem_stage3Sites_iff] at hsub
      dsimp at hsub
      rcases hsub with ⟨hδ1, hslast⟩ | hsm | ⟨i, him, heq⟩
      · have := hq_last hδ1 ⟨m, by omega⟩
        change qm < L - 1 at this
        omega
      · omega
      · have hlt_q : qm < q i := hq_mono (Fin.mk_lt_mk.mpr him)
        omega
  have hpb := pullbackStepFun_of_notMem hnotMem
  have hsites_eq : (pullbackStep c₁).config.sites = stage3Sites N L δ q m := by
    rw [pullbackStep_coe, hpb.1, hnext, hit.1]
    rw [erase_insert_erase_eq c.active_mem hit.2.symm ?_]
    · ext s
      have hcs : s ∈ c.config.sites ↔ s ∈ stage3Sites N L δ q (m + 1) := Iff.rfl
      have hs1 : (s = ⟨qm, hqm_lt⟩) ↔ s.val = qm := Fin.ext_iff
      have hs2 : (s = c.active) ↔ s.val = m - δ := by rw [Fin.ext_iff, hc_act_val]
      rw [Finset.mem_insert, Finset.mem_erase, ne_eq, hs2, hcs, mem_stage3Sites_iff,
        mem_stage3Sites_iff, hs1]
      constructor
      · rintro (h | ⟨hne, h1 | h2 | ⟨i, him, hsi⟩⟩)
        · exact Or.inr (Or.inr ⟨⟨m, by omega⟩, le_rfl, h⟩)
        · exact Or.inl h1
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inr ⟨i, by omega, hsi⟩)
      · rintro (h1 | h2 | ⟨i, him, hsi⟩)
        · exact Or.inr ⟨by have := h1.1; omega, Or.inl h1⟩
        · exact Or.inr ⟨by omega, Or.inr (Or.inl (by omega))⟩
        · rcases eq_or_lt_of_le him with rfl | hlt
          · exact Or.inl hsi
          · have hlt_q : qm < q i := hq_mono (Fin.mk_lt_mk.mpr hlt)
            have hqi := hq_ge i
            exact Or.inr ⟨by omega, Or.inr (Or.inr ⟨i, hlt, hsi⟩)⟩
    · change c₁.active = c.active ∨ c₁.active ∉ c.config.sites
      rcases eq_or_ne k 0 with hk0 | hk0
      · left
        rw [hc₁_act]
        ext
        rw [hc_act_val]
        dsimp [k] at hk0 ⊢
        omega
      · right
        rw [hc₁_act]
        change (⟨qm - 1, by omega⟩ : Fin L) ∉ stage3Sites N L δ q (m + 1)
        rw [mem_stage3Sites_iff]
        dsimp
        rintro (⟨hδ1, hslast⟩ | hsm | ⟨i, him, heq⟩)
        · have := hq_last hδ1 ⟨m, by omega⟩
          change qm < L - 1 at this
          omega
        · omega
        · have hle_q : qm ≤ q i := hq_mono.monotone (Fin.mk_le_mk.mpr (by omega))
          omega
  have hpb_eq :
      pullbackStep c₁ = stage3Config hNL hδ q hq_mono hq_lt hq_last hq_ge m hm1 (by omega) := by
    apply LiftedTasepConfig.ext
    · exact SsepConfig.ext hsites_eq
    · rw [pullbackStep_coe]
      change (pullbackStepFun c₁).active = ⟨(L - δ + (m - 1)) % L, _⟩
      rw [hpb.2]
      have h1 : insert (nextSite c₁.active) (c₁.config.sites.erase c₁.active) =
          stage3Sites N L δ q m := by
        rw [← hpb.1, ← pullbackStep_coe]
        exact hsites_eq
      rw [h1, hnext]
      exact prevIn_stage3Sites hNL hδ q hq_mono hq_lt hq_last hq_ge m hm1 (by omega)
  calc (liftedTasepDigraph N L).edist c
        (stage3Config hNL hδ q hq_mono hq_lt hq_last hq_ge m hm1 (by omega))
      = (liftedTasepDigraph N L).edist c (pullbackStep c₁) := by rw [hpb_eq]
    _ ≤ (liftedTasepDigraph N L).edist c c₁ +
          (liftedTasepDigraph N L).edist c₁ (pullbackStep c₁) :=
        (liftedTasepDigraph N L).edist_triangle _ _ _
    _ ≤ ((k : ℕ) : ℕ∞) + ((1 : ℕ) : ℕ∞) :=
        add_le_add (liftedTasep_edist_forwardStep_iterate_le c k)
          (liftedTasep_edist_pullbackStep_le c₁)
    _ = ((qm + δ - m : ℕ) : ℕ∞) := by norm_cast; dsimp [k]; omega

private lemma edist_stage3Config_chain {N L δ : ℕ} (hN : 0 < N) (hNL : N < L) (hδ : δ ≤ 1)
    (q : Fin N → ℕ) (hq_mono : StrictMono q) (hq_lt : ∀ i : Fin N, q i < L)
    (hq_last : δ = 1 → ∀ i : Fin N, q i < L - 1)
    (hq_ge : ∀ i : Fin N, i.val + 1 ≤ q i + δ) :
    (liftedTasepDigraph N L).edist
      (stage3Config hNL hδ q hq_mono hq_lt hq_last hq_ge N hN le_rfl)
      (stage3Config hNL hδ q hq_mono hq_lt hq_last hq_ge 1 le_rfl hN) ≤
        ((tailCost (fun i : Fin N ↦ q i + δ - i.val) (N - 1) : ℕ) : ℕ∞) := by
  let f : Fin N → ℕ := fun i ↦ q i + δ - i.val
  have hgen : ∀ (r : ℕ) (hr : r ≤ N - 1),
      (liftedTasepDigraph N L).edist
        (stage3Config hNL hδ q hq_mono hq_lt hq_last hq_ge N hN le_rfl)
        (stage3Config hNL hδ q hq_mono hq_lt hq_last hq_ge (N - r) (by omega) (by omega)) ≤
          ((tailCost f r : ℕ) : ℕ∞) := by
    intro r
    induction r with
    | zero => intro _; simp [tailCost]
    | succ r ih =>
      intro hr
      have hlt : N - (r + 1) < N := by omega
      have hs := edist_stage3Config_step hNL hδ q hq_mono hq_lt hq_last hq_ge
        (N - (r + 1)) (by omega) (by omega)
      have hrew : N - (r + 1) + 1 = N - r := by omega
      have hmid_eq :
          stage3Config hNL hδ q hq_mono hq_lt hq_last hq_ge
              (N - (r + 1) + 1) (by omega) (by omega) =
            stage3Config hNL hδ q hq_mono hq_lt hq_last hq_ge
              (N - r) (by omega) (by omega) := by
        apply LiftedTasepConfig.ext
        · exact SsepConfig.ext (by simp [hrew])
        · ext
          simp [hrew]
      rw [hmid_eq] at hs
      calc (liftedTasepDigraph N L).edist
            (stage3Config hNL hδ q hq_mono hq_lt hq_last hq_ge N hN le_rfl)
            (stage3Config hNL hδ q hq_mono hq_lt hq_last hq_ge
              (N - (r + 1)) (by omega) (by omega))
          ≤ (liftedTasepDigraph N L).edist
              (stage3Config hNL hδ q hq_mono hq_lt hq_last hq_ge N hN le_rfl)
              (stage3Config hNL hδ q hq_mono hq_lt hq_last hq_ge
                (N - r) (by omega) (by omega)) +
            (liftedTasepDigraph N L).edist
              (stage3Config hNL hδ q hq_mono hq_lt hq_last hq_ge
                (N - r) (by omega) (by omega))
              (stage3Config hNL hδ q hq_mono hq_lt hq_last hq_ge
                (N - (r + 1)) (by omega) (by omega)) :=
            (liftedTasepDigraph N L).edist_triangle _ _ _
        _ ≤ ((tailCost f r : ℕ) : ℕ∞) + ((f ⟨N - (r + 1), hlt⟩ : ℕ) : ℕ∞) :=
            add_le_add (ih (by omega)) hs
        _ = ((tailCost f (r + 1) : ℕ) : ℕ∞) := by
            norm_cast
            change tailCost f r + f ⟨N - (r + 1), hlt⟩ =
              tailCost f r + if h : N - (r + 1) < N then f ⟨N - (r + 1), h⟩ else 0
            rw [dite_eq_left hlt]
  have h1 := hgen (N - 1) le_rfl
  have hrew1 : N - (N - 1) = 1 := by omega
  have hbot_eq :
      stage3Config hNL hδ q hq_mono hq_lt hq_last hq_ge (N - (N - 1)) (by omega) (by omega) =
        stage3Config hNL hδ q hq_mono hq_lt hq_last hq_ge 1 le_rfl hN := by
    apply LiftedTasepConfig.ext
    · exact SsepConfig.ext (by simp [hrew1])
    · ext
      simp [hrew1]
  rwa [hbot_eq] at h1

/-- Stage 3: reaching an ancestor `C_y` (backmost particle active, site `L - 1` unoccupied)
from `configA` (when `C_y` has no particle at site `0`) or from its counterclockwise one-site
shift (when `C_y` has a particle at site `0`) takes at most `N * (L - N) + L` steps. -/
theorem edist_to_ancestor_le {N L : ℕ} (hN : 0 < N) (hNL : N < L)
    (C_y : LiftedTasepConfig N L) (hact : C_y.active = C_y.config.pos ⟨0, hN⟩)
    (hlast : (⟨L - 1, by omega⟩ : Fin L) ∉ C_y.config.sites) :
    ((C_y.config.pos ⟨0, hN⟩).val > 0 →
      (liftedTasepDigraph N L).edist (configA N L hN hNL.le) C_y ≤
        ((N * (L - N) + L : ℕ) : ℕ∞)) ∧
    ((C_y.config.pos ⟨0, hN⟩).val = 0 →
      (liftedTasepDigraph N L).edist
        (shiftLiftedTasep ⟨L - 1, by omega⟩ (configA N L hN hNL.le)) C_y ≤
          ((N * (L - N) + L : ℕ) : ℕ∞)) := by
  let q : Fin N → ℕ := fun i ↦ (C_y.config.pos i).val
  have hq_mono : StrictMono q := fun a b hab ↦ C_y.config.strictMono_pos hab
  have hq_lt : ∀ i : Fin N, q i < L := fun i ↦ (C_y.config.pos i).isLt
  have hq_last_all : ∀ i : Fin N, q i < L - 1 := fun i ↦ by
    have := val_pos_add_le_of_notMem_last hN hNL C_y.config hlast i
    dsimp [q]
    omega
  have hq_bound : ∀ i : Fin N, q i - i.val ≤ L - N - 1 := fun i ↦ by
    have := val_pos_add_le_of_notMem_last hN hNL C_y.config hlast i
    dsimp [q]
    omega
  have hrange : ∀ s : Fin L, s ∈ C_y.config.sites ↔ ∃ i : Fin N, s.val = q i := fun s ↦ by
    change (s : Fin L) ∈ (C_y.config.sites : Set (Fin L)) ↔ _
    rw [← C_y.config.range_pos, Set.mem_range]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, congrArg Fin.val hi.symm⟩, fun ⟨i, hi⟩ ↦ ⟨i, Fin.ext hi.symm⟩⟩
  constructor
  · intro hq₀_pos
    have hq_ge : ∀ i : Fin N, i.val + 1 ≤ q i + 0 := fun i ↦ by
      obtain ⟨k, hk⟩ := i
      induction k with
      | zero => exact hq₀_pos
      | succ k ih =>
        have hk' : k < N := Nat.lt_of_succ_lt hk
        have h1 := ih hk'
        have h2 : q ⟨k, hk'⟩ < q ⟨k + 1, hk⟩ := hq_mono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
        dsimp at h1 h2 ⊢
        omega
    let cTop := stage3Config hNL (by omega) q hq_mono hq_lt
      (fun h ↦ False.elim (by omega)) hq_ge N hN le_rfl
    let cBot := stage3Config hNL (by omega) q hq_mono hq_lt
      (fun h ↦ False.elim (by omega)) hq_ge 1 le_rfl hN
    have htop_ed : (liftedTasepDigraph N L).edist (configA N L hN hNL.le) cTop ≤
        ((N - 1 : ℕ) : ℕ∞) := by
      let cA := configA N L hN hNL.le
      have hit := forwardStep_iterate_blocked cA (N - 1) (by dsimp [cA]; omega)
        (fun j hj ↦ (mem_configA_sites_iff hN hNL.le _).mpr (by dsimp [cA]; omega))
      have heq : forwardStep^[N - 1] cA = cTop := by
        apply LiftedTasepConfig.ext
        · apply SsepConfig.ext
          rw [hit.1]
          ext s
          dsimp only [cTop, stage3Config]
          rw [mem_configA_sites_iff, mem_stage3Sites_iff]
          refine ⟨fun hs ↦ Or.inr (Or.inl hs), ?_⟩
          rintro (⟨h, _⟩ | h | ⟨i, hi, _⟩)
          · omega
          · exact h
          · have := i.isLt
            omega
        · rw [hit.2]
          ext
          change 0 + (N - 1) = (L - 0 + (N - 1)) % L
          rw [show L - 0 + (N - 1) = (N - 1) + L by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
          omega
      exact heq ▸ liftedTasep_edist_forwardStep_iterate_le cA (N - 1)
    have hchain := edist_stage3Config_chain hN hNL (by omega) q hq_mono hq_lt
      (fun h ↦ False.elim (by omega)) hq_ge
    have hcBot_val : cBot.active.val = 0 := by change (L - 0 + (1 - 1)) % L = 0; simp
    have hk_last : cBot.active.val + q ⟨0, hN⟩ < L := by
      rw [hcBot_val]
      have := hq_lt ⟨0, hN⟩
      omega
    have hit_last := forwardStep_iterate_unblocked cBot (q ⟨0, hN⟩) hk_last (fun j hj1 hjk ↦ by
      change (⟨cBot.active.val + j, _⟩ : Fin L) ∉ stage3Sites N L 0 q 1
      rw [mem_stage3Sites_iff]
      dsimp
      rw [hcBot_val]
      push Not
      refine ⟨fun h ↦ by omega, by omega, fun i him heq ↦ ?_⟩
      have hlt_q : q ⟨0, hN⟩ < q i := hq_mono (Fin.mk_lt_mk.mpr him)
      omega)
    have hC_eq : forwardStep^[q ⟨0, hN⟩] cBot = C_y := by
      apply LiftedTasepConfig.ext
      · apply SsepConfig.ext
        rw [hit_last.1]
        ext s
        have hcs : s ∈ cBot.config.sites ↔ s ∈ stage3Sites N L 0 q 1 := Iff.rfl
        have hval : (⟨cBot.active.val + q ⟨0, hN⟩, hk_last⟩ : Fin L).val = q ⟨0, hN⟩ := by
          dsimp
          rw [hcBot_val]
          omega
        have hs1 : (s = ⟨cBot.active.val + q ⟨0, hN⟩, hk_last⟩) ↔ s.val = q ⟨0, hN⟩ := by
          rw [Fin.ext_iff, hval]
        have hs2 : (s = cBot.active) ↔ s.val = 0 := by rw [Fin.ext_iff, hcBot_val]
        rw [Finset.mem_insert, Finset.mem_erase, ne_eq, hcs, mem_stage3Sites_iff, hrange, hs1, hs2]
        constructor
        · rintro (h | ⟨hne, ⟨h, _⟩ | h | ⟨i, _, hsi⟩⟩)
          · exact ⟨⟨0, hN⟩, h⟩
          · omega
          · omega
          · exact ⟨i, hsi⟩
        · rintro ⟨i, hsi⟩
          rcases eq_or_ne i.val 0 with hi0 | hi0
          · exact Or.inl ((Fin.ext hi0 : i = ⟨0, hN⟩) ▸ hsi)
          · have := hq_ge i
            exact Or.inr ⟨by omega, Or.inr (Or.inr ⟨i, by omega, hsi⟩)⟩
      · rw [hit_last.2, hact]
        ext
        dsimp [q]
        rw [hcBot_val]
        omega
    have htail := tailCost_le (fun i : Fin N ↦ q i + 0 - i.val) (L - N)
      (fun i _ ↦ by have := hq_bound i; omega) (N - 1) le_rfl
    have hq0_le : q ⟨0, hN⟩ ≤ L - N := by
      have := hq_bound ⟨0, hN⟩
      dsimp at this
      omega
    calc (liftedTasepDigraph N L).edist (configA N L hN hNL.le) C_y
        ≤ (liftedTasepDigraph N L).edist (configA N L hN hNL.le) cTop +
            ((liftedTasepDigraph N L).edist cTop cBot + (liftedTasepDigraph N L).edist cBot C_y) :=
          (liftedTasepDigraph N L).edist_triangle _ _ _ |>.trans
            (add_le_add_right ((liftedTasepDigraph N L).edist_triangle _ _ _) _)
      _ ≤ ((N - 1 : ℕ) : ℕ∞) +
            (((tailCost (fun i : Fin N ↦ q i + 0 - i.val) (N - 1) : ℕ) : ℕ∞) +
              ((q ⟨0, hN⟩ : ℕ) : ℕ∞)) :=
          add_le_add htop_ed
            (add_le_add hchain (hC_eq ▸ liftedTasep_edist_forwardStep_iterate_le cBot (q ⟨0, hN⟩)))
      _ ≤ ((N * (L - N) + L : ℕ) : ℕ∞) := by
          norm_cast
          have hmul : (N - 1) * (L - N) + (L - N) = N * (L - N) := by
            calc (N - 1) * (L - N) + (L - N)
                = (N - 1) * (L - N) + 1 * (L - N) := by rw [Nat.one_mul]
              _ = (N - 1 + 1) * (L - N) := (Nat.add_mul (N - 1) 1 (L - N)).symm
              _ = N * (L - N) := by rw [Nat.sub_add_cancel hN]
          omega
  · intro hq₀_zero
    have hq_ge : ∀ i : Fin N, i.val + 1 ≤ q i + 1 := fun i ↦ by
      have := C_y.config.le_val_pos i
      dsimp [q]
      omega
    let s₀ : Fin L := ⟨L - 1, by omega⟩
    let cA' := shiftLiftedTasep s₀ (configA N L hN hNL.le)
    let cTop := stage3Config hNL le_rfl q hq_mono hq_lt (fun _ ↦ hq_last_all) hq_ge N hN le_rfl
    let cBot := stage3Config hNL le_rfl q hq_mono hq_lt (fun _ ↦ hq_last_all) hq_ge 1 le_rfl hN
    have hcA'_sites := mem_sites_configA_shift hN hNL
    have htop_ed : (liftedTasepDigraph N L).edist cA' cTop ≤ ((N - 1 : ℕ) : ℕ∞) := by
      rcases eq_or_ne N 1 with rfl | hN2
      · have heq : cA' = cTop := by
          apply LiftedTasepConfig.ext
          · apply SsepConfig.ext
            ext s
            dsimp only [cTop, stage3Config]
            rw [hcA'_sites, mem_stage3Sites_iff]
            refine ⟨?_, ?_⟩
            · rintro (h | h)
              · exact Or.inl ⟨rfl, h⟩
              · omega
            · rintro (⟨_, h⟩ | h | ⟨i, hi, _⟩)
              · exact Or.inl h
              · omega
              · have := i.isLt
                omega
          · ext
            change (0 + (L - 1)) % L = (L - 1 + 0) % L
            rw [zero_add, add_zero]
        rw [heq]
        simp
      · have hN2' : 2 ≤ N := by omega
        have hact0 : cA'.active = ⟨L - 1, by omega⟩ := by
          ext
          change (0 + (L - 1)) % L = L - 1
          rw [zero_add, Nat.mod_eq_of_lt (by omega)]
        have hnext0 : nextSite cA'.active = ⟨0, by omega⟩ := by
          rw [hact0]
          ext
          have h1 : (L - 1) + 1 = L := by omega
          change ((L - 1) + 1) % L = 0
          rw [h1, Nat.mod_self]
        have hmem0 : (⟨0, by omega⟩ : Fin L) ∈ cA'.config.sites := by
          rw [hcA'_sites]
          right
          dsimp
          omega
        let c1 : LiftedTasepConfig N L := ⟨cA'.config, ⟨0, by omega⟩, hmem0⟩
        have hc1_eq : forwardStep cA' = c1 := by
          rw [forwardStep_coe, forwardStepFun_of_mem (hnext0 ▸ hmem0)]
          exact LiftedTasepConfig.ext rfl hnext0
        have hit := forwardStep_iterate_blocked c1 (N - 2) (by dsimp [c1]; omega)
          (fun j hj ↦ by dsimp [c1]; rw [hcA'_sites]; right; dsimp; omega)
        have heq : forwardStep^[N - 1] cA' = cTop := by
          have hrew : N - 1 = (N - 2) + 1 := by omega
          rw [hrew, Function.iterate_succ_apply, hc1_eq]
          apply LiftedTasepConfig.ext
          · apply SsepConfig.ext
            rw [hit.1]
            ext s
            dsimp only [cTop, stage3Config, c1]
            rw [hcA'_sites, mem_stage3Sites_iff]
            refine ⟨?_, ?_⟩
            · rintro (h | h)
              · exact Or.inl ⟨rfl, h⟩
              · exact Or.inr (Or.inl (by omega))
            · rintro (⟨_, h⟩ | h | ⟨i, hi, _⟩)
              · exact Or.inl h
              · exact Or.inr (by omega)
              · have := i.isLt
                omega
          · rw [hit.2]
            ext
            change 0 + (N - 2) = (L - 1 + (N - 1)) % L
            rw [show L - 1 + (N - 1) = (N - 2) + L by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
            omega
        exact heq ▸ liftedTasep_edist_forwardStep_iterate_le cA' (N - 1)
    have hchain := edist_stage3Config_chain hN hNL le_rfl q hq_mono hq_lt
      (fun _ ↦ hq_last_all) hq_ge
    have hcBot_act : cBot.active = ⟨L - 1, by omega⟩ := by
      ext
      change (L - 1 + (1 - 1)) % L = L - 1
      rw [Nat.sub_self, add_zero, Nat.mod_eq_of_lt (by omega)]
    have hnext_bot : nextSite cBot.active = ⟨0, by omega⟩ := by
      rw [hcBot_act]
      ext
      have h1 : (L - 1) + 1 = L := by omega
      change ((L - 1) + 1) % L = 0
      rw [h1, Nat.mod_self]
    have hnot_bot : nextSite cBot.active ∉ cBot.config.sites := by
      rw [hnext_bot]
      change (⟨0, by omega⟩ : Fin L) ∉ stage3Sites N L 1 q 1
      rw [mem_stage3Sites_iff]
      dsimp
      push Not
      refine ⟨fun _ ↦ by omega, by omega, fun i him heq ↦ ?_⟩
      have hlt_q : q ⟨0, hN⟩ < q i := hq_mono (Fin.mk_lt_mk.mpr him)
      omega
    have hfb_bot := forwardStepFun_of_notMem hnot_bot
    have hC_eq : forwardStep cBot = C_y := by
      apply LiftedTasepConfig.ext
      · apply SsepConfig.ext
        rw [forwardStep_coe, hfb_bot.1, hnext_bot, hcBot_act]
        ext s
        have hcs : s ∈ cBot.config.sites ↔ s ∈ stage3Sites N L 1 q 1 := Iff.rfl
        have hs1 : (s = ⟨0, by omega⟩) ↔ s.val = 0 := Fin.ext_iff
        have hs2 : (s = ⟨L - 1, by omega⟩) ↔ s.val = L - 1 := Fin.ext_iff
        rw [Finset.mem_insert, Finset.mem_erase, ne_eq, hcs, mem_stage3Sites_iff, hrange, hs1, hs2]
        constructor
        · rintro (h | ⟨hne, ⟨_, h1⟩ | h2 | ⟨i, _, hsi⟩⟩)
          · exact ⟨⟨0, hN⟩, h.trans hq₀_zero.symm⟩
          · exact False.elim (hne h1)
          · omega
          · exact ⟨i, hsi⟩
        · rintro ⟨i, hsi⟩
          rcases eq_or_ne i.val 0 with hi0 | hi0
          · exact Or.inl (hq₀_zero ▸ ((Fin.ext hi0 : i = ⟨0, hN⟩) ▸ hsi))
          · exact Or.inr ⟨by have := hq_last_all i; omega, Or.inr (Or.inr ⟨i, by omega, hsi⟩)⟩
      · rw [forwardStep_coe, hfb_bot.2, hnext_bot, hact]
        ext
        exact hq₀_zero.symm
    have htail := tailCost_le (fun i : Fin N ↦ q i + 1 - i.val) (L - N)
      (fun i _ ↦ by have := hq_bound i; omega) (N - 1) le_rfl
    calc (liftedTasepDigraph N L).edist cA' C_y
        ≤ (liftedTasepDigraph N L).edist cA' cTop +
            ((liftedTasepDigraph N L).edist cTop cBot + (liftedTasepDigraph N L).edist cBot C_y) :=
          (liftedTasepDigraph N L).edist_triangle _ _ _ |>.trans
            (add_le_add_right ((liftedTasepDigraph N L).edist_triangle _ _ _) _)
      _ ≤ ((N - 1 : ℕ) : ℕ∞) +
            (((tailCost (fun i : Fin N ↦ q i + 1 - i.val) (N - 1) : ℕ) : ℕ∞) +
              ((1 : ℕ) : ℕ∞)) :=
          add_le_add htop_ed (add_le_add hchain (hC_eq ▸ liftedTasep_edist_forwardStep_le cBot))
      _ ≤ ((N * (L - N) + L : ℕ) : ℕ∞) := by
          norm_cast
          have hmul : (N - 1) * (L - N) ≤ N * (L - N) := Nat.mul_le_mul_right (L - N) (by omega)
          omega

/-- Concrete verification of the paper's `N = 5, L = 8` ancestor example (`.tex:825-828`):
for `y` with occupied sites `{1, 2, 3, 4, 6}` and pointer at `4`, its ancestor `C_y` has
occupied sites `{1, 2, 3, 4, 6}` and active backmost particle at `1`, reaching `y` in `3`
forward steps. -/
theorem liftedTasep_ancestor_witness_five_eight :
    let y : LiftedTasepConfig 5 8 := ⟨⟨{1, 2, 3, 4, 6}, by decide⟩, 4, by decide⟩
    let C_y : LiftedTasepConfig 5 8 := ⟨⟨{1, 2, 3, 4, 6}, by decide⟩, 1, by decide⟩
    C_y.active = C_y.config.pos ⟨0, by decide⟩ ∧
      forwardStep^[3] C_y = y ∧
      (liftedTasepDigraph 5 8).edist C_y y ≤ 3 := by
  intro y C_y
  have h1 : (1 : Fin 8) ≤ C_y.config.pos ⟨0, by decide⟩ := by
    have hmem : C_y.config.pos ⟨0, by decide⟩ ∈ ({1, 2, 3, 4, 6} : Finset (Fin 8)) :=
      C_y.config.pos_mem ⟨0, by decide⟩
    exact (by decide : ∀ s ∈ ({1, 2, 3, 4, 6} : Finset (Fin 8)), (1 : Fin 8) ≤ s) _ hmem
  have h2 : C_y.config.pos ⟨0, by decide⟩ ≤ (1 : Fin 8) := by
    obtain ⟨i, hi⟩ : (1 : Fin 8) ∈ Set.range C_y.config.pos :=
      C_y.config.range_pos ▸ (by decide : (1 : Fin 8) ∈ ({1, 2, 3, 4, 6} : Finset (Fin 8)))
    exact hi ▸ C_y.config.strictMono_pos.monotone (Fin.zero_le i)
  have hact : C_y.active = C_y.config.pos ⟨0, by decide⟩ := (le_antisymm h1 h2)
  have h3 : forwardStep^[3] C_y = y := by decide
  exact ⟨hact, h3, h3 ▸ liftedTasep_edist_forwardStep_iterate_le C_y 3⟩

end Papers.arxiv_2311_17346
