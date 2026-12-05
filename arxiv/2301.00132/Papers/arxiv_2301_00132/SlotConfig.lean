module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Mucciconi, Makiko Sasada, Tomohiro
   Sasamoto, Hayate Suda, "Relationships between two linearizations of the box-ball system:
   Kerov–Kirillov–Reshetikhin bijection and slot configuration", arXiv:2301.00132,
   https://arxiv.org/abs/2301.00132. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_00132.SolitonDefs

/-!
# Slot Configuration, Slot Counts, and Slot Decomposition

Defines the slot configuration `slotVal` ($\nu$), proves pointwise Seat-Slot equivalence, and
develops $k$-slots `isSlot`, `slotCount` ($\tilde{\xi}_k$), `slotPos` ($\tilde{s}_k$), and
`slotDecomp` ($\tilde{\zeta}_k$) with witnesses.
-/

@[expose] public section

namespace Papers.arxiv_2301_00132

/-- Slot configuration $\nu : \mathbb{N} \to \mathbb{N} \cup \{\infty\}$ (`ℕ∞`) of `(η, h)`. -/
noncomputable def slotVal (η : BBSConfig) (h : η.HasFiniteBalls) (x : ℕ) : ℕ∞ :=
  match (tsSolitons η h).find? (fun γ ↦ decide (x ∈ γ.sites)) with
  | none => ⊤
  | some γ => ((γ.coords.idxOf x % γ.size : ℕ) : ℕ∞)

theorem slotVal_def (η : BBSConfig) (h : η.HasFiniteBalls) (x : ℕ) :
    slotVal η h x = match (tsSolitons η h).find? (fun γ ↦ decide (x ∈ γ.sites)) with
      | none => ⊤
      | some γ => ((γ.coords.idxOf x % γ.size : ℕ) : ℕ∞) := rfl

@[simp, grind =] theorem slotVal_zero (η : BBSConfig) (h : η.HasFiniteBalls) :
    slotVal η h 0 = ⊤ := by
  rw [slotVal_def, List.find?_eq_none.mpr fun γ _ ↦ by simp [γ.zero_notMem_sites]]

theorem slotVal_of_mem_tsSolitons {η : BBSConfig} {h : η.HasFiniteBalls} {γ : Soliton} {x : ℕ}
    (hγ : γ ∈ tsSolitons η h) (hx : x ∈ γ.sites) :
    slotVal η h x = ((γ.coords.idxOf x % γ.size : ℕ) : ℕ∞) := by
  rw [slotVal_def]
  cases hfind : (tsSolitons η h).find? (fun γ' ↦ decide (x ∈ γ'.sites)) with
  | none => have hall := List.find?_eq_none.mp hfind γ hγ; simp [hx] at hall
  | some γ' =>
    have hx' := of_decide_eq_true
      (List.find?_some (p := fun g : Soliton ↦ decide (x ∈ g.sites)) hfind)
    have hγeq := eq_of_mem_tsSolitons_of_mem_sites (List.mem_of_find?_eq_some hfind) hγ hx' hx
    subst hγeq; rfl

theorem slotVal_coords_getElem {η : BBSConfig} {h : η.HasFiniteBalls} {γ : Soliton}
    (hγ : γ ∈ tsSolitons η h) {idx : ℕ} (hidx : idx < γ.coords.length) :
    slotVal η h γ.coords[idx] = ((idx % γ.size : ℕ) : ℕ∞) := by
  rw [slotVal_of_mem_tsSolitons hγ (Soliton.mem_coords.mp (List.getElem_mem hidx)),
    γ.idxOf_coords_getElem hidx]

theorem slotVal_lt_size_of_mem_tsSolitons {η : BBSConfig} {h : η.HasFiniteBalls} {γ : Soliton}
    {x : ℕ} (hγ : γ ∈ tsSolitons η h) (hx : x ∈ γ.sites) : slotVal η h x < (γ.size : ℕ∞) := by
  rw [slotVal_of_mem_tsSolitons hγ hx, ENat.natCast_lt_natCast]; exact Nat.mod_lt _ γ.one_le_size

/-- Record characterization via `slotVal`: for `x ≥ 1`, `isRecord η x = true` iff
`slotVal η h x = ⊤`. -/
theorem isRecord_iff_slotVal_eq_top {η : BBSConfig} (h : η.HasFiniteBalls) {x : ℕ} (hx : 1 ≤ x) :
    isRecord η x = true ↔ slotVal η h x = ⊤ := by
  rw [isRecord_eq_true_iff_forall_notMem_tsSolitons h hx, slotVal_def]
  cases hfind : (tsSolitons η h).find? (fun γ ↦ decide (x ∈ γ.sites)) with
  | none => simp only [iff_true]; intro γ hγ; simpa using List.find?_eq_none.mp hfind γ hγ
  | some γ =>
    simp only [ENat.natCast_ne_top, iff_false, not_forall, Decidable.not_not]
    exact ⟨γ, List.mem_of_find?_eq_some hfind,
      of_decide_eq_true (List.find?_some (p := fun g : Soliton ↦ decide (x ∈ g.sites)) hfind)⟩

theorem slotVal_inside_firstSoliton {η : BBSConfig} (h : η.HasFiniteBalls)
    (hpos : 0 < η.totalBalls h) {l : ℕ} (hl1 : 1 ≤ l) (hlk : l ≤ firstSolitonSize η h) :
    slotVal η h (firstSolitonStart η h + l - 1) = ((l - 1 : ℕ) : ℕ∞) ∧
      slotVal η h (firstSolitonStart η h + firstSolitonSize η h + l - 1) = ((l - 1 : ℕ) : ℕ∞) := by
  let γ₀ := Soliton.ofIcc (firstSolitonStart η h) (firstSolitonSize η h)
    (firstSolitonStart_one_le h hpos) (firstSolitonSize_one_le h hpos)
  have hγ₀ : γ₀ ∈ tsSolitons η h := by
    rw [tsSolitons_of_totalBalls_pos h hpos]; exact List.mem_cons_self
  have hlen1 : l - 1 < γ₀.coords.length := by rw [γ₀.length_coords, Soliton.ofIcc_size]; omega
  have hlen2 : firstSolitonSize η h + (l - 1) < γ₀.coords.length := by
    rw [γ₀.length_coords, Soliton.ofIcc_size]; omega
  have hc1 : γ₀.coords[l - 1] = firstSolitonStart η h + l - 1 := by
    simp only [γ₀, Soliton.coords_ofIcc, List.getElem_range']; omega
  have hc2 : γ₀.coords[firstSolitonSize η h + (l - 1)] =
      firstSolitonStart η h + firstSolitonSize η h + l - 1 := by
    simp only [γ₀, Soliton.coords_ofIcc, List.getElem_range']; omega
  exact ⟨by rw [← hc1, slotVal_coords_getElem hγ₀ hlen1, Soliton.ofIcc_size,
      Nat.mod_eq_of_lt (by omega : l - 1 < firstSolitonSize η h)],
    by rw [← hc2, slotVal_coords_getElem hγ₀ hlen2, Soliton.ofIcc_size, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega : l - 1 < firstSolitonSize η h)]⟩

/-- Slot invariance under splicing out the leftmost connected soliton `(a, k)`. -/
theorem slotVal_spliceOut_eq {η : BBSConfig} (h : η.HasFiniteBalls) (hpos : 0 < η.totalBalls h)
    {z : ℕ} (hz : 1 ≤ z) :
    slotVal (spliceOut η (firstSolitonStart η h) (2 * firstSolitonSize η h))
      (h.spliceOut (firstSolitonStart η h) (2 * firstSolitonSize η h)) z =
      slotVal η h (liftSite (firstSolitonStart η h) (2 * firstSolitonSize η h) z) := by
  let a := firstSolitonStart η h; let k := firstSolitonSize η h
  let η' := spliceOut η a (2 * k); let h' := h.spliceOut a (2 * k)
  by_cases hrec : isRecord η' z = true
  · have hrec_eta : isRecord η (liftSite a (2 * k) z) = true := by
      rwa [← isRecord_spliceOut_eq h hpos hz]
    rw [(isRecord_iff_slotVal_eq_top h' hz).mp hrec,
      (isRecord_iff_slotVal_eq_top h (one_le_liftSite hz)).mp hrec_eta]
  · obtain ⟨γ', ⟨hγ', hzγ'⟩, _⟩ :=
      (isRecord_eq_false_iff_existsUnique_tsSolitons h' hz).mp (Bool.eq_false_iff.mpr hrec)
    obtain ⟨idx, hidx, hz_eq⟩ := List.getElem_of_mem (Soliton.mem_coords.mpr hzγ')
    have hγ_mem : γ'.lift a (2 * k) ∈ tsSolitons η h := by
      rw [tsSolitons_of_totalBalls_pos h hpos]
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨γ', hγ', rfl⟩)
    have hidx_l : idx < (γ'.lift a (2 * k)).coords.length := by
      rw [Soliton.length_coords, Soliton.lift_size, ← γ'.length_coords]; exact hidx
    have hcoord_l : (γ'.lift a (2 * k)).coords[idx] = liftSite a (2 * k) z := by
      simp [Soliton.coords_lift, hz_eq]
    rw [← hz_eq, slotVal_coords_getElem hγ' hidx, hz_eq, ← hcoord_l,
      slotVal_coords_getElem hγ_mem hidx_l, Soliton.lift_size]

/-- Pointwise seat-slot equivalence: for `η ∈ Ω_{<∞}`, `k ≥ 1`, and `x ≥ 1`, `x` is a
`(k, ↑)`- or `(k, ↓)`-seat iff `slotVal η h x = k - 1`. -/
theorem isSeat_or_iff_slotVal_eq {η : BBSConfig} (h : η.HasFiniteBalls) {k x : ℕ}
    (hk : 1 ≤ k) (hx : 1 ≤ x) :
    (isSeat k .up η x = true ∨ isSeat k .down η x = true) ↔
      slotVal η h x = ((k - 1 : ℕ) : ℕ∞) :=
  tsSolitons_induction (P := fun η₀ h₀ ↦
      ∀ x, 1 ≤ x → ((isSeat k .up η₀ x = true ∨ isSeat k .down η₀ x = true) ↔
        slotVal η₀ h₀ x = ((k - 1 : ℕ) : ℕ∞)))
    (fun η₀ h₀ hz x hx ↦ by
      have hrec : isRecord η₀ x = true := by
        rw [isRecord_eq_true_iff_forall_notMem_tsSolitons h₀ hx,
          tsSolitons_of_totalBalls_eq_zero h₀ hz]; simp
      rw [(isRecord_iff_slotVal_eq_top h₀ hx).mp hrec]
      simp only [ENat.top_ne_natCast, iff_false, not_or]
      exact ⟨fun hu ↦ Bool.false_ne_true ((not_isRecord_of_isSeat hu).symm.trans hrec),
        fun hd ↦ Bool.false_ne_true ((not_isRecord_of_isSeat hd).symm.trans hrec)⟩)
    (fun η₀ h₀ hpos ih x hx ↦ by
      let a := firstSolitonStart η₀ h₀; let r := firstSolitonSize η₀ h₀
      have ha1 := firstSolitonStart_one_le h₀ hpos
      by_cases hx_in : x ∈ Finset.Icc a (a + 2 * r - 1)
      · rw [Finset.mem_Icc] at hx_in
        have hstep_seat : ∀ {l σ₀} (_hl1 : 1 ≤ l),
            isSeat l σ₀ η₀ x = true → slotVal η₀ h₀ x = ((l - 1 : ℕ) : ℕ∞) →
            ((isSeat k .up η₀ x = true ∨ isSeat k .down η₀ x = true) ↔
              slotVal η₀ h₀ x = ((k - 1 : ℕ) : ℕ∞)) := fun {l σ₀} _ hσ₀ hslot ↦ by
          rw [hslot, ENat.natCast_inj]; refine ⟨?_, fun hkl ↦ ?_⟩
          · rintro (hu | hd)
            · have := (isSeat_unique hu hσ₀).1; omega
            · have := (isSeat_unique hd hσ₀).1; omega
          · have hk_eq : k = l := by omega
            cases σ₀ <;> [exact Or.inl (hk_eq ▸ hσ₀); exact Or.inr (hk_eq ▸ hσ₀)]
        by_cases hxhalf : x ≤ a + r - 1
        · let l := x - a + 1; have hl1 : 1 ≤ l := (by omega); have hlr : l ≤ r := (by omega)
          have hx_eq : a + l - 1 = x := by omega
          exact hstep_seat hl1 (hx_eq ▸ (isSeat_inside_firstSoliton h₀ hpos hl1 hlr).1)
            (hx_eq ▸ (slotVal_inside_firstSoliton h₀ hpos hl1 hlr).1)
        · let l := x - (a + r) + 1; have hl1 : 1 ≤ l := (by omega); have hlr : l ≤ r := (by omega)
          have hx_eq : a + r + l - 1 = x := by omega
          exact hstep_seat hl1 (hx_eq ▸ (isSeat_inside_firstSoliton h₀ hpos hl1 hlr).2)
            (hx_eq ▸ (slotVal_inside_firstSoliton h₀ hpos hl1 hlr).2)
      · obtain ⟨y, hy1, hxy⟩ := exists_liftSite_eq_of_notMem_Icc ha1 hx hx_in
        rw [← hxy, ← isSeat_spliceOut_eq h₀ hpos k .up hy1,
          ← isSeat_spliceOut_eq h₀ hpos k .down hy1, ← slotVal_spliceOut_eq h₀ hpos hy1]
        exact ih y hy1)
    η h x hx

/-! ### 5. Slot Counts, Slot Positions, and Slot Decomposition -/

/-- Predicate that lattice site `x` is a $k$-slot ($\nu(x) \ge k$). -/
def isSlot (k : ℕ) (η : BBSConfig) (h : η.HasFiniteBalls) (x : ℕ) : Prop :=
  (k : ℕ∞) ≤ slotVal η h x

theorem isSlot_def (k : ℕ) (η : BBSConfig) (h : η.HasFiniteBalls) (x : ℕ) :
    isSlot k η h x = ((k : ℕ∞) ≤ slotVal η h x) := rfl
@[simp, grind =] theorem isSlot_iff {k : ℕ} {η : BBSConfig} {h : η.HasFiniteBalls} {x : ℕ} :
    isSlot k η h x ↔ (k : ℕ∞) ≤ slotVal η h x := Iff.rfl
theorem isSlot_zero_site (k : ℕ) {η : BBSConfig} (h : η.HasFiniteBalls) : isSlot k η h 0 := by simp
theorem isSlot_zero_level {η : BBSConfig} (h : η.HasFiniteBalls) (x : ℕ) : isSlot 0 η h x := by simp
theorem isSlot_anti {j k : ℕ} (hjk : j ≤ k) {η : BBSConfig} {h : η.HasFiniteBalls} {x : ℕ}
    (hs : isSlot k η h x) : isSlot j η h x := le_trans (ENat.natCast_le_natCast.mpr hjk) hs
theorem isSlot_of_isRecord (k : ℕ) {η : BBSConfig} (h : η.HasFiniteBalls) {x : ℕ}
    (hrec : isRecord η x = true) : isSlot k η h x := by
  cases x with
  | zero => exact isSlot_zero_site k h
  | succ y => rw [isSlot_iff, (isRecord_iff_slotVal_eq_top h (by omega)).mp hrec]; exact le_top

/-- Cumulative count $\tilde{\xi}_k(x) = \sum_{y=1}^x \mathbf{1}_{\{\nu(y) \ge k\}}$. -/
noncomputable def slotCount (k : ℕ) (η : BBSConfig) (h : η.HasFiniteBalls) (x : ℕ) : ℕ :=
  ∑ y ∈ Finset.Icc 1 x, if (k : ℕ∞) ≤ slotVal η h y then 1 else 0

theorem slotCount_def (k : ℕ) (η : BBSConfig) (h : η.HasFiniteBalls) (x : ℕ) :
    slotCount k η h x = ∑ y ∈ Finset.Icc 1 x, if (k : ℕ∞) ≤ slotVal η h y then 1 else 0 := rfl
@[simp, grind =] theorem slotCount_zero (k : ℕ) (η : BBSConfig) (h : η.HasFiniteBalls) :
    slotCount k η h 0 = 0 := by simp [slotCount_def]
@[simp, grind =] theorem slotCount_succ (k : ℕ) (η : BBSConfig) (h : η.HasFiniteBalls) (x : ℕ) :
    slotCount k η h (x + 1) =
      slotCount k η h x + if (k : ℕ∞) ≤ slotVal η h (x + 1) then 1 else 0 := by
  rw [slotCount_def, slotCount_def, Finset.sum_Icc_succ_top (by omega)]
theorem slotCount_mono (k : ℕ) {η : BBSConfig} (h : η.HasFiniteBalls) :
    Monotone (slotCount k η h) := monotone_nat_of_le_succ fun x ↦ by rw [slotCount_succ]; omega
theorem slotCount_succ_le (k : ℕ) {η : BBSConfig} (h : η.HasFiniteBalls) (x : ℕ) :
    slotCount k η h (x + 1) ≤ slotCount k η h x + 1 := by rw [slotCount_succ]; split_ifs <;> omega

/-- Surjectivity of `slotCount k η h` onto `ℕ` for every `η ∈ Ω_{<∞}`. -/
theorem exists_slotCount_eq (k i : ℕ) {η : BBSConfig} (h : η.HasFiniteBalls) :
    ∃ x, slotCount k η h x = i := by
  induction i with
  | zero => exact ⟨0, slotCount_zero k η h⟩
  | succ i ih =>
    obtain ⟨x₀, hx₀⟩ := ih
    obtain ⟨x₁, ⟨hx₁_pos, hx₁_rec⟩, _⟩ :=
      (BBSConfig.hasInfinitelyManyRecords_iff.mp h.hasInfinitelyManyRecords).exists_gt x₀
    have hge : i + 1 ≤ slotCount k η h x₁ := by
      obtain ⟨y₁, rfl⟩ := Nat.exists_eq_add_of_le' hx₁_pos
      have hm := slotCount_mono k h (by omega : x₀ ≤ y₁)
      have hs : (k : ℕ∞) ≤ slotVal η h (y₁ + 1) := isSlot_of_isRecord k h hx₁_rec
      rw [slotCount_succ, hx₀] at *; simp only [hs, ↓reduceIte]; omega
    let S := {x : ℕ | i + 1 ≤ slotCount k η h x}; let x := sInf S
    have hx_mem : i + 1 ≤ slotCount k η h x := Nat.sInf_mem (⟨x₁, hge⟩ : S.Nonempty)
    have hx_pos : 1 ≤ x := by
      by_contra h0; have h0m := (by omega : x = 0) ▸ hx_mem; rw [slotCount_zero] at h0m; omega
    have hprev : ¬ i + 1 ≤ slotCount k η h (x - 1) := fun hp ↦ by
      have := Nat.sInf_le (s := S) hp; omega
    have hstep := slotCount_succ_le k h (x - 1)
    rw [show x - 1 + 1 = x by omega] at hstep; exact ⟨x, by omega⟩

/-- Position $\tilde{s}_k(i) = \min \{x \mid \tilde{\xi}_k(x) = i\}$ of the $i$-th $k$-slot. -/
noncomputable def slotPos (k i : ℕ) (η : BBSConfig) (h : η.HasFiniteBalls) : ℕ :=
  sInf {x : ℕ | slotCount k η h x = i}

theorem slotPos_def (k i : ℕ) (η : BBSConfig) (h : η.HasFiniteBalls) :
    slotPos k i η h = sInf {x : ℕ | slotCount k η h x = i} := rfl
@[simp, grind =] theorem slotPos_zero (k : ℕ) (η : BBSConfig) (h : η.HasFiniteBalls) :
    slotPos k 0 η h = 0 := by
  rw [slotPos_def]
  exact Nat.eq_zero_of_le_zero (Nat.sInf_le (s := {x : ℕ | slotCount k η h x = 0})
    (slotCount_zero k η h))
@[simp, grind =] theorem slotCount_slotPos (k i : ℕ) {η : BBSConfig} (h : η.HasFiniteBalls) :
    slotCount k η h (slotPos k i η h) = i :=
  Nat.sInf_mem (s := {x : ℕ | slotCount k η h x = i}) (exists_slotCount_eq k i h)
theorem slotPos_le_of_slotCount_eq {k i x : ℕ} {η : BBSConfig} (h : η.HasFiniteBalls)
    (hx : slotCount k η h x = i) : slotPos k i η h ≤ x :=
  Nat.sInf_le (s := {y : ℕ | slotCount k η h y = i}) hx

theorem slotPos_strictMono (k : ℕ) {η : BBSConfig} (h : η.HasFiniteBalls) :
    StrictMono (fun i ↦ slotPos k i η h) := fun _ _ hij ↦ by
  by_contra hnot; have hm := slotCount_mono k h (not_lt.mp hnot)
  rw [slotCount_slotPos, slotCount_slotPos] at hm; omega

theorem slotVal_slotPos_ge (k i : ℕ) {η : BBSConfig} (h : η.HasFiniteBalls) :
    (k : ℕ∞) ≤ slotVal η h (slotPos k i η h) := by
  cases i with
  | zero => rw [slotPos_zero, slotVal_zero]; exact le_top
  | succ i =>
    have hpos : 1 ≤ slotPos k (i + 1) η h := by
      have hlt : slotPos k 0 η h < slotPos k (i + 1) η h :=
        slotPos_strictMono k h (Nat.zero_lt_succ i)
      rw [slotPos_zero] at hlt; omega
    obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le' hpos
    have hcur := slotCount_slotPos k (i + 1) h
    have hpne : slotCount k η h y ≠ i + 1 := fun heq ↦ by
      have := slotPos_le_of_slotCount_eq h heq; omega
    have hm := slotCount_mono k h (by omega : y ≤ slotPos k (i + 1) η h)
    rw [hy, slotCount_succ] at hcur; split_ifs at hcur with hs
    · exact hy ▸ hs
    · rw [hy] at hm; omega

theorem slotCount_eq_iff_slotPos {k i x : ℕ} {η : BBSConfig} (h : η.HasFiniteBalls) :
    slotCount k η h x = i ↔ slotPos k i η h ≤ x ∧ x < slotPos k (i + 1) η h := by
  constructor
  · intro hx; refine ⟨slotPos_le_of_slotCount_eq h hx, ?_⟩
    by_contra hnot; have hm := slotCount_mono k h (not_lt.mp hnot)
    rw [slotCount_slotPos, hx] at hm; omega
  · rintro ⟨hle, hlt⟩
    have hge : i ≤ slotCount k η h x := by
      have hm := slotCount_mono k h hle; rwa [slotCount_slotPos] at hm
    by_contra hne; let S := {y : ℕ | i + 1 ≤ slotCount k η h y}; set y := sInf S
    have hxS : x ∈ S := by dsimp [S]; omega
    have hy_mem : i + 1 ≤ slotCount k η h y := Nat.sInf_mem (s := S) ⟨x, hxS⟩
    have hy_pos : 1 ≤ y := by
      by_contra h0; have h0m := (by omega : y = 0) ▸ hy_mem; rw [slotCount_zero] at h0m; omega
    have hp : ¬ i + 1 ≤ slotCount k η h (y - 1) := fun hp' ↦ by
      have := Nat.sInf_le (s := S) hp'; omega
    have hstep := slotCount_succ_le k h (y - 1); rw [show y - 1 + 1 = y by omega] at hstep
    have := slotPos_le_of_slotCount_eq h (by omega : slotCount k η h y = i + 1)
    have := Nat.sInf_le (s := S) hxS; omega

theorem slotVal_lt_of_gt_slotPos_of_lt_slotPos {k i y : ℕ} {η : BBSConfig}
    (h : η.HasFiniteBalls) (hy1 : slotPos k i η h < y) (hy2 : y < slotPos k (i + 1) η h) :
    slotVal η h y < (k : ℕ∞) := by
  obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ y)
  have hz := (slotCount_eq_iff_slotPos (k := k) (i := i) (x := z) h).mpr ⟨by omega, by omega⟩
  have hzs := (slotCount_eq_iff_slotPos (k := k) (i := i) h).mpr ⟨by omega, hy2⟩
  rw [slotCount_succ, hz] at hzs
  by_contra hge; simp only [not_lt.mp hge, ↓reduceIte] at hzs; omega

/-- Slot decomposition $\tilde{\zeta}_k(i)$: $k$-solitons appended to the $i$-th $k$-slot. -/
noncomputable def slotDecomp (k : ℕ) (η : BBSConfig) (h : η.HasFiniteBalls) (i : ℕ) : ℕ :=
  ((tsSolitons η h).filter (fun γ ↦
    decide (γ.size = k ∧ ∀ z ∈ γ.sites, slotPos k i η h ≤ z ∧ z < slotPos k (i + 1) η h))).length

theorem slotDecomp_def (k : ℕ) (η : BBSConfig) (h : η.HasFiniteBalls) (i : ℕ) :
    slotDecomp k η h i = ((tsSolitons η h).filter (fun γ ↦ decide (γ.size = k ∧
      ∀ z ∈ γ.sites, slotPos k i η h ≤ z ∧ z < slotPos k (i + 1) η h))).length := rfl

/-- Integer-indexed extension of `slotDecomp`, vanishing for `i < 0`. -/
noncomputable def slotDecompInt (k : ℕ) (η : BBSConfig) (h : η.HasFiniteBalls) (i : ℤ) : ℕ :=
  if i < 0 then 0 else slotDecomp k η h i.toNat

theorem slotDecompInt_def (k : ℕ) (η : BBSConfig) (h : η.HasFiniteBalls) (i : ℤ) :
    slotDecompInt k η h i = if i < 0 then 0 else slotDecomp k η h i.toNat := rfl
@[simp, grind =] theorem slotDecompInt_natCast (k : ℕ) (η : BBSConfig) (h : η.HasFiniteBalls)
    (i : ℕ) : slotDecompInt k η h (i : ℤ) = slotDecomp k η h i := by simp [slotDecompInt_def]
theorem slotDecompInt_of_neg (k : ℕ) (η : BBSConfig) (h : η.HasFiniteBalls) {i : ℤ}
    (hi : i < 0) : slotDecompInt k η h i = 0 := by simp [slotDecompInt_def, hi]

/-! ### 6. Concrete Non-Vacuity and Counterexample Witnesses -/

/-- Contiguous single-$k$-soliton configuration $1^{\otimes k} 0^\infty$ occupying `[1, k]`. -/
def singleSolitonConfig (k : ℕ) : BBSConfig := fun x ↦ decide (1 ≤ x ∧ x ≤ k)

theorem singleSolitonConfig_def (k x : ℕ) : singleSolitonConfig k x = decide (1 ≤ x ∧ x ≤ k) := rfl
@[simp, grind =] theorem singleSolitonConfig_apply (k x : ℕ) :
    singleSolitonConfig k x = decide (1 ≤ x ∧ x ≤ k) := rfl

theorem hasFiniteBalls_singleSolitonConfig (k : ℕ) : (singleSolitonConfig k).HasFiniteBalls :=
  BBSConfig.HasFiniteBalls.exists_forall_gt_eq_false.mpr ⟨k, fun _ hx ↦ by
    simp only [singleSolitonConfig_apply, decide_eq_false_iff_not]; omega⟩

/-- Shifted $2$-soliton $\eta = 0011000\dots$ separating `IsVerbatimTSRun` from
`IsConnectedSolitonRun` at `(a, k) = (1, 2)`. -/
def leadingZeroTwoSolitonConfig : BBSConfig := fun x ↦ decide (x = 3 ∨ x = 4)

theorem leadingZeroTwoSolitonConfig_def (x : ℕ) :
    leadingZeroTwoSolitonConfig x = decide (x = 3 ∨ x = 4) := rfl
@[simp, grind =] theorem leadingZeroTwoSolitonConfig_apply (x : ℕ) :
    leadingZeroTwoSolitonConfig x = decide (x = 3 ∨ x = 4) := rfl

theorem connectedSolitonRun_witnesses :
    IsConnectedSolitonRun (singleSolitonConfig 2) 1 2 ∧
      ¬ IsConnectedSolitonRun emptyConfig 1 2 ∧
      IsVerbatimTSRun leadingZeroTwoSolitonConfig 1 2 ∧
      ¬ IsConnectedSolitonRun leadingZeroTwoSolitonConfig 1 2 ∧
      IsConnectedSolitonRun leadingZeroTwoSolitonConfig 3 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [isConnectedSolitonRun_iff]
    refine ⟨le_rfl, by omega, by decide, Or.inl rfl, ?_, ?_⟩ <;> decide
  · rw [isConnectedSolitonRun_iff]; rintro ⟨_, _, hg, _⟩; exact hg ⟨rfl, rfl⟩
  · rw [isVerbatimTSRun_iff]; refine ⟨le_rfl, by omega, Or.inl rfl, ?_, ?_⟩ <;> decide
  · rw [isConnectedSolitonRun_iff]; rintro ⟨_, _, hg, _⟩; exact hg ⟨rfl, by decide⟩
  · rw [isConnectedSolitonRun_iff]
    refine ⟨by omega, by omega, by decide, Or.inr (by decide), ?_, ?_⟩ <;> decide

theorem slot_empty_vs_singleSoliton_witnesses :
    tsSolitons emptyConfig hasFiniteBalls_emptyConfig = [] ∧
      isSlot 2 emptyConfig hasFiniteBalls_emptyConfig 1 ∧
      slotDecomp 2 emptyConfig hasFiniteBalls_emptyConfig 0 = 0 ∧
      ¬ isSlot 2 (singleSolitonConfig 2) (hasFiniteBalls_singleSolitonConfig 2) 1 ∧
      isSlot 2 (singleSolitonConfig 2) (hasFiniteBalls_singleSolitonConfig 2) 5 ∧
      slotDecomp 2 (singleSolitonConfig 2) (hasFiniteBalls_singleSolitonConfig 2) 0 = 1 := by
  have hempty_tot :=
    (totalBalls_eq_zero_iff_forall_false hasFiniteBalls_emptyConfig).mpr fun _ _ ↦ rfl
  have hts_empty := tsSolitons_of_totalBalls_eq_zero hasFiniteBalls_emptyConfig hempty_tot
  let h2 := hasFiniteBalls_singleSolitonConfig 2
  have hrun2 := connectedSolitonRun_witnesses.1
  have htot2 : (singleSolitonConfig 2).totalBalls h2 = 2 := by
    rw [BBSConfig.totalBalls_eq_sum_Icc h2 (X := 2) (fun x hx ↦ by simp; omega)]; decide
  have hpos2 : 0 < (singleSolitonConfig 2).totalBalls h2 := by omega
  have ha2 : firstSolitonStart (singleSolitonConfig 2) h2 = 1 := by
    have := firstSolitonStart_le h2 hrun2; have := firstSolitonStart_one_le h2 hpos2; omega
  have hk2 : firstSolitonSize (singleSolitonConfig 2) h2 = 2 :=
    (firstSolitonSize_unique h2 (ha2.symm ▸ hrun2)).symm
  have hts2 : tsSolitons (singleSolitonConfig 2) h2 = [Soliton.ofIcc 1 2 le_rfl (by omega)] := by
    rw [tsSolitons_of_totalBalls_pos h2 hpos2]
    have := totalBalls_spliceOut_firstSoliton h2 hpos2
    rw [tsSolitons_of_totalBalls_eq_zero _ (by omega), List.map_nil]
    congr 1; ext x; simp [ha2, hk2]
  have hsl1 : ¬ isSlot 2 (singleSolitonConfig 2) h2 1 := by
    rw [isSlot_iff]
    have hsl := (slotVal_inside_firstSoliton h2 hpos2 (l := 1) le_rfl (by rw [hk2]; omega)).1
    rw [ha2] at hsl; simp [hsl]
  have hgt4 : 4 < slotPos 2 1 (singleSolitonConfig 2) h2 := by
    by_contra hle
    have hp1 : 1 ≤ slotPos 2 1 (singleSolitonConfig 2) h2 := by
      have hlt : slotPos 2 0 (singleSolitonConfig 2) h2 <
          slotPos 2 1 (singleSolitonConfig 2) h2 := slotPos_strictMono 2 h2 Nat.zero_lt_one
      rw [slotPos_zero] at hlt; omega
    have hlt := slotVal_lt_size_of_mem_tsSolitons (x := slotPos 2 1 (singleSolitonConfig 2) h2)
      (hts2 ▸ List.mem_cons_self) (by rw [Soliton.ofIcc_sites, Finset.mem_Icc]; omega)
    rw [Soliton.ofIcc_size] at hlt; exact not_le_of_gt hlt (slotVal_slotPos_ge 2 1 h2)
  have hsd2 : slotDecomp 2 (singleSolitonConfig 2) h2 0 = 1 := by
    rw [slotDecomp_def, hts2, slotPos_zero]
    have hp : (Soliton.ofIcc 1 2 le_rfl (by omega)).size = 2 ∧
        ∀ z ∈ (Soliton.ofIcc 1 2 le_rfl (by omega)).sites,
          0 ≤ z ∧ z < slotPos 2 (0 + 1) (singleSolitonConfig 2) h2 :=
      ⟨rfl, fun z hz ↦ ⟨Nat.zero_le z, by
        rw [Soliton.ofIcc_sites, Finset.mem_Icc] at hz; change z < slotPos 2 1 _ _; omega⟩⟩
    simp only [List.filter_cons, decide_eq_true hp, ↓reduceIte, List.filter_nil,
      List.length_singleton]
  exact ⟨hts_empty, isSlot_of_isRecord 2 hasFiniteBalls_emptyConfig (by simp [isRecord_succ]),
    by rw [slotDecomp_def, hts_empty]; rfl, hsl1, isSlot_of_isRecord 2 h2 (by decide), hsd2⟩


/-- Pointwise characterization of `slotPos` via strict jump of `slotCount`. -/
theorem slotPos_eq_of_slotCount {k i x : ℕ} {η : BBSConfig} (h : η.HasFiniteBalls)
    (hx1 : 1 ≤ x) (hprev : slotCount k η h (x - 1) < i) (hcur : slotCount k η h x = i) :
    slotPos k i η h = x := by
  have hle : slotPos k i η h ≤ x := slotPos_le_of_slotCount_eq h hcur
  by_contra hne
  have hm := slotCount_mono k h (by omega : slotPos k i η h ≤ x - 1)
  rw [slotCount_slotPos] at hm; omega

/-- Equivalence of interval-containment and index-equality soliton filters. -/
theorem soliton_slot_filter_eq {η : BBSConfig} (h : η.HasFiniteBalls) {γ : Soliton}
    {a b i₀ lo hi : ℕ} (ha : a ∈ γ.sites) (hb : b ∈ γ.sites)
    (hlo : slotPos γ.size i₀ η h = lo) (hhi : slotPos γ.size (i₀ + 1) η h = hi)
    (hsub : ∀ z ∈ γ.sites, lo ≤ z ∧ z < hi) (k i : ℕ) :
    decide (γ.size = k ∧ ∀ z ∈ γ.sites,
        slotPos k i η h ≤ z ∧ z < slotPos k (i + 1) η h) =
      decide (γ.size = k ∧ i = i₀) := by
  rw [decide_eq_decide]
  refine ⟨fun ⟨hsz, hall⟩ ↦ ⟨hsz, ?_⟩, fun ⟨hsz, hi_eq⟩ ↦ ⟨hsz, ?_⟩⟩
  · subst hsz
    have ha' := (hall a ha).2; have hb' := (hall b hb).1
    have hab := hsub a ha; have hbb := hsub b hb
    have hge : i₀ ≤ i := by
      by_contra hlt
      have hm := (slotPos_strictMono γ.size h).monotone (by omega : i + 1 ≤ i₀); omega
    have hle : i ≤ i₀ := by
      by_contra hgt
      have hm := (slotPos_strictMono γ.size h).monotone (by omega : i₀ + 1 ≤ i); omega
    omega
  · subst hsz; subst hi_eq; rw [hlo, hhi]; exact hsub

end Papers.arxiv_2301_00132
