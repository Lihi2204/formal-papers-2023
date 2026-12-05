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

public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2301_00132.CarrierInvariants

/-!
# Block Splicing and Connected Soliton Run Detection

Defines block deletion `spliceOut`, site lifting `liftSite`, connected soliton runs
`IsConnectedSolitonRun` (and Appendix A verbatim `IsVerbatimTSRun`), and leftmost soliton
parameters `firstSolitonStart` and `firstSolitonSize`.
-/

@[expose] public section

namespace Papers.arxiv_2301_00132

/-! ### 1. Block Splicing and Site Lifting -/

/-- Configuration obtained by deleting `[a, a + len - 1]` from `η` (`false` at `0`). -/
def spliceOut (η : BBSConfig) (a len : ℕ) : BBSConfig :=
  fun y ↦ if y = 0 then false else if y < a then η y else η (y + len)

theorem spliceOut_def (η : BBSConfig) (a len : ℕ) :
    spliceOut η a len = fun y ↦ if y = 0 then false else if y < a then η y else η (y + len) := rfl
@[simp, grind =] theorem spliceOut_zero (η : BBSConfig) (a len : ℕ) :
    spliceOut η a len 0 = false := rfl
theorem spliceOut_of_lt {η : BBSConfig} {a len y : ℕ} (hy0 : 1 ≤ y) (hya : y < a) :
    spliceOut η a len y = η y := by simp [spliceOut_def, show y ≠ 0 by omega, hya]
theorem spliceOut_of_ge {η : BBSConfig} {a len y : ℕ} (hy0 : 1 ≤ y) (hya : a ≤ y) :
    spliceOut η a len y = η (y + len) := by
  simp [spliceOut_def, show y ≠ 0 by omega, not_lt.mpr hya]

/-- Order-preserving site lift mapping indices of `spliceOut η a len` back to `η`. -/
def liftSite (a len y : ℕ) : ℕ := if y < a then y else y + len

theorem liftSite_def (a len y : ℕ) : liftSite a len y = if y < a then y else y + len := rfl
@[simp, grind =] theorem liftSite_zero_len (a y : ℕ) : liftSite a 0 y = y := by simp [liftSite_def]
theorem liftSite_of_lt {a len y : ℕ} (hy : y < a) : liftSite a len y = y := by
  simp [liftSite_def, hy]
theorem liftSite_of_ge {a len y : ℕ} (hy : a ≤ y) : liftSite a len y = y + len := by
  simp [liftSite_def, not_lt.mpr hy]

/-- On positive sites `y ≥ 1`, `spliceOut η a len y` evaluates `η` at `liftSite a len y`. -/
theorem spliceOut_eq_eta_liftSite {η : BBSConfig} {a len y : ℕ} (hy : 1 ≤ y) :
    spliceOut η a len y = η (liftSite a len y) := by
  simp only [spliceOut_def, liftSite_def, show y ≠ 0 by omega, ↓reduceIte]; split_ifs <;> rfl

/-- `liftSite a len` is strictly increasing on `ℕ`. -/
theorem strictMono_liftSite (a len : ℕ) : StrictMono (liftSite a len) := fun _ _ _ ↦ by
  simp only [liftSite_def]; split_ifs <;> omega
/-- `liftSite a len` is injective on `ℕ`. -/
theorem injective_liftSite (a len : ℕ) : Function.Injective (liftSite a len) :=
  (strictMono_liftSite a len).injective
/-- Bundled `Function.Embedding` for `liftSite a len`. -/
def liftSiteEmb (a len : ℕ) : ℕ ↪ ℕ := ⟨liftSite a len, injective_liftSite a len⟩

theorem liftSiteEmb_def (a len : ℕ) :
    liftSiteEmb a len = ⟨liftSite a len, injective_liftSite a len⟩ := rfl
@[simp, grind =] theorem liftSiteEmb_apply (a len y : ℕ) :
    liftSiteEmb a len y = liftSite a len y := rfl
theorem one_le_liftSite {a len y : ℕ} (hy : 1 ≤ y) : 1 ≤ liftSite a len y := by
  rw [liftSite_def]; split_ifs <;> omega
theorem liftSite_notMem_Icc {a len y : ℕ} (ha : 1 ≤ a) :
    liftSite a len y ∉ Finset.Icc a (a + len - 1) := by
  rw [Finset.mem_Icc, liftSite_def]; split_ifs <;> omega

/-- Every positive site outside `[a, a + len - 1]` (with `1 ≤ a`) is in the image of `liftSite`. -/
theorem exists_liftSite_eq_of_notMem_Icc {a len x : ℕ} (ha : 1 ≤ a) (hx : 1 ≤ x)
    (hnot : x ∉ Finset.Icc a (a + len - 1)) : ∃ y, 1 ≤ y ∧ liftSite a len y = x := by
  rw [Finset.mem_Icc] at hnot
  by_cases hlt : x < a
  · exact ⟨x, hx, liftSite_of_lt hlt⟩
  · exact ⟨x - len, by omega, by rw [liftSite_of_ge (by omega)]; omega⟩

/-- Deleting a block via `spliceOut` preserves `HasFiniteBalls`. -/
theorem BBSConfig.HasFiniteBalls.spliceOut {η : BBSConfig} (h : η.HasFiniteBalls) (a len : ℕ) :
    (Papers.arxiv_2301_00132.spliceOut η a len).HasFiniteBalls := by
  obtain ⟨X, hX⟩ := BBSConfig.HasFiniteBalls.exists_forall_gt_eq_false.mp h
  refine BBSConfig.HasFiniteBalls.exists_forall_gt_eq_false.mpr ⟨max X a, fun y hy ↦ ?_⟩
  rw [spliceOut_eq_eta_liftSite (by omega)]; exact hX _ (by rw [liftSite_def]; split_ifs <;> omega)

/-- Additive conservation of `totalBalls` under `spliceOut` for `1 ≤ a`. -/
theorem totalBalls_spliceOut_add_sum {η : BBSConfig} (h : η.HasFiniteBalls) {a : ℕ} (ha : 1 ≤ a)
    (len : ℕ) :
    (spliceOut η a len).totalBalls (h.spliceOut a len) +
      (∑ y ∈ Finset.Icc a (a + len - 1), (η y).toNat) = η.totalBalls h := by
  obtain ⟨X, hX⟩ := BBSConfig.HasFiniteBalls.exists_forall_gt_eq_false.mp h
  let M := max X a
  rw [BBSConfig.totalBalls_eq_sum_Icc (h.spliceOut a len) (X := M) fun y hy ↦ by
      rw [spliceOut_eq_eta_liftSite (by omega)]
      exact hX _ (by rw [liftSite_def]; split_ifs <;> omega),
    BBSConfig.totalBalls_eq_sum_Icc h (X := M + len) fun x hx ↦ hX x (by omega)]
  have hdisj : ∀ {p q r s : ℕ}, q < r → Disjoint (Finset.Icc p q) (Finset.Icc r s) := fun hqr ↦
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ by simp only [Finset.mem_Icc] at h1 h2; omega
  have hs1 : Finset.Icc 1 M = Finset.Icc 1 (a - 1) ∪ Finset.Icc a M := by
    ext y; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hs2 : Finset.Icc 1 (M + len) =
      Finset.Icc 1 (a - 1) ∪ (Finset.Icc a (a + len - 1) ∪ Finset.Icc (a + len) (M + len)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hleft : ∑ y ∈ Finset.Icc 1 (a - 1), (spliceOut η a len y).toNat =
      ∑ y ∈ Finset.Icc 1 (a - 1), (η y).toNat := Finset.sum_congr rfl fun y hy ↦ by
    rw [spliceOut_of_lt (Finset.mem_Icc.mp hy).1 (by have := (Finset.mem_Icc.mp hy).2; omega)]
  have hright : ∑ y ∈ Finset.Icc a M, (spliceOut η a len y).toNat =
      ∑ x ∈ Finset.Icc (a + len) (M + len), (η x).toNat := by
    calc ∑ y ∈ Finset.Icc a M, (spliceOut η a len y).toNat
        = ∑ y ∈ Finset.Icc a M, (η (y + len)).toNat := Finset.sum_congr rfl fun y hy ↦ by
            have hy1 := (Finset.mem_Icc.mp hy).1
            rw [spliceOut_of_ge (by omega) hy1]
      _ = ∑ x ∈ Finset.Icc (a + len) (M + len), (η x).toNat := by
          symm; exact Finset.sum_bij (fun x _ ↦ x - len)
            (fun x hx ↦ by rw [Finset.mem_Icc] at hx ⊢; omega)
            (fun x₁ hx₁ x₂ hx₂ _ ↦ by rw [Finset.mem_Icc] at hx₁ hx₂; omega)
            (fun y hy ↦ by
              rw [Finset.mem_Icc] at hy
              exact ⟨y + len, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
            (fun x hx ↦ by
              rw [Finset.mem_Icc] at hx; exact congrArg (fun z ↦ (η z).toNat) (by omega))
  have hd2b : Disjoint (Finset.Icc 1 (a - 1))
      (Finset.Icc a (a + len - 1) ∪ Finset.Icc (a + len) (M + len)) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      simp only [Finset.mem_union, Finset.mem_Icc] at h1 h2; omega
  rw [hs1, Finset.sum_union (hdisj (by omega)), hleft, hright, hs2, Finset.sum_union hd2b,
    Finset.sum_union (hdisj (by omega))]; omega

/-- Splicing out `[a, a + 2 * k - 1]` (`1 ≤ a`) with `k` balls reduces `totalBalls` by `k`. -/
theorem totalBalls_spliceOut_two_mul_eq_sub {η : BBSConfig} (h : η.HasFiniteBalls) {a k : ℕ}
    (ha : 1 ≤ a) (hsum : ∑ y ∈ Finset.Icc a (a + 2 * k - 1), (η y).toNat = k) :
    (spliceOut η a (2 * k)).totalBalls (h.spliceOut a (2 * k)) = η.totalBalls h - k := by
  have := totalBalls_spliceOut_add_sum h ha (2 * k); omega

/-! ### 2. Connected Soliton Detection and Left-Neighbor Run Bounds -/

/-- Connected $k$-soliton run starting at `a` (excluding a leading empty-box run at `a = 1`). -/
def IsConnectedSolitonRun (η : BBSConfig) (a k : ℕ) : Prop :=
  1 ≤ a ∧ 1 ≤ k ∧ ¬(a = 1 ∧ η 1 = false) ∧ (a = 1 ∨ η (a - 1) ≠ η a) ∧
    (∀ y ∈ Finset.Icc a (a + k - 1), η y = η a) ∧
    (∀ y ∈ Finset.Icc (a + k) (a + 2 * k - 1), η y = !η a)

theorem isConnectedSolitonRun_def (η : BBSConfig) (a k : ℕ) :
    IsConnectedSolitonRun η a k = (1 ≤ a ∧ 1 ≤ k ∧ ¬(a = 1 ∧ η 1 = false) ∧
      (a = 1 ∨ η (a - 1) ≠ η a) ∧ (∀ y ∈ Finset.Icc a (a + k - 1), η y = η a) ∧
      (∀ y ∈ Finset.Icc (a + k) (a + 2 * k - 1), η y = !η a)) := rfl
@[simp, grind =] theorem isConnectedSolitonRun_iff {η : BBSConfig} {a k : ℕ} :
    IsConnectedSolitonRun η a k ↔ 1 ≤ a ∧ 1 ≤ k ∧ ¬(a = 1 ∧ η 1 = false) ∧
      (a = 1 ∨ η (a - 1) ≠ η a) ∧ (∀ y ∈ Finset.Icc a (a + k - 1), η y = η a) ∧
      (∀ y ∈ Finset.Icc (a + k) (a + 2 * k - 1), η y = !η a) := Iff.rfl

/-- Unguarded run predicate omitting `¬(a = 1 ∧ η 1 = false)` for Erratum 2 comparison. -/
def IsVerbatimTSRun (η : BBSConfig) (a k : ℕ) : Prop :=
  1 ≤ a ∧ 1 ≤ k ∧ (a = 1 ∨ η (a - 1) ≠ η a) ∧
    (∀ y ∈ Finset.Icc a (a + k - 1), η y = η a) ∧
    (∀ y ∈ Finset.Icc (a + k) (a + 2 * k - 1), η y = !η a)

theorem isVerbatimTSRun_def (η : BBSConfig) (a k : ℕ) :
    IsVerbatimTSRun η a k = (1 ≤ a ∧ 1 ≤ k ∧ (a = 1 ∨ η (a - 1) ≠ η a) ∧
      (∀ y ∈ Finset.Icc a (a + k - 1), η y = η a) ∧
      (∀ y ∈ Finset.Icc (a + k) (a + 2 * k - 1), η y = !η a)) := rfl
@[simp, grind =] theorem isVerbatimTSRun_iff {η : BBSConfig} {a k : ℕ} :
    IsVerbatimTSRun η a k ↔ 1 ≤ a ∧ 1 ≤ k ∧ (a = 1 ∨ η (a - 1) ≠ η a) ∧
      (∀ y ∈ Finset.Icc a (a + k - 1), η y = η a) ∧
      (∀ y ∈ Finset.Icc (a + k) (a + 2 * k - 1), η y = !η a) := Iff.rfl

theorem isConnectedSolitonRun_iff_isVerbatimTSRun {η : BBSConfig} {a k : ℕ} :
    IsConnectedSolitonRun η a k ↔ IsVerbatimTSRun η a k ∧ ¬(a = 1 ∧ η 1 = false) := by
  rw [isConnectedSolitonRun_iff, isVerbatimTSRun_iff]; tauto

/-- Every connected $k$-soliton run `[a, a + 2 * k - 1]` contains exactly `k` balls. -/
theorem IsConnectedSolitonRun.sum_toNat_eq {η : BBSConfig} {a k : ℕ}
    (hrun : IsConnectedSolitonRun η a k) :
    ∑ y ∈ Finset.Icc a (a + 2 * k - 1), (η y).toNat = k := by
  obtain ⟨ha, hk, _, _, h1, h2⟩ := hrun
  have hu : Finset.Icc a (a + 2 * k - 1) =
      Finset.Icc a (a + k - 1) ∪ Finset.Icc (a + k) (a + 2 * k - 1) := by
    ext y; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hd : Disjoint (Finset.Icc a (a + k - 1)) (Finset.Icc (a + k) (a + 2 * k - 1)) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ by simp only [Finset.mem_Icc] at h1 h2; omega
  rw [hu, Finset.sum_union hd, Finset.sum_congr rfl fun y hy ↦ congrArg Bool.toNat (h1 y hy),
    Finset.sum_congr rfl fun y hy ↦ congrArg Bool.toNat (h2 y hy), Finset.sum_const,
    Finset.sum_const, Nat.card_Icc, Nat.card_Icc, show a + k - 1 + 1 - a = k by omega,
    show a + 2 * k - 1 + 1 - (a + k) = k by omega]
  cases η a <;> simp

/-- For any fixed start position `a`, at most one size `k` forms a connected soliton run at `a`. -/
theorem IsConnectedSolitonRun.size_unique {η : BBSConfig} {a k₁ k₂ : ℕ}
    (h₁ : IsConnectedSolitonRun η a k₁) (h₂ : IsConnectedSolitonRun η a k₂) : k₁ = k₂ := by
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · have := h₁.2.2.2.2.2 (a + k₁) (Finset.mem_Icc.mpr ⟨le_rfl, by have := h₁.2.1; omega⟩)
    have := h₂.2.2.2.2.1 (a + k₁) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    cases hη : η a <;> simp_all
  · rfl
  · have := h₂.2.2.2.2.2 (a + k₂) (Finset.mem_Icc.mpr ⟨le_rfl, by have := h₂.2.1; omega⟩)
    have := h₁.2.2.2.2.1 (a + k₂) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    cases hη : η a <;> simp_all

/-- Existence of a minimal connected soliton run start in a nonempty configuration. -/
theorem exists_minimal_run_start (η : BBSConfig) {r : ℕ} (hr1 : 1 ≤ r) (v : Bool)
    (hηr : η r = v) :
    ∃ a, 1 ≤ a ∧ a ≤ r ∧ (a = 1 ∨ η (a - 1) ≠ v) ∧ ∀ z ∈ Finset.Icc a r, η z = v := by
  classical
  let S := (Finset.Icc 1 r).filter (fun c ↦ ∀ z ∈ Finset.Icc c r, η z = v)
  have hmem0 : r ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hr1, le_rfl⟩, fun z hz ↦ by rw [le_antisymm hz.2 hz.1, hηr]⟩
  let a := S.min' ⟨r, hmem0⟩
  have ham : a ∈ S := Finset.min'_mem S ⟨r, hmem0⟩
  simp only [S, Finset.mem_filter, Finset.mem_Icc] at ham
  obtain ⟨⟨ha1, har⟩, ha_run⟩ := ham
  have ha_run' : ∀ z, a ≤ z ∧ z ≤ r → η z = v := fun z hz ↦ ha_run z hz
  refine ⟨a, ha1, har, ?_, fun z hz ↦ by rw [Finset.mem_Icc] at hz; exact ha_run' z hz⟩
  by_cases ha_eq : a = 1
  · exact Or.inl ha_eq
  · right; intro hprev
    have hpred : a - 1 ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, by omega⟩, fun z hz ↦ ?_⟩
      by_cases hzeq : z = a - 1
      · rw [hzeq, hprev]
      · exact ha_run' z ⟨by omega, hz.2⟩
    have : a ≤ a - 1 := Finset.min'_le S (a - 1) hpred; omega

/-- Every finite-ball configuration with at least one ball has a connected soliton run `(a, k)`. -/
theorem exists_isConnectedSolitonRun {η : BBSConfig} (h : η.HasFiniteBalls)
    (hne : ∃ x, 1 ≤ x ∧ η x = true) : ∃ a k, IsConnectedSolitonRun η a k := by
  classical
  have hfin : η.ballSupport.Finite := BBSConfig.hasFiniteBalls_iff.mp h
  obtain ⟨x₀, hx₀1, hx₀⟩ := hne
  have hS_ne : hfin.toFinset.Nonempty := ⟨x₀, hfin.mem_toFinset.mpr ⟨hx₀1, hx₀⟩⟩
  let b := hfin.toFinset.max' hS_ne
  obtain ⟨hb1, hηb⟩ :=
    BBSConfig.mem_ballSupport.mp (hfin.mem_toFinset.mp (Finset.max'_mem _ hS_ne))
  have hgt_false : ∀ y, b < y → η y = false := fun y hy ↦ by
    cases hηy : η y
    · rfl
    · exact absurd (Finset.le_max' hfin.toFinset y (hfin.mem_toFinset.mpr ⟨by omega, hηy⟩))
        (not_le_of_gt hy)
  obtain ⟨a, ha1, hab, hbdry, harun⟩ := exists_minimal_run_start η hb1 true hηb
  have hηa : η a = true := harun a (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩)
  refine ⟨a, b - a + 1, ha1, by omega, ?_, ?_, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · rintro ⟨rfl, h1f⟩; exact Bool.false_ne_true (h1f.symm.trans hηa)
  · exact hbdry.imp id fun hne' ↦ by rwa [hηa]
  · rw [Finset.mem_Icc] at hy; rw [hηa]; exact harun y (Finset.mem_Icc.mpr ⟨hy.1, by omega⟩)
  · rw [Finset.mem_Icc] at hy; rw [hηa, Bool.not_true]; exact hgt_false y (by omega)

theorem totalBalls_pos_iff_exists_true {η : BBSConfig} (h : η.HasFiniteBalls) :
    0 < η.totalBalls h ↔ ∃ x, 1 ≤ x ∧ η x = true := by
  obtain ⟨X, hX⟩ := BBSConfig.HasFiniteBalls.exists_forall_gt_eq_false.mp h
  rw [BBSConfig.totalBalls_eq_sum_Icc h hX]; constructor
  · intro hpos; by_contra hno; push Not at hno
    have hs : ∑ x ∈ Finset.Icc 1 X, (η x).toNat = 0 := Finset.sum_eq_zero fun x hx ↦ by
      cases hηx : η x
      · rfl
      · exact absurd hηx (hno x (Finset.mem_Icc.mp hx).1)
    omega
  · rintro ⟨x, hx1, hηx⟩
    have hxle : x ≤ X := by
      by_contra hgt; exact Bool.false_ne_true ((hX x (by omega)).symm.trans hηx)
    have hle := Finset.single_le_sum (fun y _ ↦ Nat.zero_le (η y).toNat)
      (Finset.mem_Icc.mpr ⟨hx1, hxle⟩)
    simp only [hηx, Bool.toNat_true] at hle; omega

theorem totalBalls_eq_zero_iff_forall_false {η : BBSConfig} (h : η.HasFiniteBalls) :
    η.totalBalls h = 0 ↔ ∀ x, 1 ≤ x → η x = false := by
  have hiff := (totalBalls_pos_iff_exists_true h).not; push Not at hiff; simpa using hiff

theorem not_isConnectedSolitonRun_of_totalBalls_eq_zero {η : BBSConfig} (h : η.HasFiniteBalls)
    (h0 : η.totalBalls h = 0) (a k : ℕ) : ¬ IsConnectedSolitonRun η a k := by
  intro hrun; have hall := (totalBalls_eq_zero_iff_forall_false h).mp h0
  have hopp := hrun.2.2.2.2.2 (a + k) (Finset.mem_Icc.mpr ⟨le_rfl, by have := hrun.2.1; omega⟩)
  rw [hall a hrun.1, hall (a + k) (by have := hrun.1; omega)] at hopp
  exact Bool.false_ne_true hopp

/-- Leftmost start position of a connected soliton run in `(η, h)` (`0` when `totalBalls = 0`). -/
noncomputable def firstSolitonStart (η : BBSConfig) (h : η.HasFiniteBalls) : ℕ :=
  if 0 < η.totalBalls h then sInf {a : ℕ | ∃ k, IsConnectedSolitonRun η a k} else 0

theorem firstSolitonStart_def (η : BBSConfig) (h : η.HasFiniteBalls) :
    firstSolitonStart η h =
      if 0 < η.totalBalls h then sInf {a : ℕ | ∃ k, IsConnectedSolitonRun η a k} else 0 := rfl

theorem firstSolitonStart_eq_sInf (η : BBSConfig) (h : η.HasFiniteBalls) :
    firstSolitonStart η h = sInf {a : ℕ | ∃ k, IsConnectedSolitonRun η a k} := by
  rw [firstSolitonStart_def]; split_ifs with hpos
  · rfl
  · have : {a : ℕ | ∃ k, IsConnectedSolitonRun η a k} = ∅ := by
      ext a; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
      exact not_isConnectedSolitonRun_of_totalBalls_eq_zero h (by omega) a
    rw [this, Nat.sInf_empty]

@[simp, grind =] theorem firstSolitonStart_of_totalBalls_eq_zero {η : BBSConfig}
    (h : η.HasFiniteBalls) (h0 : η.totalBalls h = 0) : firstSolitonStart η h = 0 := by
  simp [firstSolitonStart_def, h0]

/-- Size $k$ of the leftmost connected soliton run in `(η, h)` (`0` when `totalBalls = 0`). -/
noncomputable def firstSolitonSize (η : BBSConfig) (h : η.HasFiniteBalls) : ℕ :=
  if 0 < η.totalBalls h then sInf {k | IsConnectedSolitonRun η (firstSolitonStart η h) k} else 0

theorem firstSolitonSize_def (η : BBSConfig) (h : η.HasFiniteBalls) :
    firstSolitonSize η h =
      if 0 < η.totalBalls h then sInf {k | IsConnectedSolitonRun η (firstSolitonStart η h) k}
      else 0 := rfl
@[simp, grind =] theorem firstSolitonSize_of_totalBalls_eq_zero {η : BBSConfig}
    (h : η.HasFiniteBalls) (h0 : η.totalBalls h = 0) : firstSolitonSize η h = 0 := by
  simp [firstSolitonSize_def, h0]

/-- When `0 < η.totalBalls h`, `(firstSolitonStart η h, firstSolitonSize η h)` is a connected
soliton run of `η`. -/
theorem isConnectedSolitonRun_firstSoliton {η : BBSConfig} (h : η.HasFiniteBalls)
    (hpos : 0 < η.totalBalls h) :
    IsConnectedSolitonRun η (firstSolitonStart η h) (firstSolitonSize η h) := by
  obtain ⟨a, k, hrun⟩ := exists_isConnectedSolitonRun h ((totalBalls_pos_iff_exists_true h).mp hpos)
  have hex : ∃ k', IsConnectedSolitonRun η (firstSolitonStart η h) k' := by
    rw [firstSolitonStart_def]; simp only [hpos, ↓reduceIte]
    exact Nat.sInf_mem (s := {a : ℕ | ∃ k, IsConnectedSolitonRun η a k}) ⟨a, k, hrun⟩
  rw [firstSolitonSize_def]; simp only [hpos, ↓reduceIte]
  exact Nat.sInf_mem (s := {k : ℕ | IsConnectedSolitonRun η (firstSolitonStart η h) k}) hex

theorem firstSolitonStart_one_le {η : BBSConfig} (h : η.HasFiniteBalls)
    (hpos : 0 < η.totalBalls h) : 1 ≤ firstSolitonStart η h :=
  (isConnectedSolitonRun_firstSoliton h hpos).1
theorem firstSolitonSize_one_le {η : BBSConfig} (h : η.HasFiniteBalls)
    (hpos : 0 < η.totalBalls h) : 1 ≤ firstSolitonSize η h :=
  (isConnectedSolitonRun_firstSoliton h hpos).2.1
theorem firstSolitonStart_le {η : BBSConfig} (h : η.HasFiniteBalls) {a k : ℕ}
    (hrun : IsConnectedSolitonRun η a k) : firstSolitonStart η h ≤ a := by
  rw [firstSolitonStart_eq_sInf]; exact Nat.sInf_le ⟨k, hrun⟩
theorem firstSolitonSize_unique {η : BBSConfig} (h : η.HasFiniteBalls) {k : ℕ}
    (hrun : IsConnectedSolitonRun η (firstSolitonStart η h) k) : k = firstSolitonSize η h := by
  have hpos : 0 < η.totalBalls h := by
    by_contra hnp; exact not_isConnectedSolitonRun_of_totalBalls_eq_zero h (by omega) _ _ hrun
  exact hrun.size_unique (isConnectedSolitonRun_firstSoliton h hpos)

theorem firstSolitonSize_eq_of_maximal_run {η : BBSConfig} (h : η.HasFiniteBalls)
    (hpos : 0 < η.totalBalls h) {b : ℕ} (hab : firstSolitonStart η h ≤ b)
    (hrun_eq : ∀ y ∈ Finset.Icc (firstSolitonStart η h) b, η y = η (firstSolitonStart η h))
    (hnext : η (b + 1) ≠ η (firstSolitonStart η h)) :
    firstSolitonSize η h = b - firstSolitonStart η h + 1 := by
  obtain ⟨_, hk, _, _, h1, h2⟩ := isConnectedSolitonRun_firstSoliton h hpos
  let a := firstSolitonStart η h; let k := firstSolitonSize η h
  have hopp : η (a + k) = !η a := h2 (a + k) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  have h1' : ¬ b < a + k - 1 := fun hlt ↦
    hnext (h1 (b + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
  have h2' : ¬ a + k - 1 < b := fun hgt ↦ by
    have hsame := hrun_eq (a + k) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    cases hηa : η a <;> rw [hηa] at hopp hsame <;> simp_all
  omega

theorem totalBalls_spliceOut_firstSoliton {η : BBSConfig} (h : η.HasFiniteBalls)
    (hpos : 0 < η.totalBalls h) :
    (spliceOut η (firstSolitonStart η h) (2 * firstSolitonSize η h)).totalBalls
      (h.spliceOut (firstSolitonStart η h) (2 * firstSolitonSize η h)) +
      firstSolitonSize η h = η.totalBalls h := by
  have hrun := isConnectedSolitonRun_firstSoliton h hpos
  have hadd := totalBalls_spliceOut_add_sum h hrun.1 (2 * firstSolitonSize η h)
  rwa [hrun.sum_toNat_eq] at hadd

theorem totalBalls_spliceOut_firstSoliton_lt {η : BBSConfig} (h : η.HasFiniteBalls)
    (hpos : 0 < η.totalBalls h) :
    (spliceOut η (firstSolitonStart η h) (2 * firstSolitonSize η h)).totalBalls
      (h.spliceOut (firstSolitonStart η h) (2 * firstSolitonSize η h)) < η.totalBalls h := by
  have hadd := totalBalls_spliceOut_firstSoliton h hpos
  have hk := firstSolitonSize_one_le h hpos; omega


/-- Any connected soliton run has size at most the total number of balls. -/
theorem isConnectedSolitonRun_size_le_totalBalls {η : BBSConfig} (h : η.HasFiniteBalls)
    {a k : ℕ} (hrun : IsConnectedSolitonRun η a k) : k ≤ η.totalBalls h := by
  have hadd := totalBalls_spliceOut_add_sum h hrun.1 (2 * k)
  rw [hrun.sum_toNat_eq] at hadd; omega

/-- Decidable criterion ruling out earlier connected soliton runs. -/
theorem not_isConnectedSolitonRun_of_decide {η : BBSConfig} {a N : ℕ}
    (hdec : ∀ b ∈ Finset.Icc 1 (a - 1), ∀ r ∈ Finset.Icc 1 N,
      ¬ (1 ≤ b ∧ 1 ≤ r ∧ ¬(b = 1 ∧ η 1 = false) ∧ (b = 1 ∨ η (b - 1) ≠ η b) ∧
        (∀ y ∈ Finset.Icc b (b + r - 1), η y = η b) ∧
        (∀ y ∈ Finset.Icc (b + r) (b + 2 * r - 1), η y = !η b))) :
    ∀ b ∈ Finset.Icc 1 (a - 1), ∀ r ∈ Finset.Icc 1 N, ¬ IsConnectedSolitonRun η b r :=
  fun b hb r hr hrun ↦ hdec b hb r hr (isConnectedSolitonRun_iff.mp hrun)

/-- Identification of `firstSolitonStart` and `firstSolitonSize` from a minimal run. -/
theorem firstSoliton_eq_of_run {η : BBSConfig} (h : η.HasFiniteBalls) {N a k : ℕ}
    (htot : η.totalBalls h = N) (hrun : IsConnectedSolitonRun η a k)
    (hmin : ∀ b ∈ Finset.Icc 1 (a - 1), ∀ r ∈ Finset.Icc 1 N, ¬ IsConnectedSolitonRun η b r) :
    firstSolitonStart η h = a ∧ firstSolitonSize η h = k := by
  have hpos : 0 < η.totalBalls h := by
    have hk1 := hrun.2.1; have hkle := isConnectedSolitonRun_size_le_totalBalls h hrun; omega
  have hle : firstSolitonStart η h ≤ a := firstSolitonStart_le h hrun
  have hfirst := isConnectedSolitonRun_firstSoliton h hpos
  have ha_eq : firstSolitonStart η h = a := by
    by_contra hne
    exact hmin _ (Finset.mem_Icc.mpr ⟨hfirst.1, by omega⟩) _
      (Finset.mem_Icc.mpr ⟨hfirst.2.1, htot ▸ isConnectedSolitonRun_size_le_totalBalls h hfirst⟩)
      hfirst
  exact ⟨ha_eq, (firstSolitonSize_unique h (ha_eq.symm ▸ hrun)).symm⟩

end Papers.arxiv_2301_00132
