module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cesar Ceballos, Clément Chenevière,
   "On linear intervals in the alt $\nu$-Tamari lattices", arXiv:2305.02250v1,
   https://arxiv.org/abs/2305.02250v1, DOI: https://doi.org/10.5070/c64264254. Original paper
   Copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Enumerative.NuTamari.Path
public import PaperLib.Order.Interval.LinearInterval

/-!
# Linear Intervals in $\nu$-Dyck Lattices

This module formalizes the characterization and marked-path enumeration of linear intervals in the
$\nu$-Dyck lattice $\mathrm{Dyck}_\nu$ (`Combinatorics.NuDyck ν`) from Section 2 of Ceballos and
Chenevière, *"On linear intervals in the alt $\nu$-Tamari lattices"* (`arXiv:2305.02250v1`):

- **Scoped instances & shifts**: scoped `instDecidableLTNuDyck`, `instLocallyFiniteOrderNuDyck`,
  and path shifts `leftShiftPath` ($E^\ell N \to N E^\ell$), `rightShiftPath`
  ($E N^\ell \to N^\ell E$) with `rowSteps`, `prefixSum`, and `NuDyck.valleyFlip` laws.
- **Step-word equivalences**: factor replacement identities `toLatticePath_steps_leftShiftPath` and
  `toLatticePath_steps_rightShiftPath`, predicates `IsDyckLeftInterval` and `IsDyckRightInterval`,
  and step-word equivalences `nuDyck_isLeftInterval_iff_steps`, `nuDyck_isRightInterval_iff_steps`,
  and `nuDyck_covBy_iff_valleyFlip` ($EN \to NE$).
- **Linear-interval classification & marked bijections**: forward linearity, disjointness for
  $2 \le \ell$ (`not_isDyckLeftInterval_and_isDyckRightInterval`), height-$2$ and general
  nontrivial classifications (`isLinearInterval_two_iff`, `isLinearInterval_iff`), and marked-path
  bijections (`leftIntervalEquivMarked`, `rightIntervalEquivMarked`, `linearIntervalEquivSumMarked`,
  `card_linearIntervalsFinset_eq_sum_marked`).

## Main declarations

- `Papers.arxiv_2305_02250.instDecidableLTNuDyck`,
  `Papers.arxiv_2305_02250.instLocallyFiniteOrderNuDyck`.
- `Papers.arxiv_2305_02250.leftShiftPath`, `Papers.arxiv_2305_02250.rightShiftPath`,
  `Papers.arxiv_2305_02250.toLatticePath_steps_leftShiftPath`,
  `Papers.arxiv_2305_02250.toLatticePath_steps_rightShiftPath`.
- `Papers.arxiv_2305_02250.IsDyckLeftInterval`, `Papers.arxiv_2305_02250.IsDyckRightInterval`,
  `Papers.arxiv_2305_02250.nuDyck_isLeftInterval_iff_steps`,
  `Papers.arxiv_2305_02250.nuDyck_isRightInterval_iff_steps`,
  `Papers.arxiv_2305_02250.nuDyck_covBy_iff_valleyFlip`.
- `Papers.arxiv_2305_02250.not_isDyckLeftInterval_and_isDyckRightInterval`,
  `Papers.arxiv_2305_02250.isLinearInterval_two_iff`,
  `Papers.arxiv_2305_02250.isLinearInterval_iff`.
- `Papers.arxiv_2305_02250.leftIntervalEquivMarked`,
  `Papers.arxiv_2305_02250.rightIntervalEquivMarked`,
  `Papers.arxiv_2305_02250.linearIntervalEquivSumMarked`,
  `Papers.arxiv_2305_02250.card_linearIntervalsFinset_eq_sum_marked`.

## Source correspondence

Anchored to `alt-nu-tamari.tex` (`arXiv:2305.02250v1`):
- Section 2, valley-flip cover remark ($EN \to NE$):
  `Papers.arxiv_2305_02250.nuDyck_covBy_iff_valleyFlip`.
- Section 2.1, definition of left and right intervals:
  `Papers.arxiv_2305_02250.leftShiftPath`, `Papers.arxiv_2305_02250.rightShiftPath`,
  `Papers.arxiv_2305_02250.toLatticePath_steps_leftShiftPath`,
  `Papers.arxiv_2305_02250.toLatticePath_steps_rightShiftPath`,
  `Papers.arxiv_2305_02250.IsDyckLeftInterval`, `Papers.arxiv_2305_02250.IsDyckRightInterval`,
  `Papers.arxiv_2305_02250.nuDyck_isLeftInterval_iff_steps`,
  `Papers.arxiv_2305_02250.nuDyck_isRightInterval_iff_steps`,
  `Papers.arxiv_2305_02250.not_isDyckLeftInterval_and_isDyckRightInterval`.
- : `Papers.arxiv_2305_02250.isLinearInterval_two_iff`.
- : `Papers.arxiv_2305_02250.IsDyckLeftInterval.isLinearInterval`,
  `Papers.arxiv_2305_02250.IsDyckRightInterval.isLinearInterval`,
  `Papers.arxiv_2305_02250.isLinearInterval_iff`.
- Section 2.1, marked-path corollary:
  `Papers.arxiv_2305_02250.leftIntervalEquivMarked`,
  `Papers.arxiv_2305_02250.rightIntervalEquivMarked`,
  `Papers.arxiv_2305_02250.linearIntervalEquivSumMarked`,
  `Papers.arxiv_2305_02250.card_linearIntervalsFinset_eq_sum_marked`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_02250

open PaperLib PaperLib.Combinatorics Order Finset

section OrderInstances

/-- Scoped computable strict-inequality decidability on `NuDyck ν`. -/
scoped instance instDecidableLTNuDyck {n : ℕ} (ν : Fin (n + 1) → ℕ) : DecidableLT (NuDyck ν) :=
  decidableLTOfDecidableLE

/-- Scoped computable `LocallyFiniteOrder` instance on `NuDyck ν`. -/
scoped instance instLocallyFiniteOrderNuDyck {n : ℕ} (ν : Fin (n + 1) → ℕ) :
    LocallyFiniteOrder (NuDyck ν) :=
  Fintype.toLocallyFiniteOrder

end OrderInstances

section ShiftOperations

private lemma val_le_prefixSum_local {n : ℕ} (v : Fin (n + 1) → ℕ) (i : Fin (n + 1)) :
    v i ≤ TauCeti.prefixSum (i.1 + 1) v := by
  rw [TauCeti.prefixSum_succ i.isLt]; exact Nat.le_add_left _ _

private lemma prefixSum_shiftStepFn {n : ℕ} (v : Fin (n + 1) → ℕ) (r s : Fin (n + 1))
    (hrs : r.1 < s.1) (ℓ : ℕ) (hℓ : ℓ ≤ v r) (t : ℕ) :
    TauCeti.prefixSum t (fun i ↦ if i = r then v r - ℓ
        else if i = s then v s + ℓ else v i) =
      if r.1 + 1 ≤ t ∧ t ≤ s.1 then TauCeti.prefixSum t v - ℓ else TauCeti.prefixSum t v := by
  have hr_ne_s : r ≠ s := Fin.ne_of_val_ne (by omega)
  have hpos : ℓ ≤ TauCeti.prefixSum (r.1 + 1) v := hℓ.trans (val_le_prefixSum_local v r)
  have hfn : ∀ i : Fin (n + 1),
      ((if i = r then v r - ℓ else if i = s then v s + ℓ else v i : ℕ) : ℤ) =
        (v i : ℤ) + (if i = s then (ℓ : ℤ) else 0) - (if i = r then (ℓ : ℤ) else 0) := by
    intro i; by_cases h1 : i = r
    · subst h1; simp only [↓reduceIte, hr_ne_s]; omega
    · by_cases h2 : i = s
      · subst h2; simp only [h1, ↓reduceIte]; omega
      · simp only [h1, h2, ite_false]; omega
  set filt : Finset (Fin (n + 1)) := Finset.univ.filter fun i : Fin (n + 1) ↦ i.1 < t
  have hz : ((TauCeti.prefixSum t (fun i ↦ if i = r then v r - ℓ
        else if i = s then v s + ℓ else v i) : ℕ) : ℤ) =
      ((TauCeti.prefixSum t v : ℕ) : ℤ) + (if s ∈ filt then (ℓ : ℤ) else 0) -
        (if r ∈ filt then (ℓ : ℤ) else 0) := by
    rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def, Nat.cast_sum, Nat.cast_sum]
    simp only [hfn, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq']; rfl
  have hs_mem : s ∈ filt ↔ s.1 < t := by simp [filt]
  have hr_mem : r ∈ filt ↔ r.1 < t := by simp [filt]
  by_cases hmid : r.1 + 1 ≤ t ∧ t ≤ s.1
  · rw [ite_eq_right (fun h ↦ by have := hs_mem.mp h; omega),
      ite_eq_left (hr_mem.mpr (by omega))] at hz
    have hps_le : TauCeti.prefixSum (r.1 + 1) v ≤ TauCeti.prefixSum t v :=
      TauCeti.monotone_prefixSum (fun _ ↦ Nat.zero_le _) hmid.1
    rw [ite_eq_left hmid]; omega
  · rw [ite_eq_right hmid]
    by_cases hlt : t ≤ r.1
    · rw [ite_eq_right (fun h ↦ by have := hs_mem.mp h; omega),
        ite_eq_right (fun h ↦ by have := hr_mem.mp h; omega)] at hz; omega
    · rw [ite_eq_left (hs_mem.mpr (by omega)), ite_eq_left (hr_mem.mpr (by omega))] at hz; omega

/-- Move `ℓ` East steps from row `k.castSucc` to row `k.succ` in `μ`, transforming a subpath
$E^\ell N$ into $N E^\ell$. -/
def leftShiftPath {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν) (k : Fin n) (ℓ : ℕ)
    (hk : ℓ ≤ μ.rowSteps k.castSucc) : NuPath ν where
  rowSteps i := if i = k.castSucc then μ.rowSteps k.castSucc - ℓ
    else if i = k.succ then μ.rowSteps k.succ + ℓ else μ.rowSteps i
  prefixSum_le j := by
    rw [prefixSum_shiftStepFn μ.rowSteps k.castSucc k.succ (by simp) ℓ hk (j.1 + 1)]
    split_ifs <;> [exact (Nat.sub_le _ _).trans (μ.prefixSum_le j); exact μ.prefixSum_le j]
  sum_eq := by
    have h1 := prefixSum_shiftStepFn μ.rowSteps k.castSucc k.succ (by simp) ℓ hk (n + 1)
    have hnot : ¬ (k.castSucc.1 + 1 ≤ n + 1 ∧ n + 1 ≤ k.succ.1) := by rw [Fin.val_succ]; omega
    rw [ite_eq_right hnot, TauCeti.prefixSum_of_le le_rfl, TauCeti.prefixSum_of_le le_rfl] at h1
    exact h1.trans μ.sum_eq

/-- Evaluation of `leftShiftPath μ k ℓ hk` at row index `i`. -/
@[simp, grind =] theorem rowSteps_leftShiftPath {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν)
    (k : Fin n) (ℓ : ℕ) (hk : ℓ ≤ μ.rowSteps k.castSucc) (i : Fin (n + 1)) :
    (leftShiftPath μ k ℓ hk).rowSteps i =
      if i = k.castSucc then μ.rowSteps k.castSucc - ℓ
      else if i = k.succ then μ.rowSteps k.succ + ℓ else μ.rowSteps i := rfl

/-- Prefix sums of `leftShiftPath μ k ℓ hk` drop by `ℓ` at `k.1 + 1` and agree elsewhere. -/
theorem prefixSum_leftShiftPath {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν) (k : Fin n) (ℓ : ℕ)
    (hk : ℓ ≤ μ.rowSteps k.castSucc) (t : ℕ) :
    TauCeti.prefixSum t (leftShiftPath μ k ℓ hk).rowSteps =
      if t = k.1 + 1 then TauCeti.prefixSum (k.1 + 1) μ.rowSteps - ℓ
      else TauCeti.prefixSum t μ.rowSteps := by
  change TauCeti.prefixSum t (fun i ↦ if i = k.castSucc then μ.rowSteps k.castSucc - ℓ
      else if i = k.succ then μ.rowSteps k.succ + ℓ else μ.rowSteps i) = _
  rw [prefixSum_shiftStepFn μ.rowSteps k.castSucc k.succ (by simp) ℓ hk t]
  have hiff : (k.castSucc.1 + 1 ≤ t ∧ t ≤ k.succ.1) ↔ t = k.1 + 1 := by
    rw [Fin.val_castSucc, Fin.val_succ]; omega
  by_cases h : t = k.1 + 1
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, h]
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]

/-- Shifting `0` East steps leaves `μ` unchanged. -/
@[simp] theorem leftShiftPath_zero {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν) (k : Fin n) :
    leftShiftPath μ k 0 (Nat.zero_le _) = μ := by
  ext i; rw [rowSteps_leftShiftPath]; split_ifs with h1 h2 <;> simp_all

/-- Shifting `1` East step across North step `k` coincides with `NuDyck.valleyFlip μ k`. -/
@[simp] theorem leftShiftPath_one {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν) (k : Fin n)
    (hk : 1 ≤ μ.rowSteps k.castSucc) :
    leftShiftPath μ k 1 hk = NuDyck.valleyFlip μ k hk := by
  ext i; rw [rowSteps_leftShiftPath, NuDyck.rowSteps_valleyFlip]

/-- Incrementing the shift parameter of `leftShiftPath` by `1` applies a `NuDyck.valleyFlip`. -/
theorem valleyFlip_leftShiftPath {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν) (k : Fin n)
    (ℓ : ℕ) (hk : ℓ + 1 ≤ μ.rowSteps k.castSucc) :
    NuDyck.valleyFlip (leftShiftPath μ k ℓ (Nat.le_of_succ_le hk)) k (by
      rw [rowSteps_leftShiftPath, ite_eq_left rfl]; omega) =
      leftShiftPath μ k (ℓ + 1) hk := by
  refine NuPath.ext_of_prefixSum fun j ↦ ?_
  have hpos := hk.trans (val_le_prefixSum_local μ.rowSteps k.castSucc)
  rw [Fin.val_castSucc] at hpos
  simp only [NuDyck.prefixSum_valleyFlip, prefixSum_leftShiftPath]
  by_cases hj : j.1 + 1 = k.1 + 1
  · rw [hj]; simp only [↓reduceIte]; omega
  · simp only [hj, ↓reduceIte]

private lemma prefixSum_rightShiftStepFn {n : ℕ} (v : Fin (n + 1) → ℕ) (r : Fin (n + 1)) (ℓ : ℕ)
    (h1 : 1 ≤ v r) (h2 : r.1 + ℓ ≤ n) (t : ℕ) :
    TauCeti.prefixSum t (fun i ↦ if ℓ = 0 then v i else if i = r then v r - 1
        else if i = ⟨r.1 + ℓ, by omega⟩ then v ⟨r.1 + ℓ, by omega⟩ + 1 else v i) =
      if r.1 + 1 ≤ t ∧ t ≤ r.1 + ℓ then TauCeti.prefixSum t v - 1
      else TauCeti.prefixSum t v := by
  by_cases h0 : ℓ = 0
  · subst h0; simp only [↓reduceIte]; rw [ite_eq_right (by omega)]
  · have hfn : (fun i : Fin (n + 1) ↦ if ℓ = 0 then v i else if i = r then v r - 1
        else if i = ⟨r.1 + ℓ, by omega⟩ then v ⟨r.1 + ℓ, by omega⟩ + 1 else v i) =
        (fun i ↦ if i = r then v r - 1 else if i = ⟨r.1 + ℓ, by omega⟩ then
          v ⟨r.1 + ℓ, by omega⟩ + 1 else v i) := funext fun _ ↦ ite_eq_right h0
    exact hfn ▸ prefixSum_shiftStepFn v r ⟨r.1 + ℓ, by omega⟩ (by dsimp; omega) 1 h1 t

/-- Move `1` East step from row `r` to row `⟨r.1 + ℓ, _⟩` in `μ`, transforming a subpath
$E N^\ell$ into $N^\ell E$ when intermediate rows vanish. -/
def rightShiftPath {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν) (r : Fin (n + 1)) (ℓ : ℕ)
    (h1 : 1 ≤ μ.rowSteps r) (h2 : r.1 + ℓ ≤ n) : NuPath ν where
  rowSteps i := if ℓ = 0 then μ.rowSteps i else if i = r then μ.rowSteps r - 1
    else if i = ⟨r.1 + ℓ, by omega⟩ then μ.rowSteps ⟨r.1 + ℓ, by omega⟩ + 1 else μ.rowSteps i
  prefixSum_le j := by
    rw [prefixSum_rightShiftStepFn μ.rowSteps r ℓ h1 h2 (j.1 + 1)]
    split_ifs <;> [exact (Nat.sub_le _ _).trans (μ.prefixSum_le j); exact μ.prefixSum_le j]
  sum_eq := by
    rw [← TauCeti.prefixSum_of_le (k := n + 1) le_rfl,
      prefixSum_rightShiftStepFn μ.rowSteps r ℓ h1 h2 (n + 1),
      ite_eq_right (by omega), TauCeti.prefixSum_of_le le_rfl, μ.sum_eq]

/-- Evaluation of `rightShiftPath μ r ℓ h1 h2` at row index `i`. -/
@[simp, grind =] theorem rowSteps_rightShiftPath {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν)
    (r : Fin (n + 1)) (ℓ : ℕ) (h1 : 1 ≤ μ.rowSteps r) (h2 : r.1 + ℓ ≤ n) (i : Fin (n + 1)) :
    (rightShiftPath μ r ℓ h1 h2).rowSteps i =
      if ℓ = 0 then μ.rowSteps i else if i = r then μ.rowSteps r - 1
      else if i = ⟨r.1 + ℓ, by omega⟩ then μ.rowSteps ⟨r.1 + ℓ, by omega⟩ + 1
      else μ.rowSteps i := rfl

/-- Evaluation of `rightShiftPath μ r ℓ h1 h2` when `1 ≤ ℓ`. -/
theorem rowSteps_rightShiftPath_of_pos {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν)
    (r : Fin (n + 1)) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (h1 : 1 ≤ μ.rowSteps r) (h2 : r.1 + ℓ ≤ n)
    (i : Fin (n + 1)) :
    (rightShiftPath μ r ℓ h1 h2).rowSteps i =
      if i = r then μ.rowSteps r - 1
      else if i = ⟨r.1 + ℓ, by omega⟩ then μ.rowSteps ⟨r.1 + ℓ, by omega⟩ + 1
      else μ.rowSteps i := by
  rw [rowSteps_rightShiftPath, ite_eq_right (by omega)]

/-- Prefix sums of `rightShiftPath μ r ℓ h1 h2` drop by `1` on `[r.1 + 1, r.1 + ℓ]` and agree
elsewhere. -/
theorem prefixSum_rightShiftPath {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν)
    (r : Fin (n + 1)) (ℓ : ℕ) (h1 : 1 ≤ μ.rowSteps r) (h2 : r.1 + ℓ ≤ n) (t : ℕ) :
    TauCeti.prefixSum t (rightShiftPath μ r ℓ h1 h2).rowSteps =
      if r.1 + 1 ≤ t ∧ t ≤ r.1 + ℓ then TauCeti.prefixSum t μ.rowSteps - 1
      else TauCeti.prefixSum t μ.rowSteps :=
  prefixSum_rightShiftStepFn μ.rowSteps r ℓ h1 h2 t

/-- Shifting across `0` North steps leaves `μ` unchanged. -/
@[simp] theorem rightShiftPath_zero {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν)
    (r : Fin (n + 1)) (h1 : 1 ≤ μ.rowSteps r) (h2 : r.1 + 0 ≤ n) :
    rightShiftPath μ r 0 h1 h2 = μ := by
  ext i; rw [rowSteps_rightShiftPath, ite_eq_left rfl]

/-- Shifting across `1` North step coincides with `NuDyck.valleyFlip μ ⟨r.1, h2⟩`. -/
@[simp] theorem rightShiftPath_one {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν)
    (r : Fin (n + 1)) (h1 : 1 ≤ μ.rowSteps r) (h2 : r.1 + 1 ≤ n) :
    rightShiftPath μ r 1 h1 h2 = NuDyck.valleyFlip μ ⟨r.1, h2⟩ h1 := by
  ext i; rw [rowSteps_rightShiftPath_of_pos μ r le_rfl h1 h2, NuDyck.rowSteps_valleyFlip]; rfl

/-- Incrementing the shift parameter of `rightShiftPath` by `1` applies a `NuDyck.valleyFlip` at
row `r.1 + ℓ`. -/
theorem valleyFlip_rightShiftPath {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν)
    (r : Fin (n + 1)) (ℓ : ℕ) (h1 : 1 ≤ μ.rowSteps r) (h2 : r.1 + (ℓ + 1) ≤ n) :
    NuDyck.valleyFlip (rightShiftPath μ r ℓ h1 (by omega)) ⟨r.1 + ℓ, by omega⟩ (by
      by_cases h0 : ℓ = 0
      · subst h0; simpa using h1
      · rw [rowSteps_rightShiftPath_of_pos μ r (Nat.pos_of_ne_zero h0) h1 (by omega)]
        have hcs : (⟨r.1 + ℓ, by omega⟩ : Fin n).castSucc = ⟨r.1 + ℓ, by omega⟩ := Fin.ext rfl
        rw [hcs, ite_eq_right (Fin.ne_of_val_ne (by dsimp; omega)), ite_eq_left rfl]; omega) =
      rightShiftPath μ r (ℓ + 1) h1 h2 := by
  refine NuPath.ext_of_prefixSum fun j ↦ ?_
  simp only [NuDyck.prefixSum_valleyFlip, prefixSum_rightShiftPath]
  by_cases hj : j.1 + 1 = r.1 + ℓ + 1
  · have hpos : 1 ≤ TauCeti.prefixSum (r.1 + ℓ + 1) μ.rowSteps :=
      (h1.trans (val_le_prefixSum_local μ.rowSteps r)).trans
        (TauCeti.monotone_prefixSum (fun _ ↦ Nat.zero_le _) (by omega))
    rw [hj]; simp only [show r.1 + 1 ≤ r.1 + ℓ + 1 ∧ r.1 + ℓ + 1 ≤ r.1 + (ℓ + 1) by omega,
      show ¬ r.1 + ℓ + 1 ≤ r.1 + ℓ by omega, true_and, and_false, ↓reduceIte]
  · by_cases hm : r.1 + 1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ r.1 + ℓ
    · have hpos : 1 ≤ TauCeti.prefixSum (j.1 + 1) μ.rowSteps :=
        (h1.trans (val_le_prefixSum_local μ.rowSteps r)).trans
          (TauCeti.monotone_prefixSum (fun _ ↦ Nat.zero_le _) hm.1)
      simp only [hj, hm, show r.1 + 1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ r.1 + (ℓ + 1) by omega, ↓reduceIte]
    · simp only [hj, hm, show ¬ (r.1 + 1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ r.1 + (ℓ + 1)) by omega, ↓reduceIte]

end ShiftOperations

section StepListFactors

private lemma stepsOfRowList_append_local (l₁ l₂ : List ℕ) (hl₁ : l₁ ≠ []) (hl₂ : l₂ ≠ []) :
    stepsOfRowList (l₁ ++ l₂) = stepsOfRowList l₁ ++ true :: stepsOfRowList l₂ := by
  match l₁, l₂ with
  | [], _ => exact (hl₁ rfl).elim
  | _, [] => exact (hl₂ rfl).elim
  | [a], b :: t => rw [List.singleton_append, stepsOfRowList_cons_cons, stepsOfRowList_singleton]
  | a :: b :: t, c :: u =>
    have hih := stepsOfRowList_append_local (b :: t) (c :: u) (List.cons_ne_nil _ _) hl₂
    change stepsOfRowList (a :: b :: (t ++ c :: u)) = _
    rw [stepsOfRowList_cons_cons, show b :: (t ++ c :: u) = (b :: t) ++ c :: u from rfl, hih,
      stepsOfRowList_cons_cons]
    simp only [List.append_assoc, List.cons_append]

private lemma stepsOfRowList_cons_add_local (a b : ℕ) (t : List ℕ) :
    stepsOfRowList ((a + b) :: t) = List.replicate a false ++ stepsOfRowList (b :: t) := by
  cases t with
  | nil => rw [stepsOfRowList_singleton, stepsOfRowList_singleton, List.replicate_add]
  | cons c u =>
    rw [stepsOfRowList_cons_cons, stepsOfRowList_cons_cons, List.replicate_add, List.append_assoc]

private lemma stepsOfRowList_append_singleton_add_local (l : List ℕ) (a b : ℕ) :
    stepsOfRowList (l ++ [a + b]) = stepsOfRowList (l ++ [a]) ++ List.replicate b false := by
  cases l with
  | nil =>
    rw [List.nil_append, List.nil_append, stepsOfRowList_singleton, stepsOfRowList_singleton,
      List.replicate_add]
  | cons x xs =>
    have hne1 : xs ++ [a + b] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    have hne2 : xs ++ [a] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    calc stepsOfRowList ((x :: xs) ++ [a + b])
      _ = stepsOfRowList [x] ++ true :: stepsOfRowList (xs ++ [a + b]) :=
          stepsOfRowList_append_local [x] _ (List.cons_ne_nil _ _) hne1
      _ = (stepsOfRowList [x] ++ true :: stepsOfRowList (xs ++ [a])) ++ List.replicate b false := by
          rw [stepsOfRowList_append_singleton_add_local xs a b]; simp [List.append_assoc]
      _ = stepsOfRowList ((x :: xs) ++ [a]) ++ List.replicate b false := by
          rw [← stepsOfRowList_append_local [x] _ (List.cons_ne_nil _ _) hne2]; rfl

private lemma stepsOfRowList_replicate_zero_append (k b : ℕ) (post : List ℕ) :
    stepsOfRowList (List.replicate k 0 ++ b :: post) =
      List.replicate k true ++ stepsOfRowList (b :: post) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append]
    cases h : List.replicate k 0 ++ b :: post with
    | nil => exact absurd h (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
    | cons x xs =>
      rw [stepsOfRowList_cons_cons, List.replicate_zero, List.nil_append, ← h, ih,
        List.replicate_succ, List.cons_append]

private lemma stepsOfRowList_leftShift_before (pre : List ℕ) (a b ℓ : ℕ) (post : List ℕ) :
    stepsOfRowList (pre ++ (a + ℓ) :: b :: post) =
      stepsOfRowList (pre ++ [a]) ++ List.replicate ℓ false ++ [true] ++
        stepsOfRowList (b :: post) := by
  rw [show pre ++ (a + ℓ) :: b :: post = (pre ++ [a + ℓ]) ++ b :: post by simp [List.append_assoc],
    stepsOfRowList_append_local (pre ++ [a + ℓ]) (b :: post)
      (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) (List.cons_ne_nil _ _),
    stepsOfRowList_append_singleton_add_local]
  simp only [List.append_assoc, List.singleton_append]

private lemma stepsOfRowList_leftShift_after (pre : List ℕ) (a b ℓ : ℕ) (post : List ℕ) :
    stepsOfRowList (pre ++ a :: (b + ℓ) :: post) =
      stepsOfRowList (pre ++ [a]) ++ [true] ++ List.replicate ℓ false ++
        stepsOfRowList (b :: post) := by
  rw [show pre ++ a :: (b + ℓ) :: post = (pre ++ [a]) ++ (ℓ + b) :: post by
      simp [List.append_assoc, Nat.add_comm],
    stepsOfRowList_append_local (pre ++ [a]) ((ℓ + b) :: post)
      (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) (List.cons_ne_nil _ _),
    stepsOfRowList_cons_add_local]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

private lemma stepsOfRowList_rightShift_before (pre : List ℕ) (a b k : ℕ) (post : List ℕ) :
    stepsOfRowList (pre ++ (a + 1) :: (List.replicate k 0 ++ b :: post)) =
      stepsOfRowList (pre ++ [a]) ++ [false] ++ List.replicate (k + 1) true ++
        stepsOfRowList (b :: post) := by
  rw [show pre ++ (a + 1) :: (List.replicate k 0 ++ b :: post) =
      (pre ++ [a + 1]) ++ (List.replicate k 0 ++ b :: post) by simp [List.append_assoc],
    stepsOfRowList_append_local (pre ++ [a + 1]) _
      (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
      (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)),
    stepsOfRowList_append_singleton_add_local, stepsOfRowList_replicate_zero_append,
    List.replicate_one, List.replicate_succ]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

private lemma stepsOfRowList_rightShift_after (pre : List ℕ) (a b k : ℕ) (post : List ℕ) :
    stepsOfRowList (pre ++ a :: (List.replicate k 0 ++ (b + 1) :: post)) =
      stepsOfRowList (pre ++ [a]) ++ List.replicate (k + 1) true ++ [false] ++
        stepsOfRowList (b :: post) := by
  rw [show pre ++ a :: (List.replicate k 0 ++ (b + 1) :: post) =
      (pre ++ [a]) ++ (List.replicate k 0 ++ (1 + b) :: post) by
        rw [Nat.add_comm b 1]; simp [List.append_assoc],
    stepsOfRowList_append_local (pre ++ [a]) _
      (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
      (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)),
    stepsOfRowList_replicate_zero_append, stepsOfRowList_cons_add_local,
    List.replicate_one, List.replicate_succ]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

private lemma getElem_append_left_eq {α : Type*} {l₁ l₂ : List α} (m : ℕ) (hm : l₁.length = m)
    {i : ℕ} (hi : i < (l₁ ++ l₂).length) (hlt : i < m) : (l₁ ++ l₂)[i]'hi = l₁[i]'(by omega) := by
  subst hm; exact List.getElem_append_left hlt

private lemma getElem_append_right_eq {α : Type*} {l₁ l₂ : List α} (m : ℕ) (hm : l₁.length = m)
    {i : ℕ} (hi : i < (l₁ ++ l₂).length) (hge : m ≤ i) :
    (l₁ ++ l₂)[i]'hi = l₂[i - m]'(by rw [List.length_append, hm] at hi; omega) := by
  subst hm; exact List.getElem_append_right hge

private lemma getElem_cons_zero_eq {α : Type*} {x : α} {xs : List α} {i : ℕ} (hi0 : i = 0)
    (hi : i < (x :: xs).length) : (x :: xs)[i]'hi = x := by subst hi0; rfl

private lemma getElem_cons_succ_eq {α : Type*} {x : α} {xs : List α} {i j : ℕ} (hij : i = j + 1)
    (hi : i < (x :: xs).length) :
    (x :: xs)[i]'hi = xs[j]'(by simp only [List.length_cons] at hi; omega) := by
  subst hij; exact List.getElem_cons_succ x xs j _

private lemma list_ofFn_leftShift {n : ℕ} (v : Fin (n + 1) → ℕ) (k : Fin n) :
    List.ofFn v = List.ofFn (fun i : Fin k.1 ↦ v ⟨i.1, by omega⟩) ++ v k.castSucc :: v k.succ ::
      List.ofFn (fun i : Fin (n - k.1 - 1) ↦ v ⟨k.1 + 2 + i.1, by omega⟩) := by
  refine List.ext_getElem (by
    simp only [List.length_append, List.length_ofFn, List.length_cons]; omega) fun i hi₁ hi₂ ↦ ?_
  rw [List.getElem_ofFn]
  by_cases hik : i < k.1
  · refine Eq.trans ?_ (getElem_append_left_eq k.1 List.length_ofFn hi₂ hik).symm
    rw [List.getElem_ofFn]
  · refine Eq.trans ?_ (getElem_append_right_eq k.1 List.length_ofFn hi₂ (by omega)).symm
    rcases eq_or_lt_of_le (show k.1 ≤ i by omega) with rfl | hgt
    · exact (getElem_cons_zero_eq (by omega) _).symm
    · refine Eq.trans ?_ (getElem_cons_succ_eq (j := i - k.1 - 1) (by omega) _).symm
      rcases eq_or_lt_of_le (show k.1 + 1 ≤ i by omega) with hik1 | hgt2
      · exact (congrArg v (Fin.ext (by rw [Fin.val_succ]; dsimp; omega))).trans
          (getElem_cons_zero_eq (by omega) _).symm
      · refine Eq.trans ?_ (getElem_cons_succ_eq (j := i - k.1 - 2) (by omega) _).symm
        rw [List.getElem_ofFn]; exact congrArg v (Fin.ext (by dsimp; omega))

/-- Step-list factor identity for `leftShiftPath`: `μ` contains a contiguous factor $E^\ell N$
replaced by $N E^\ell$ in `leftShiftPath μ k ℓ hk`. -/
theorem toLatticePath_steps_leftShiftPath {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν)
    (k : Fin n) (ℓ : ℕ) (hk : ℓ ≤ μ.rowSteps k.castSucc) :
    ∃ A C : List Bool,
      μ.toLatticePath.steps = A ++ List.replicate ℓ false ++ [true] ++ C ∧
        (leftShiftPath μ k ℓ hk).toLatticePath.steps =
          A ++ [true] ++ List.replicate ℓ false ++ C := by
  let pre := List.ofFn fun i : Fin k.1 ↦ μ.rowSteps ⟨i.1, by omega⟩
  let post := List.ofFn fun i : Fin (n - k.1 - 1) ↦ μ.rowSteps ⟨k.1 + 2 + i.1, by omega⟩
  let a := μ.rowSteps k.castSucc - ℓ
  let b := μ.rowSteps k.succ
  refine ⟨stepsOfRowList (pre ++ [a]), stepsOfRowList (b :: post), ?_, ?_⟩
  · rw [NuPath.toLatticePath_steps, list_ofFn_leftShift μ.rowSteps k,
      show μ.rowSteps k.castSucc = a + ℓ by dsimp [a]; omega]
    exact stepsOfRowList_leftShift_before pre a b ℓ post
  · rw [NuPath.toLatticePath_steps, list_ofFn_leftShift (leftShiftPath μ k ℓ hk).rowSteps k]
    have hpre : List.ofFn (fun i : Fin k.1 ↦ (leftShiftPath μ k ℓ hk).rowSteps ⟨i.1, by omega⟩) =
        pre := List.ofFn_inj.mpr (funext fun i ↦ by
      rw [rowSteps_leftShiftPath, ite_eq_right (Fin.ne_of_val_ne (by dsimp; omega)),
        ite_eq_right (Fin.ne_of_val_ne (by dsimp; omega))])
    have hpost : List.ofFn (fun i : Fin (n - k.1 - 1) ↦
        (leftShiftPath μ k ℓ hk).rowSteps ⟨k.1 + 2 + i.1, by omega⟩) = post :=
      List.ofFn_inj.mpr (funext fun i ↦ by
        rw [rowSteps_leftShiftPath, ite_eq_right (Fin.ne_of_val_ne (by dsimp; omega)),
          ite_eq_right (Fin.ne_of_val_ne (by dsimp; omega))])
    have hkc : (leftShiftPath μ k ℓ hk).rowSteps k.castSucc = a := by
      rw [rowSteps_leftShiftPath, ite_eq_left rfl]
    have hks : (leftShiftPath μ k ℓ hk).rowSteps k.succ = b + ℓ := by
      rw [rowSteps_leftShiftPath, ite_eq_right (by simp [Fin.ext_iff]), ite_eq_left rfl]
    rw [hpre, hpost, hkc, hks]; exact stepsOfRowList_leftShift_after pre a b ℓ post

private lemma list_ofFn_rightShift {n : ℕ} (v : Fin (n + 1) → ℕ) (r : Fin (n + 1)) {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (h2 : r.1 + ℓ ≤ n)
    (hzero : ∀ j : Fin (n + 1), r.1 < j.1 → j.1 < r.1 + ℓ → v j = 0) :
    List.ofFn v = List.ofFn (fun i : Fin r.1 ↦ v ⟨i.1, by omega⟩) ++
      v r :: (List.replicate (ℓ - 1) 0 ++ v ⟨r.1 + ℓ, by omega⟩ ::
        List.ofFn (fun i : Fin (n - (r.1 + ℓ)) ↦ v ⟨r.1 + ℓ + 1 + i.1, by omega⟩)) := by
  refine List.ext_getElem (by
    simp only [List.length_append, List.length_ofFn, List.length_cons, List.length_replicate]
    omega) fun i hi₁ hi₂ ↦ ?_
  rw [List.getElem_ofFn]
  by_cases hir : i < r.1
  · refine Eq.trans ?_ (getElem_append_left_eq r.1 List.length_ofFn hi₂ hir).symm
    rw [List.getElem_ofFn]
  · refine Eq.trans ?_ (getElem_append_right_eq r.1 List.length_ofFn hi₂ (by omega)).symm
    rcases eq_or_lt_of_le (show r.1 ≤ i by omega) with hreq | hrlt
    · exact (congrArg v (Fin.ext hreq.symm)).trans (getElem_cons_zero_eq (by omega) _).symm
    · refine Eq.trans ?_ (getElem_cons_succ_eq (j := i - r.1 - 1) (by omega) _).symm
      by_cases himid : i - r.1 - 1 < ℓ - 1
      · refine Eq.trans ?_ (getElem_append_left_eq (ℓ - 1) List.length_replicate _ himid).symm
        rw [List.getElem_replicate]
        exact hzero ⟨i, (List.length_ofFn (f := v)) ▸ hi₁⟩ hrlt (by dsimp; omega)
      · refine Eq.trans ?_ (getElem_append_right_eq (ℓ - 1) List.length_replicate _ (by omega)).symm
        rcases eq_or_lt_of_le (show r.1 + ℓ ≤ i by omega) with hseq | hslt
        · exact (congrArg v (Fin.ext (by dsimp; omega))).trans
            (getElem_cons_zero_eq (by omega) _).symm
        · refine Eq.trans ?_ (getElem_cons_succ_eq (j := i - (r.1 + ℓ) - 1) (by omega) _).symm
          rw [List.getElem_ofFn]; exact congrArg v (Fin.ext (by dsimp; omega))

/-- Step-list factor identity for `rightShiftPath`: `μ` contains a contiguous factor $E N^\ell$
replaced by $N^\ell E$ in `rightShiftPath μ r ℓ h1 h2`. -/
theorem toLatticePath_steps_rightShiftPath {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν)
    (r : Fin (n + 1)) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (h1 : 1 ≤ μ.rowSteps r) (h2 : r.1 + ℓ ≤ n)
    (hzero : ∀ j : Fin (n + 1), r.1 < j.1 → j.1 < r.1 + ℓ → μ.rowSteps j = 0) :
    ∃ A C : List Bool,
      μ.toLatticePath.steps = A ++ [false] ++ List.replicate ℓ true ++ C ∧
        (rightShiftPath μ r ℓ h1 h2).toLatticePath.steps =
          A ++ List.replicate ℓ true ++ [false] ++ C := by
  let pre := List.ofFn fun i : Fin r.1 ↦ μ.rowSteps ⟨i.1, by omega⟩
  let post := List.ofFn fun i : Fin (n - (r.1 + ℓ)) ↦ μ.rowSteps ⟨r.1 + ℓ + 1 + i.1, by omega⟩
  let a := μ.rowSteps r - 1
  let b := μ.rowSteps ⟨r.1 + ℓ, by omega⟩
  have hℓ_eq : (ℓ - 1) + 1 = ℓ := by omega
  refine ⟨stepsOfRowList (pre ++ [a]), stepsOfRowList (b :: post), ?_, ?_⟩
  · rw [NuPath.toLatticePath_steps, list_ofFn_rightShift μ.rowSteps r hℓ h2 hzero,
      show μ.rowSteps r = a + 1 by dsimp [a]; omega]
    simpa [hℓ_eq] using stepsOfRowList_rightShift_before pre a b (ℓ - 1) post
  · have hzero' : ∀ j : Fin (n + 1), r.1 < j.1 → j.1 < r.1 + ℓ →
        (rightShiftPath μ r ℓ h1 h2).rowSteps j = 0 := fun j hj1 hj2 ↦ by
      rw [rowSteps_rightShiftPath_of_pos μ r hℓ h1 h2, ite_eq_right (Fin.ne_of_val_ne (by omega)),
        ite_eq_right (Fin.ne_of_val_ne (by dsimp; omega))]
      exact hzero j hj1 hj2
    rw [NuPath.toLatticePath_steps,
      list_ofFn_rightShift (rightShiftPath μ r ℓ h1 h2).rowSteps r hℓ h2 hzero']
    have hpre : List.ofFn (fun i : Fin r.1 ↦
        (rightShiftPath μ r ℓ h1 h2).rowSteps ⟨i.1, by omega⟩) = pre :=
      List.ofFn_inj.mpr (funext fun i ↦ by
        rw [rowSteps_rightShiftPath_of_pos μ r hℓ h1 h2,
          ite_eq_right (Fin.ne_of_val_ne (by dsimp; omega)),
          ite_eq_right (Fin.ne_of_val_ne (by dsimp; omega))])
    have hpost : List.ofFn (fun i : Fin (n - (r.1 + ℓ)) ↦
        (rightShiftPath μ r ℓ h1 h2).rowSteps ⟨r.1 + ℓ + 1 + i.1, by omega⟩) = post :=
      List.ofFn_inj.mpr (funext fun i ↦ by
        rw [rowSteps_rightShiftPath_of_pos μ r hℓ h1 h2,
          ite_eq_right (Fin.ne_of_val_ne (by dsimp; omega)),
          ite_eq_right (Fin.ne_of_val_ne (by dsimp; omega))])
    have hr : (rightShiftPath μ r ℓ h1 h2).rowSteps r = a := by
      rw [rowSteps_rightShiftPath_of_pos μ r hℓ h1 h2, ite_eq_left rfl]
    have hs : (rightShiftPath μ r ℓ h1 h2).rowSteps ⟨r.1 + ℓ, by omega⟩ = b + 1 := by
      rw [rowSteps_rightShiftPath_of_pos μ r hℓ h1 h2,
        ite_eq_right (Fin.ne_of_val_ne (by dsimp; omega)), ite_eq_left rfl]
    rw [hpre, hpost, hr, hs]
    simpa [hℓ_eq] using stepsOfRowList_rightShift_after pre a b (ℓ - 1) post

end StepListFactors

section LinearIntervals

/-- A nontrivial interval `[x, y]` of length `ℓ ≥ 1` in `NuDyck ν` is a *left interval* if `y`
is obtained from `x` by shifting `ℓ` East steps across one North step ($E^\ell N \to N E^\ell$). -/
def IsDyckLeftInterval {n : ℕ} {ν : Fin (n + 1) → ℕ} (x y : NuDyck ν) (ℓ : ℕ) : Prop :=
  1 ≤ ℓ ∧ ∃ (k : Fin n) (hk : ℓ ≤ x.path.rowSteps k.castSucc),
    y.path = leftShiftPath x.path k ℓ hk

/-- Definitional equality for `IsDyckLeftInterval`. -/
theorem isDyckLeftInterval_def {n : ℕ} {ν : Fin (n + 1) → ℕ} (x y : NuDyck ν) (ℓ : ℕ) :
    IsDyckLeftInterval x y ℓ =
      (1 ≤ ℓ ∧ ∃ (k : Fin n) (hk : ℓ ≤ x.path.rowSteps k.castSucc),
        y.path = leftShiftPath x.path k ℓ hk) := rfl

/-- Logical expansion of `IsDyckLeftInterval`. -/
@[grind =] theorem isDyckLeftInterval_iff {n : ℕ} {ν : Fin (n + 1) → ℕ} (x y : NuDyck ν)
    (ℓ : ℕ) :
    IsDyckLeftInterval x y ℓ ↔
      1 ≤ ℓ ∧ ∃ (k : Fin n) (hk : ℓ ≤ x.path.rowSteps k.castSucc),
        y.path = leftShiftPath x.path k ℓ hk := Iff.rfl

/-- A nontrivial interval `[x, y]` of length `ℓ ≥ 1` in `NuDyck ν` is a *right interval* if `y`
is obtained from `x` by shifting a single East step across `ℓ` consecutive North steps
($E N^\ell \to N^\ell E$). -/
def IsDyckRightInterval {n : ℕ} {ν : Fin (n + 1) → ℕ} (x y : NuDyck ν) (ℓ : ℕ) : Prop :=
  1 ≤ ℓ ∧ ∃ (r : Fin (n + 1)) (h1 : 1 ≤ x.path.rowSteps r) (h2 : r.1 + ℓ ≤ n),
    (∀ j : Fin (n + 1), r.1 < j.1 → j.1 < r.1 + ℓ → x.path.rowSteps j = 0) ∧
    y.path = rightShiftPath x.path r ℓ h1 h2

/-- Definitional equality for `IsDyckRightInterval`. -/
theorem isDyckRightInterval_def {n : ℕ} {ν : Fin (n + 1) → ℕ} (x y : NuDyck ν) (ℓ : ℕ) :
    IsDyckRightInterval x y ℓ =
      (1 ≤ ℓ ∧ ∃ (r : Fin (n + 1)) (h1 : 1 ≤ x.path.rowSteps r) (h2 : r.1 + ℓ ≤ n),
        (∀ j : Fin (n + 1), r.1 < j.1 → j.1 < r.1 + ℓ → x.path.rowSteps j = 0) ∧
        y.path = rightShiftPath x.path r ℓ h1 h2) := rfl

/-- Logical expansion of `IsDyckRightInterval`. -/
@[grind =] theorem isDyckRightInterval_iff {n : ℕ} {ν : Fin (n + 1) → ℕ} (x y : NuDyck ν)
    (ℓ : ℕ) :
    IsDyckRightInterval x y ℓ ↔
      1 ≤ ℓ ∧ ∃ (r : Fin (n + 1)) (h1 : 1 ≤ x.path.rowSteps r) (h2 : r.1 + ℓ ≤ n),
        (∀ j : Fin (n + 1), r.1 < j.1 → j.1 < r.1 + ℓ → x.path.rowSteps j = 0) ∧
        y.path = rightShiftPath x.path r ℓ h1 h2 := Iff.rfl

private lemma eastHeights_append (y₀ : ℤ) (s₁ s₂ : List Bool) :
    CylindricPartition.eastHeights y₀ (s₁ ++ s₂) =
      CylindricPartition.eastHeights y₀ s₁ ++
        CylindricPartition.eastHeights (y₀ + (s₁.count true : ℤ)) s₂ := by
  induction s₁ generalizing y₀ with
  | nil => simp
  | cons b s ih =>
    cases b <;> [simp [ih]; (simp only [List.cons_append, CylindricPartition.eastHeights_cons_true,
      List.count_cons_self, ih]; congr 2; omega)]

private lemma eastHeights_replicate_false (y₀ : ℤ) (ℓ : ℕ) :
    CylindricPartition.eastHeights y₀ (List.replicate ℓ false) = List.replicate ℓ y₀ := by
  induction ℓ with | zero => simp | succ ℓ ih => simp [List.replicate_succ, ih]

private lemma eastHeights_replicate_true (y₀ : ℤ) (ℓ : ℕ) :
    CylindricPartition.eastHeights y₀ (List.replicate ℓ true) = [] := by
  induction ℓ generalizing y₀ with | zero => simp | succ ℓ ih => simp [List.replicate_succ, ih]

private lemma toLatticePath_count_true {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν) :
    μ.toLatticePath.steps.count true = n := by
  rw [NuPath.toLatticePath_steps, count_true_stepsOfRowList _ (by simp), List.length_ofFn]; omega

/-- Geometric step-word characterization of left intervals in `NuDyck ν`: `[x, y]` is a left
interval of length `ℓ` if and only if `1 ≤ ℓ` and `y` is obtained from `x` by replacing a
contiguous factor $E^\ell N$ (`List.replicate ℓ false ++ [true]`) with $N E^\ell$
(`[true] ++ List.replicate ℓ false`). -/
theorem nuDyck_isLeftInterval_iff_steps {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {x y : NuDyck ν} {ℓ : ℕ} :
    IsDyckLeftInterval x y ℓ ↔
      1 ≤ ℓ ∧ ∃ A C : List Bool,
        x.path.toLatticePath.steps = A ++ List.replicate ℓ false ++ [true] ++ C ∧
          y.path.toLatticePath.steps = A ++ [true] ++ List.replicate ℓ false ++ C := by
  rw [isDyckLeftInterval_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨k, hk, hy⟩ ↦ ?_, fun ⟨A, C, hx_steps, hy_steps⟩ ↦ ?_⟩
  · obtain ⟨A, C, hx_steps, hy_steps⟩ := toLatticePath_steps_leftShiftPath x.path k ℓ hk
    exact ⟨A, C, hx_steps, hy ▸ hy_steps⟩
  · have hct := toLatticePath_count_true x.path; rw [hx_steps] at hct
    simp only [List.count_append, List.count_replicate, beq_iff_eq, Bool.false_eq_true,
      ↓reduceIte, List.count_cons_self, List.count_nil] at hct
    let k : Fin n := ⟨A.count true, by omega⟩
    have hex : CylindricPartition.eastHeights 0 x.path.toLatticePath.steps =
        CylindricPartition.eastHeights 0 A ++ List.replicate ℓ (k.1 : ℤ) ++
          CylindricPartition.eastHeights ((k.1 : ℤ) + 1) C := by
      rw [hx_steps]; simp only [List.append_assoc, eastHeights_append, eastHeights_replicate_false,
        List.singleton_append, CylindricPartition.eastHeights_cons_true, List.count_replicate,
        beq_iff_eq, Bool.false_eq_true, ↓reduceIte, zero_add]; rfl
    have hey : CylindricPartition.eastHeights 0 y.path.toLatticePath.steps =
        CylindricPartition.eastHeights 0 A ++ List.replicate ℓ ((k.1 : ℤ) + 1) ++
          CylindricPartition.eastHeights ((k.1 : ℤ) + 1) C := by
      rw [hy_steps]; simp only [List.append_assoc, List.singleton_append, eastHeights_append,
        CylindricPartition.eastHeights_cons_true, eastHeights_replicate_false, zero_add,
        List.count_cons_self, List.count_replicate, beq_iff_eq, Bool.false_eq_true, ↓reduceIte]; rfl
    have hk : ℓ ≤ x.path.rowSteps k.castSucc := by
      rw [← x.path.count_eastHeights_toLatticePath k.castSucc, hex, Fin.val_castSucc]
      simp only [List.count_append, List.count_replicate_self]; omega
    refine ⟨k, hk, NuPath.ext (funext fun i ↦ ?_)⟩
    rw [rowSteps_leftShiftPath, ← y.path.count_eastHeights_toLatticePath i, hey]
    have hxi := x.path.count_eastHeights_toLatticePath i; rw [hex] at hxi
    by_cases hi1 : i = k.castSucc
    · subst hi1; have hne : ¬ ((k.1 : ℤ) + 1 = (k.1 : ℤ)) := by omega
      simp only [Fin.val_castSucc, ↓reduceIte, List.count_append, List.count_replicate,
        beq_iff_eq, hne] at hxi ⊢; omega
    · by_cases hi2 : i = k.succ
      · subst hi2
        have hne : ¬ ((k.1 : ℤ) = ((k.succ.1 : ℕ) : ℤ)) := by rw [Fin.val_succ]; omega
        have heq : (k.1 : ℤ) + 1 = ((k.succ.1 : ℕ) : ℤ) := by rw [Fin.val_succ]; push_cast; rfl
        simp only [hi1, ↓reduceIte, List.count_append, List.count_replicate, beq_iff_eq, hne,
          heq] at hxi ⊢; omega
      · have hne1 : ¬ ((k.1 : ℤ) = (i.1 : ℤ)) :=
          fun h ↦ hi1 (Fin.ext (by rw [Fin.val_castSucc]; omega))
        have hne2 : ¬ ((k.1 : ℤ) + 1 = (i.1 : ℤ)) :=
          fun h ↦ hi2 (Fin.ext (by rw [Fin.val_succ]; omega))
        simp only [hi1, hi2, ↓reduceIte, List.count_append, List.count_replicate, beq_iff_eq,
          hne1, hne2] at hxi ⊢; omega

/-- Geometric step-word characterization of right intervals in `NuDyck ν`: `[x, y]` is a right
interval of length `ℓ` if and only if `1 ≤ ℓ` and `y` is obtained from `x` by replacing a
contiguous factor $E N^\ell$ (`[false] ++ List.replicate ℓ true`) with $N^\ell E$
(`List.replicate ℓ true ++ [false]`). -/
theorem nuDyck_isRightInterval_iff_steps {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {x y : NuDyck ν} {ℓ : ℕ} :
    IsDyckRightInterval x y ℓ ↔
      1 ≤ ℓ ∧ ∃ A C : List Bool,
        x.path.toLatticePath.steps = A ++ [false] ++ List.replicate ℓ true ++ C ∧
          y.path.toLatticePath.steps = A ++ List.replicate ℓ true ++ [false] ++ C := by
  rw [isDyckRightInterval_iff]
  refine ⟨fun ⟨hℓ, r, h1, h2, hzero, hy⟩ ↦ ⟨hℓ, ?_⟩, fun ⟨hℓ, A, C, hx_steps, hy_steps⟩ ↦ ?_⟩
  · obtain ⟨A, C, hx_steps, hy_steps⟩ := toLatticePath_steps_rightShiftPath x.path r hℓ h1 h2 hzero
    exact ⟨A, C, hx_steps, hy ▸ hy_steps⟩
  · have hct := toLatticePath_count_true x.path; rw [hx_steps] at hct
    simp only [List.count_append, List.count_cons_of_ne (by decide : false ≠ true),
      List.count_nil, List.count_replicate_self] at hct
    let r : Fin (n + 1) := ⟨A.count true, by omega⟩
    have h2 : r.1 + ℓ ≤ n := by dsimp only [r]; omega
    have hex : CylindricPartition.eastHeights 0 x.path.toLatticePath.steps =
        CylindricPartition.eastHeights 0 A ++ [(r.1 : ℤ)] ++
          CylindricPartition.eastHeights ((r.1 : ℤ) + (ℓ : ℤ)) C := by
      rw [hx_steps]; simp only [List.append_assoc, List.singleton_append, eastHeights_append,
        CylindricPartition.eastHeights_cons_false, eastHeights_replicate_true, zero_add,
        List.count_cons_of_ne (by decide : false ≠ true), List.count_replicate_self]; rfl
    have hey : CylindricPartition.eastHeights 0 y.path.toLatticePath.steps =
        CylindricPartition.eastHeights 0 A ++ [(r.1 : ℤ) + (ℓ : ℤ)] ++
          CylindricPartition.eastHeights ((r.1 : ℤ) + (ℓ : ℤ)) C := by
      rw [hy_steps]; simp only [List.append_assoc, List.singleton_append, eastHeights_append,
        eastHeights_replicate_true, List.nil_append, List.count_replicate_self,
        CylindricPartition.eastHeights_cons_false, zero_add]; rfl
    have h1 : 1 ≤ x.path.rowSteps r := by
      rw [← x.path.count_eastHeights_toLatticePath r, hex]
      simp only [List.count_append, List.count_cons_self, List.count_nil]; omega
    have hzero : ∀ j : Fin (n + 1), r.1 < j.1 → j.1 < r.1 + ℓ → x.path.rowSteps j = 0 := by
      intro j hj1 hj2; rw [← x.path.count_eastHeights_toLatticePath j, hex]
      have hcA : (CylindricPartition.eastHeights 0 A).count (j.1 : ℤ) = 0 := by
        rw [List.count_eq_zero]; intro hmem
        have hb := (CylindricPartition.eastHeights_bounds 0 A _ hmem).2
        dsimp only [r] at hj1; omega
      have hcC : (CylindricPartition.eastHeights ((r.1 : ℤ) + (ℓ : ℤ)) C).count (j.1 : ℤ) = 0 := by
        rw [List.count_eq_zero]; intro hmem
        have hb := (CylindricPartition.eastHeights_bounds _ C _ hmem).1; omega
      simp [hcA, hcC, List.count_cons_of_ne (show (r.1 : ℤ) ≠ (j.1 : ℤ) by omega)]
    refine ⟨hℓ, r, h1, h2, hzero, NuPath.ext (funext fun i ↦ ?_)⟩
    rw [rowSteps_rightShiftPath_of_pos x.path r hℓ h1 h2,
      ← y.path.count_eastHeights_toLatticePath i, hey]
    have hxi := x.path.count_eastHeights_toLatticePath i; rw [hex] at hxi
    by_cases hi1 : i = r
    · subst hi1; have hne : (r.1 : ℤ) + (ℓ : ℤ) ≠ (r.1 : ℤ) := by omega
      simp only [↓reduceIte, List.count_append, List.count_cons_self, List.count_nil,
        List.count_cons_of_ne hne] at hxi ⊢; omega
    · by_cases hi2 : i = ⟨r.1 + ℓ, by omega⟩
      · rw [ite_eq_right hi1, ite_eq_left hi2]; rw [hi2] at hxi ⊢
        have hne : (r.1 : ℤ) ≠ (((⟨r.1 + ℓ, by omega⟩ : Fin (n + 1)).1 : ℕ) : ℤ) := by
          dsimp only; omega
        have heq : (r.1 : ℤ) + (ℓ : ℤ) =
            (((⟨r.1 + ℓ, by omega⟩ : Fin (n + 1)).1 : ℕ) : ℤ) := by dsimp only; push_cast; rfl
        simp only [List.count_append, List.count_cons_of_ne hne, heq,
          List.count_cons_self, List.count_nil] at hxi ⊢; omega
      · have hne1 : (r.1 : ℤ) ≠ (i.1 : ℤ) := fun h ↦ hi1 (Fin.ext (by omega))
        have hne2 : (r.1 : ℤ) + (ℓ : ℤ) ≠ (i.1 : ℤ) :=
          fun h ↦ hi2 (Fin.ext (by dsimp only; omega))
        simp only [hi1, hi2, ↓reduceIte, List.count_append, List.count_cons_of_ne hne1,
          List.count_cons_of_ne hne2, List.count_nil] at hxi ⊢; omega

/-- Covering relations `x ⋖ y` in the $\nu$-Dyck lattice consist precisely of transforming a
valley $EN$ (`[false, true]`) into a peak $NE$ (`[true, false]`) in the step sequence of `x`. -/
theorem nuDyck_covBy_iff_valleyFlip {n : ℕ} {ν : Fin (n + 1) → ℕ} {x y : NuDyck ν} :
    x ⋖ y ↔ ∃ A C : List Bool,
      x.path.toLatticePath.steps = A ++ [false, true] ++ C ∧
        y.path.toLatticePath.steps = A ++ [true, false] ++ C := by
  have hl : x ⋖ y ↔ IsDyckLeftInterval x y 1 := by
    rw [NuDyck.covBy_iff, isDyckLeftInterval_iff]
    exact ⟨fun ⟨k, hk, hy⟩ ↦ ⟨le_rfl, k, hk, by rw [leftShiftPath_one]; exact hy⟩,
      fun ⟨_, k, hk, hy⟩ ↦ ⟨k, hk, by rwa [leftShiftPath_one] at hy⟩⟩
  rw [hl, nuDyck_isLeftInterval_iff_steps]; simp [List.replicate_one, List.append_assoc]

/-- Every left interval of length `ℓ ≥ 1` in `NuDyck ν` is a linear interval of length `ℓ`. -/
theorem IsDyckLeftInterval.isLinearInterval {n : ℕ} {ν : Fin (n + 1) → ℕ} {x y : NuDyck ν}
    {ℓ : ℕ} (h : IsDyckLeftInterval x y ℓ) : Order.IsLinearInterval x y ℓ := by
  rcases h with ⟨hℓ, k, hk, hy⟩
  suffices hgen : ∀ (m : ℕ) (hm : 1 ≤ m) (y : NuDyck ν) (hk : m ≤ x.path.rowSteps k.castSucc),
      y.path = leftShiftPath x.path k m hk → Order.IsLinearInterval x y m from hgen ℓ hℓ y hk hy
  intro m hm; induction m, hm using Nat.le_induction with
  | base =>
    intro y hk hy; rw [leftShiftPath_one] at hy
    exact Order.isLinearInterval_one_iff.mpr (NuDyck.covBy_iff.mpr ⟨k, hk, hy⟩)
  | succ m hm ih =>
    intro y hk hy
    let y' : NuDyck ν := ⟨leftShiftPath x.path k m (by omega)⟩
    have hcov : y' ⋖ y := NuDyck.covBy_iff.mpr ⟨k, by
      change 1 ≤ (leftShiftPath x.path k m (by omega)).rowSteps k.castSucc
      rw [rowSteps_leftShiftPath, ite_eq_left rfl]; omega,
      by rw [hy, ← valleyFlip_leftShiftPath x.path k m hk]⟩
    refine Order.isLinearInterval_of_covBy_of_isLinearInterval (ih y' (by omega) rfl) hcov
      fun z hxz hzy j ↦ ?_
    by_cases hjk : j = k.castSucc
    · subst hjk
      have heq_other : ∀ i : Fin (n + 1), i ≠ k.castSucc →
          TauCeti.prefixSum (i.1 + 1) z.path.rowSteps =
            TauCeti.prefixSum (i.1 + 1) y.path.rowSteps := fun i hi ↦ by
        have hne : i.1 + 1 ≠ k.1 + 1 := fun h ↦ hi (Fin.ext (by rw [Fin.val_castSucc]; omega))
        have h1 := NuDyck.le_iff.mp hzy.le i
        have h2 : TauCeti.prefixSum (i.1 + 1) y.path.rowSteps =
            TauCeti.prefixSum (i.1 + 1) x.path.rowSteps := by
          rw [hy, prefixSum_leftShiftPath, ite_eq_right hne]
        have h3 := NuDyck.le_iff.mp hxz i; omega
      have hlt : TauCeti.prefixSum (k.1 + 1) y.path.rowSteps <
          TauCeti.prefixSum (k.1 + 1) z.path.rowSteps := by
        have hle := NuDyck.le_iff.mp hzy.le k.castSucc; rw [Fin.val_castSucc] at hle
        rcases eq_or_lt_of_le hle with heq | hlt
        · exfalso; apply hzy.ne; refine NuDyck.ext (NuPath.ext_of_prefixSum fun i ↦ ?_)
          by_cases hi : i = k.castSucc <;> [ (subst hi; rw [Fin.val_castSucc]; exact heq.symm);
            exact heq_other i hi]
        · exact hlt
      change TauCeti.prefixSum (k.castSucc.1 + 1) y'.path.rowSteps ≤
        TauCeti.prefixSum (k.castSucc.1 + 1) z.path.rowSteps
      rw [Fin.val_castSucc, prefixSum_leftShiftPath, ite_eq_left rfl]
      rw [hy, prefixSum_leftShiftPath, ite_eq_left rfl] at hlt
      have hpos := hk.trans (val_le_prefixSum_local x.path.rowSteps k.castSucc); omega
    · have hne : j.1 + 1 ≠ k.1 + 1 := fun h ↦ hjk (Fin.ext (by rw [Fin.val_castSucc]; omega))
      change TauCeti.prefixSum (j.1 + 1) y'.path.rowSteps ≤
        TauCeti.prefixSum (j.1 + 1) z.path.rowSteps
      rw [prefixSum_leftShiftPath, ite_eq_right hne]
      have hy_eq : TauCeti.prefixSum (j.1 + 1) y.path.rowSteps =
          TauCeti.prefixSum (j.1 + 1) x.path.rowSteps := by
        rw [hy, prefixSum_leftShiftPath, ite_eq_right hne]
      exact hy_eq.symm.trans_le (NuDyck.le_iff.mp hzy.le j)

/-- Every right interval of length `ℓ ≥ 1` in `NuDyck ν` is a linear interval of length `ℓ`. -/
theorem IsDyckRightInterval.isLinearInterval {n : ℕ} {ν : Fin (n + 1) → ℕ} {x y : NuDyck ν}
    {ℓ : ℕ} (h : IsDyckRightInterval x y ℓ) : Order.IsLinearInterval x y ℓ := by
  rcases h with ⟨hℓ, r, h1, h2, hzero, hy⟩
  suffices hgen : ∀ (m : ℕ) (hm : 1 ≤ m) (y : NuDyck ν) (h2 : r.1 + m ≤ n),
      (∀ j : Fin (n + 1), r.1 < j.1 → j.1 < r.1 + m → x.path.rowSteps j = 0) →
      y.path = rightShiftPath x.path r m h1 h2 → Order.IsLinearInterval x y m from
    hgen ℓ hℓ y h2 hzero hy
  intro m hm; induction m, hm using Nat.le_induction with
  | base =>
    intro y h2 _ hy; rw [rightShiftPath_one] at hy
    exact Order.isLinearInterval_one_iff.mpr (NuDyck.covBy_iff.mpr ⟨⟨r.1, h2⟩, h1, hy⟩)
  | succ m hm ih =>
    intro y h2 hzero hy
    let y' : NuDyck ν := ⟨rightShiftPath x.path r m h1 (by omega)⟩
    have hcov : y' ⋖ y := NuDyck.covBy_iff.mpr ⟨⟨r.1 + m, by omega⟩, by
      change 1 ≤ y'.path.rowSteps ⟨r.1 + m, by omega⟩
      rw [rowSteps_rightShiftPath_of_pos x.path r hm h1 (by omega),
        ite_eq_right (Fin.ne_of_val_ne (by dsimp; omega)), ite_eq_left rfl]; omega,
      by rw [hy, ← valleyFlip_rightShiftPath x.path r m h1 h2]⟩
    refine Order.isLinearInterval_of_covBy_of_isLinearInterval
      (ih y' (by omega) (fun j hj1 hj2 ↦ hzero j hj1 (by omega)) rfl) hcov fun z hxz hzy ↦ ?_
    have hconst_d : ∀ d : ℕ, r.1 + 1 + d ≤ r.1 + (m + 1) →
        TauCeti.prefixSum (r.1 + 1 + d) x.path.rowSteps =
          TauCeti.prefixSum (r.1 + 1) x.path.rowSteps := by
      intro d; induction d with
      | zero => intro _; simp
      | succ d ihd =>
        intro hle; have hlt : r.1 + 1 + d < n + 1 := by omega
        rw [show r.1 + 1 + (d + 1) = (r.1 + 1 + d) + 1 by omega, TauCeti.prefixSum_succ hlt,
          ihd (by omega), hzero ⟨r.1 + 1 + d, hlt⟩ (by dsimp; omega) (by dsimp; omega), add_zero]
    have hconst : ∀ t : ℕ, r.1 + 1 ≤ t → t ≤ r.1 + (m + 1) →
        TauCeti.prefixSum t x.path.rowSteps = TauCeti.prefixSum (r.1 + 1) x.path.rowSteps :=
      fun t ht1 ht2 ↦ by obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht1; exact hconst_d d ht2
    have hpos := h1.trans (val_le_prefixSum_local x.path.rowSteps r)
    obtain ⟨j₀, hj₀⟩ : ∃ j : Fin (n + 1), TauCeti.prefixSum (j.1 + 1) y.path.rowSteps <
        TauCeti.prefixSum (j.1 + 1) z.path.rowSteps := by
      by_contra hnone; push Not at hnone
      exact hzy.ne (NuDyck.ext (NuPath.ext_of_prefixSum fun j ↦
        le_antisymm (hnone j) (NuDyck.le_iff.mp hzy.le j)))
    have hj₀_range : r.1 + 1 ≤ j₀.1 + 1 ∧ j₀.1 + 1 ≤ r.1 + (m + 1) := by
      by_contra hnot
      have hyx : TauCeti.prefixSum (j₀.1 + 1) y.path.rowSteps =
          TauCeti.prefixSum (j₀.1 + 1) x.path.rowSteps := by
        rw [hy, prefixSum_rightShiftPath, ite_eq_right hnot]
      have hzx := NuDyck.le_iff.mp hxz j₀; omega
    have hz_j₀ : TauCeti.prefixSum (j₀.1 + 1) z.path.rowSteps =
        TauCeti.prefixSum (r.1 + 1) x.path.rowSteps := by
      have hy_j₀ : TauCeti.prefixSum (j₀.1 + 1) y.path.rowSteps =
          TauCeti.prefixSum (r.1 + 1) x.path.rowSteps - 1 := by
        rw [hy, prefixSum_rightShiftPath, ite_eq_left hj₀_range, hconst _ hj₀_range.1 hj₀_range.2]
      have hzx_j₀ := (NuDyck.le_iff.mp hxz j₀).trans_eq (hconst _ hj₀_range.1 hj₀_range.2)
      omega
    have hz_top : TauCeti.prefixSum (r.1 + m + 1) z.path.rowSteps =
        TauCeti.prefixSum (r.1 + 1) x.path.rowSteps := by
      have hmono : TauCeti.prefixSum (j₀.1 + 1) z.path.rowSteps ≤
          TauCeti.prefixSum (r.1 + m + 1) z.path.rowSteps :=
        TauCeti.monotone_prefixSum (fun _ ↦ Nat.zero_le _) (by omega)
      have hle_x : TauCeti.prefixSum (r.1 + m + 1) z.path.rowSteps ≤
          TauCeti.prefixSum (r.1 + 1) x.path.rowSteps :=
        (NuDyck.le_iff.mp hxz ⟨r.1 + m, by omega⟩).trans_eq
          (hconst (r.1 + m + 1) (by omega) (by omega))
      omega
    intro j; rw [prefixSum_rightShiftPath]; split_ifs with hmid
    · have hy_j : TauCeti.prefixSum (j.1 + 1) y.path.rowSteps =
          TauCeti.prefixSum (j.1 + 1) x.path.rowSteps - 1 := by
        rw [hy, prefixSum_rightShiftPath, ite_eq_left ⟨hmid.1, by omega⟩]
      exact hy_j.symm.trans_le (NuDyck.le_iff.mp hzy.le j)
    · by_cases htop : j.1 + 1 = r.1 + m + 1
      · rw [htop, hz_top, hconst (r.1 + m + 1) (by omega) (by omega)]
      · have hy_j : TauCeti.prefixSum (j.1 + 1) y.path.rowSteps =
            TauCeti.prefixSum (j.1 + 1) x.path.rowSteps := by
          rw [hy, prefixSum_rightShiftPath, ite_eq_right (by omega)]
        exact hy_j.symm.trans_le (NuDyck.le_iff.mp hzy.le j)

private lemma prefixSum_lt_leftShiftPath_iff {n : ℕ} {ν : Fin (n + 1) → ℕ}
    (μ : NuPath ν) (k : Fin n) {ℓ : ℕ} (hk : ℓ ≤ μ.rowSteps k.castSucc) (hℓ : 1 ≤ ℓ)
    (j : Fin (n + 1)) :
    TauCeti.prefixSum (j.1 + 1) (leftShiftPath μ k ℓ hk).rowSteps <
      TauCeti.prefixSum (j.1 + 1) μ.rowSteps ↔ j = k.castSucc := by
  rw [prefixSum_leftShiftPath]; split_ifs with hjk
  · have hj : j = k.castSucc := Fin.ext (by rw [Fin.val_castSucc]; omega)
    subst hj
    have hpos : ℓ ≤ TauCeti.prefixSum (k.castSucc.1 + 1) μ.rowSteps :=
      hk.trans (val_le_prefixSum_local μ.rowSteps k.castSucc)
    simp only [Fin.val_castSucc] at hpos ⊢; rw [iff_true]; omega
  · simp [show j ≠ k.castSucc from fun h ↦ hjk (by subst h; rfl)]

private lemma prefixSum_lt_rightShiftPath_iff {n : ℕ} {ν : Fin (n + 1) → ℕ}
    (μ : NuPath ν) (r : Fin (n + 1)) {ℓ : ℕ}
    (h1 : 1 ≤ μ.rowSteps r) (h2 : r.1 + ℓ ≤ n) (j : Fin (n + 1)) :
    TauCeti.prefixSum (j.1 + 1) (rightShiftPath μ r ℓ h1 h2).rowSteps <
      TauCeti.prefixSum (j.1 + 1) μ.rowSteps ↔ r.1 ≤ j.1 ∧ j.1 < r.1 + ℓ := by
  rw [prefixSum_rightShiftPath]; split_ifs with hmid
  · have hpos : 1 ≤ TauCeti.prefixSum (j.1 + 1) μ.rowSteps :=
      (h1.trans (val_le_prefixSum_local μ.rowSteps r)).trans
        (TauCeti.monotone_prefixSum (fun _ ↦ Nat.zero_le _) (by omega))
    constructor <;> intro _ <;> omega
  · exact ⟨fun _ ↦ by omega, fun _ ↦ (hmid (by omega)).elim⟩

/-- For length `ℓ ≥ 2`, left intervals and right intervals in `NuDyck ν` are disjoint. -/
theorem not_isDyckLeftInterval_and_isDyckRightInterval {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {x y : NuDyck ν} {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    ¬ (IsDyckLeftInterval x y ℓ ∧ IsDyckRightInterval x y ℓ) := by
  rintro ⟨⟨hℓ1, k, hk, hyl⟩, ⟨_, r, h1, h2, _, hyr⟩⟩
  have hr0 := (prefixSum_lt_rightShiftPath_iff x.path r h1 h2 r).mpr ⟨le_rfl, by omega⟩
  have hr1 := (prefixSum_lt_rightShiftPath_iff x.path r h1 h2 ⟨r.1 + 1, by omega⟩).mpr
    ⟨by dsimp; omega, by dsimp; omega⟩
  rw [← hyr, hyl] at hr0 hr1
  have h0 : r.1 = k.1 := by
    simpa using congrArg Fin.val ((prefixSum_lt_leftShiftPath_iff x.path k hk hℓ1 r).mp hr0)
  have h1' : r.1 + 1 = k.1 := by
    simpa using congrArg Fin.val
      ((prefixSum_lt_leftShiftPath_iff x.path k hk hℓ1 ⟨r.1 + 1, by omega⟩).mp hr1)
  omega

private lemma valleyFlip_diamond_witness {n : ℕ} {ν : Fin (n + 1) → ℕ} {x y z : NuDyck ν}
    {k₁ k₂ : Fin n} (hk₁ : 1 ≤ x.path.rowSteps k₁.castSucc)
    (hk₂_z : 1 ≤ z.path.rowSteps k₂.castSucc) (hk₂_x : 1 ≤ x.path.rowSteps k₂.castSucc)
    (hne : k₂ ≠ k₁) (hz : z.path = NuDyck.valleyFlip x.path k₁ hk₁)
    (hy : y.path = NuDyck.valleyFlip z.path k₂ hk₂_z) :
    let w : NuDyck ν := ⟨NuDyck.valleyFlip x.path k₂ hk₂_x⟩
    x < w ∧ w < y ∧ w ≠ z := by
  intro w
  have hne12 : k₁.1 + 1 ≠ k₂.1 + 1 := fun h ↦ hne (Fin.ext (by omega))
  have hpos₁ : 1 ≤ TauCeti.prefixSum (k₁.1 + 1) x.path.rowSteps := by
    simpa [Fin.val_castSucc] using hk₁.trans (val_le_prefixSum_local x.path.rowSteps k₁.castSucc)
  refine ⟨(NuDyck.covBy_iff.mpr ⟨k₂, hk₂_x, rfl⟩).lt, ?_, ?_⟩
  · refine lt_of_le_of_ne (fun j ↦ ?_) (fun heq_wy ↦ ?_)
    · dsimp only [w]; simp only [hy, hz, NuDyck.prefixSum_valleyFlip]
      by_cases hj1 : j.1 + 1 = k₁.1 + 1 <;> by_cases hj2 : j.1 + 1 = k₂.1 + 1
      · exact (hne12 (hj1.symm.trans hj2)).elim
      · rw [hj1]; simp only [hne12, ↓reduceIte]; exact Nat.sub_le _ _
      · simp only [hj2, hne12.symm, ↓reduceIte, le_rfl]
      · simp only [hj1, hj2, ↓reduceIte, le_rfl]
    · have hps := congrArg (fun u : NuDyck ν ↦ TauCeti.prefixSum (k₁.1 + 1) u.path.rowSteps) heq_wy
      dsimp only [w] at hps
      simp only [hy, hz, NuDyck.prefixSum_valleyFlip, ite_eq_right hne12, ↓reduceIte] at hps; omega
  · intro hwz
    have hps := congrArg (fun u : NuDyck ν ↦ TauCeti.prefixSum (k₁.1 + 1) u.path.rowSteps) hwz
    dsimp only [w] at hps
    simp only [hz, NuDyck.prefixSum_valleyFlip, ite_eq_right hne12, ↓reduceIte] at hps; omega

/-- Characterization of length-`2` linear intervals in `NuDyck ν`: an interval `[x, y]` is a
linear interval of length `2` if and only if it is either a left interval ($E^2 N \to N E^2$) or a
right interval ($E N^2 \to N^2 E$). -/
theorem isLinearInterval_two_iff {n : ℕ} {ν : Fin (n + 1) → ℕ} {x y : NuDyck ν} :
    Order.IsLinearInterval x y 2 ↔ IsDyckLeftInterval x y 2 ∨ IsDyckRightInterval x y 2 := by
  constructor
  · intro h
    obtain ⟨z, hxz, hzy, huniq⟩ := Order.isLinearInterval_two_iff.mp h
    obtain ⟨k₁, hk₁, hz⟩ := NuDyck.covBy_iff.mp hxz
    obtain ⟨k₂, hk₂, hy⟩ := NuDyck.covBy_iff.mp hzy
    by_cases heq : k₂ = k₁
    · subst heq
      have h2 : 2 ≤ x.path.rowSteps k₂.castSucc := by
        rw [hz, NuDyck.rowSteps_valleyFlip, ite_eq_left rfl] at hk₂; omega
      have hpos : 2 ≤ TauCeti.prefixSum (k₂.1 + 1) x.path.rowSteps := by
        simpa [Fin.val_castSucc] using h2.trans (val_le_prefixSum_local x.path.rowSteps k₂.castSucc)
      refine Or.inl ⟨by omega, k₂, h2, NuPath.ext_of_prefixSum fun j ↦ ?_⟩
      simp only [hy, hz, NuDyck.prefixSum_valleyFlip, prefixSum_leftShiftPath]
      by_cases hj : j.1 + 1 = k₂.1 + 1
      · rw [hj]; simp only [↓reduceIte]; omega
      · simp only [hj, ↓reduceIte]
    · by_cases hadj : k₂.1 = k₁.1 + 1
      · have hzero : x.path.rowSteps k₁.succ = 0 := by
          by_contra hpos
          have hk₂_x : 1 ≤ x.path.rowSteps k₂.castSucc := by
            rw [show k₂.castSucc = k₁.succ from Fin.ext (by simp [hadj])]; omega
          obtain ⟨hxw, hwy, hne⟩ := valleyFlip_diamond_witness hk₁ hk₂ hk₂_x heq hz hy
          exact hne (huniq _ hxw hwy)
        have h2 : k₁.castSucc.1 + 2 ≤ n := by rw [Fin.val_castSucc]; omega
        have hpos1 : 1 ≤ TauCeti.prefixSum (k₁.1 + 1) x.path.rowSteps := by
          simpa [Fin.val_castSucc] using
            hk₁.trans (val_le_prefixSum_local x.path.rowSteps k₁.castSucc)
        have hpos2 : 1 ≤ TauCeti.prefixSum (k₁.1 + 2) x.path.rowSteps :=
          hpos1.trans (TauCeti.monotone_prefixSum (fun _ ↦ Nat.zero_le _) (by omega))
        refine Or.inr ⟨by omega, k₁.castSucc, hk₁, h2, fun j hj1 hj2 ↦ ?_,
          NuPath.ext_of_prefixSum fun j ↦ ?_⟩
        · exact (show j = k₁.succ from Fin.ext (by
            rw [Fin.val_succ]; rw [Fin.val_castSucc] at hj1 hj2; omega)) ▸ hzero
        · simp only [hy, hz, NuDyck.prefixSum_valleyFlip, prefixSum_rightShiftPath,
            Fin.val_castSucc, hadj]
          by_cases hj1 : j.1 + 1 = k₁.1 + 1
          · rw [hj1]; simp only [show k₁.1 + 1 ≠ k₁.1 + 1 + 1 by omega,
              show k₁.1 + 1 ≤ k₁.1 + 1 ∧ k₁.1 + 1 ≤ k₁.1 + 2 by omega, true_and, ↓reduceIte]
          · by_cases hj2 : j.1 + 1 = k₁.1 + 2
            · rw [hj2]; simp only [show k₁.1 + 2 = k₁.1 + 1 + 1 by omega,
                show k₁.1 + 1 + 1 ≠ k₁.1 + 1 by omega,
                show k₁.1 + 1 ≤ k₁.1 + 1 + 1 ∧ k₁.1 + 1 + 1 ≤ k₁.1 + 2 by omega,
                true_and, ↓reduceIte]
            · simp only [hj1, show j.1 + 1 ≠ k₁.1 + 1 + 1 by omega,
                show ¬ (k₁.1 + 1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ k₁.1 + 2) by omega, ↓reduceIte]
      · have hk₂_x : 1 ≤ x.path.rowSteps k₂.castSucc := by
          rw [hz, NuDyck.rowSteps_valleyFlip] at hk₂
          rwa [ite_eq_right
              (fun h ↦ heq (Fin.ext (by simpa [Fin.ext_iff] using congrArg Fin.val h))),
            ite_eq_right (fun h ↦ hadj (by simpa [Fin.ext_iff] using congrArg Fin.val h))] at hk₂
        obtain ⟨hxw, hwy, hne⟩ := valleyFlip_diamond_witness hk₁ hk₂ hk₂_x heq hz hy
        exact (hne (huniq _ hxw hwy)).elim
  · rintro (hl | hr) <;> [exact hl.isLinearInterval; exact hr.isLinearInterval]

private lemma valleyFlip_inj_index {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν)
    {k₁ k₂ : Fin n} (hk₁ : 1 ≤ μ.rowSteps k₁.castSucc) (hk₂ : 1 ≤ μ.rowSteps k₂.castSucc)
    (heq : NuDyck.valleyFlip μ k₁ hk₁ = NuDyck.valleyFlip μ k₂ hk₂) : k₁ = k₂ := by
  have hps := congrArg (fun p : NuPath ν ↦ TauCeti.prefixSum (k₁.1 + 1) p.rowSteps) heq
  rw [NuDyck.prefixSum_valleyFlip, NuDyck.prefixSum_valleyFlip, ite_eq_left rfl] at hps
  have hpos : 1 ≤ TauCeti.prefixSum (k₁.1 + 1) μ.rowSteps := by
    simpa [Fin.val_castSucc] using hk₁.trans (val_le_prefixSum_local μ.rowSteps k₁.castSucc)
  by_contra hne; rw [ite_eq_right (fun h ↦ hne (Fin.ext (by omega)))] at hps; omega

private lemma isLinearInterval_two_of_chain {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {x y'' y' y : NuDyck ν} {ℓ : ℕ} (hlin : Order.IsLinearInterval x y ℓ)
    (hxy'' : x ≤ y'') (h1 : y'' ⋖ y') (h2 : y' ⋖ y) : Order.IsLinearInterval y'' y 2 := by
  refine Order.isLinearInterval_two_iff.mpr ⟨y', h1, h2, fun w hw1 hw2 ↦ ?_⟩
  rcases hlin.isChain.total ⟨hxy''.trans hw1.le, hw2.le⟩ ⟨hxy''.trans h1.le, h2.le⟩ with hle | hge
  · exact (eq_or_lt_of_le hle).elim id fun hlt ↦ (h1.2 hw1 hlt).elim
  · exact (eq_or_lt_of_le hge).elim Eq.symm fun hlt ↦ (h2.2 hlt hw2).elim

private lemma valleyFlip_eq_of_isLeftInterval_two {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {y'' y' y : NuDyck ν} (hlin2 : Order.IsLinearInterval y'' y 2) (hy' : y' ∈ Set.Ioo y'' y)
    {k : Fin n} (hk : 2 ≤ y''.path.rowSteps k.castSucc)
    (hy : y.path = leftShiftPath y''.path k 2 hk) :
    y'.path = NuDyck.valleyFlip y''.path k (by omega) := by
  obtain ⟨_, _, _, huniq⟩ := Order.isLinearInterval_two_iff.mp hlin2
  let w : NuDyck ν := ⟨NuDyck.valleyFlip y''.path k (by omega)⟩
  have hpos : 2 ≤ TauCeti.prefixSum (k.1 + 1) y''.path.rowSteps := by
    simpa [Fin.val_castSucc] using hk.trans (val_le_prefixSum_local y''.path.rowSteps k.castSucc)
  have hw1 : y'' < w := (NuDyck.covBy_iff.mpr ⟨k, by omega, rfl⟩).lt
  have hw2 : w < y := (NuDyck.covBy_iff.mpr ⟨k, by
    change 1 ≤ (NuDyck.valleyFlip y''.path k (by omega)).rowSteps k.castSucc
    rw [NuDyck.rowSteps_valleyFlip, ite_eq_left rfl]; omega,
    NuPath.ext_of_prefixSum fun j ↦ by
      dsimp only [w]; simp only [hy, prefixSum_leftShiftPath, NuDyck.prefixSum_valleyFlip]
      by_cases hj : j.1 + 1 = k.1 + 1
      · rw [hj]; simp only [↓reduceIte]; omega
      · simp only [hj, ↓reduceIte]⟩).lt
  exact congrArg NuDyck.path ((huniq y' hy'.1 hy'.2).trans (huniq w hw1 hw2).symm)

private lemma valleyFlip_eq_of_isRightInterval_two {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {y'' y' y : NuDyck ν} (hlin2 : Order.IsLinearInterval y'' y 2) (hy' : y' ∈ Set.Ioo y'' y)
    {r : Fin (n + 1)} (hr : 1 ≤ y''.path.rowSteps r) (h2r : r.1 + 2 ≤ n)
    (hy : y.path = rightShiftPath y''.path r 2 hr h2r) :
    y'.path = NuDyck.valleyFlip y''.path ⟨r.1, by omega⟩ hr := by
  obtain ⟨_, _, _, huniq⟩ := Order.isLinearInterval_two_iff.mp hlin2
  let w : NuDyck ν := ⟨NuDyck.valleyFlip y''.path ⟨r.1, by omega⟩ hr⟩
  have hw1 : y'' < w := (NuDyck.covBy_iff.mpr ⟨⟨r.1, by omega⟩, hr, rfl⟩).lt
  have hw2 : w < y := (NuDyck.covBy_iff.mpr ⟨⟨r.1 + 1, by omega⟩, by
    change 1 ≤ (NuDyck.valleyFlip y''.path ⟨r.1, by omega⟩ hr).rowSteps ⟨r.1 + 1, by omega⟩
    rw [NuDyck.rowSteps_valleyFlip, ite_eq_right (Fin.ne_of_val_ne (by dsimp; omega)),
      ite_eq_left (Fin.ext (by dsimp))]; exact Nat.le_add_left _ _,
    NuPath.ext_of_prefixSum fun j ↦ by
      dsimp only [w]; simp only [hy, prefixSum_rightShiftPath, NuDyck.prefixSum_valleyFlip]
      by_cases hj1 : j.1 + 1 = r.1 + 1
      · rw [hj1]; simp only [show r.1 + 1 ≠ r.1 + 1 + 1 by omega,
          show r.1 + 1 ≤ r.1 + 1 ∧ r.1 + 1 ≤ r.1 + 2 by omega, true_and, ↓reduceIte]
      · by_cases hj2 : j.1 + 1 = r.1 + 2
        · rw [hj2]; simp only [show r.1 + 2 = r.1 + 1 + 1 by omega,
            show r.1 + 1 + 1 ≠ r.1 + 1 by omega,
            show r.1 + 1 ≤ r.1 + 1 + 1 ∧ r.1 + 1 + 1 ≤ r.1 + 2 by omega, true_and, ↓reduceIte]
        · simp only [hj1, show j.1 + 1 ≠ r.1 + 1 + 1 by omega,
            show ¬ (r.1 + 1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ r.1 + 2) by omega, ↓reduceIte]⟩).lt
  exact congrArg NuDyck.path ((huniq y' hy'.1 hy'.2).trans (huniq w hw1 hw2).symm)

private lemma isLinearInterval_succ_of_left {n : ℕ} {ν : Fin (n + 1) → ℕ} {x y y' : NuDyck ν}
    {m : ℕ} (hm : 2 ≤ m) (h : Order.IsLinearInterval x y (m + 1)) (hcov' : y' ⋖ y)
    {k : Fin n} (hk : m ≤ x.path.rowSteps k.castSucc)
    (hy' : y'.path = leftShiftPath x.path k m hk) :
    IsDyckLeftInterval x y (m + 1) ∨ IsDyckRightInterval x y (m + 1) := by
  have hk'' : m - 1 ≤ x.path.rowSteps k.castSucc := by omega
  let y'' : NuDyck ν := ⟨leftShiftPath x.path k (m - 1) hk''⟩
  have hlin'' : Order.IsLinearInterval x y'' (m - 1) :=
    IsDyckLeftInterval.isLinearInterval ⟨by omega, k, hk'', rfl⟩
  have hk_y'' : 1 ≤ y''.path.rowSteps k.castSucc := by
    change 1 ≤ (leftShiftPath x.path k (m - 1) hk'').rowSteps k.castSucc
    rw [rowSteps_leftShiftPath, ite_eq_left rfl]; omega
  have hpos : m ≤ TauCeti.prefixSum (k.1 + 1) x.path.rowSteps := by
    simpa [Fin.val_castSucc] using hk.trans (val_le_prefixSum_local x.path.rowSteps k.castSucc)
  have hvf_y' : y'.path = NuDyck.valleyFlip y''.path k hk_y'' := NuPath.ext_of_prefixSum fun j ↦ by
    simp only [y'', hy', NuDyck.prefixSum_valleyFlip, prefixSum_leftShiftPath]
    by_cases hj : j.1 + 1 = k.1 + 1
    · rw [hj]; simp only [↓reduceIte]; omega
    · simp only [hj, ↓reduceIte]
  have hcov'' : y'' ⋖ y' := NuDyck.covBy_iff.mpr ⟨k, hk_y'', hvf_y'⟩
  have hlin2 := isLinearInterval_two_of_chain h hlin''.le hcov'' hcov'
  rcases isLinearInterval_two_iff.mp hlin2 with
    ⟨_, k₂, hk₂, hy⟩ | ⟨_, r₂, hr₂, h2r₂, hzero₂, hy⟩
  · have hy'eq := valleyFlip_eq_of_isLeftInterval_two hlin2 ⟨hcov''.lt, hcov'.lt⟩ hk₂ hy
    cases valleyFlip_inj_index y''.path (by omega) hk_y'' (hy'eq.symm.trans hvf_y')
    have h3 : m + 1 ≤ x.path.rowSteps k.castSucc := by
      change 2 ≤ (leftShiftPath x.path k (m - 1) hk'').rowSteps k.castSucc at hk₂
      rw [rowSteps_leftShiftPath, ite_eq_left rfl] at hk₂; omega
    refine Or.inl ⟨by omega, k, h3, NuPath.ext_of_prefixSum fun j ↦ ?_⟩
    simp only [y'', hy, prefixSum_leftShiftPath]
    by_cases hj : j.1 + 1 = k.1 + 1
    · rw [hj]; simp only [↓reduceIte]; omega
    · simp only [hj, ↓reduceIte]
  · exfalso
    have hy'eq := valleyFlip_eq_of_isRightInterval_two hlin2 ⟨hcov''.lt, hcov'.lt⟩ hr₂ h2r₂ hy
    have hr₂_val : r₂.1 = k.1 := congrArg Fin.val (valleyFlip_inj_index y''.path
      (k₁ := ⟨r₂.1, by omega⟩) (k₂ := k) hr₂ hk_y'' (hy'eq.symm.trans hvf_y'))
    have hzero_k := hzero₂ k.succ (by rw [Fin.val_succ]; omega) (by rw [Fin.val_succ]; omega)
    change (leftShiftPath x.path k (m - 1) hk'').rowSteps k.succ = 0 at hzero_k
    rw [rowSteps_leftShiftPath, ite_eq_right (by simp [Fin.ext_iff]), ite_eq_left rfl] at hzero_k
    omega

private lemma isLinearInterval_succ_of_right {n : ℕ} {ν : Fin (n + 1) → ℕ} {x y y' : NuDyck ν}
    {m : ℕ} (hm : 2 ≤ m) (h : Order.IsLinearInterval x y (m + 1)) (hcov' : y' ⋖ y)
    {r : Fin (n + 1)} (h1 : 1 ≤ x.path.rowSteps r) (h2 : r.1 + m ≤ n)
    (hzero : ∀ j : Fin (n + 1), r.1 < j.1 → j.1 < r.1 + m → x.path.rowSteps j = 0)
    (hy' : y'.path = rightShiftPath x.path r m h1 h2) :
    IsDyckLeftInterval x y (m + 1) ∨ IsDyckRightInterval x y (m + 1) := by
  have h2'' : r.1 + (m - 1) ≤ n := by omega
  let y'' : NuDyck ν := ⟨rightShiftPath x.path r (m - 1) h1 h2''⟩
  have hlin'' : Order.IsLinearInterval x y'' (m - 1) :=
    IsDyckRightInterval.isLinearInterval
      ⟨by omega, r, h1, h2'', fun j hj1 hj2 ↦ hzero j hj1 (by omega), rfl⟩
  have hkm_y'' : 1 ≤ y''.path.rowSteps ⟨r.1 + (m - 1), by omega⟩ := by
    change 1 ≤ (rightShiftPath x.path r (m - 1) h1 h2'').rowSteps ⟨r.1 + (m - 1), by omega⟩
    rw [rowSteps_rightShiftPath_of_pos x.path r (by omega) h1 h2'',
      ite_eq_right (Fin.ne_of_val_ne (by dsimp; omega)), ite_eq_left rfl]; omega
  have hvf_y' : y'.path = NuDyck.valleyFlip y''.path ⟨r.1 + (m - 1), by omega⟩ hkm_y'' :=
    NuPath.ext_of_prefixSum fun j ↦ by
      simp only [y'', hy', NuDyck.prefixSum_valleyFlip, prefixSum_rightShiftPath]
      by_cases hj : j.1 + 1 = r.1 + (m - 1) + 1
      · rw [hj]; simp only [show r.1 + 1 ≤ r.1 + (m - 1) + 1 ∧ r.1 + (m - 1) + 1 ≤ r.1 + m by
          omega, show ¬ r.1 + (m - 1) + 1 ≤ r.1 + (m - 1) by omega, true_and, and_false,
          ↓reduceIte]
      · by_cases hm' : r.1 + 1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ r.1 + (m - 1)
        · simp only [hj, hm', show r.1 + 1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ r.1 + m by omega, ↓reduceIte]
        · simp only [hj, hm', show ¬ (r.1 + 1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ r.1 + m) by omega, ↓reduceIte]
  have hcov'' : y'' ⋖ y' := NuDyck.covBy_iff.mpr ⟨⟨r.1 + (m - 1), by omega⟩, hkm_y'', hvf_y'⟩
  have hlin2 := isLinearInterval_two_of_chain h hlin''.le hcov'' hcov'
  rcases isLinearInterval_two_iff.mp hlin2 with
    ⟨_, k₂, hk₂, hy⟩ | ⟨_, r₂, hr₂, h2r₂, hzero₂, hy⟩
  · exfalso
    have hy'eq := valleyFlip_eq_of_isLeftInterval_two hlin2 ⟨hcov''.lt, hcov'.lt⟩ hk₂ hy
    have hidx := valleyFlip_inj_index y''.path (k₁ := k₂) (k₂ := ⟨r.1 + (m - 1), by omega⟩)
      (by omega) hkm_y'' (hy'eq.symm.trans hvf_y')
    rw [show k₂.castSucc = ⟨r.1 + (m - 1), by omega⟩ from
      Fin.ext (by rw [Fin.val_castSucc]; exact congrArg Fin.val hidx)] at hk₂
    change 2 ≤ (rightShiftPath x.path r (m - 1) h1 h2'').rowSteps ⟨r.1 + (m - 1), by omega⟩ at hk₂
    rw [rowSteps_rightShiftPath_of_pos x.path r (by omega) h1 h2'',
      ite_eq_right (Fin.ne_of_val_ne (by dsimp; omega)), ite_eq_left rfl] at hk₂
    have hx0 := hzero ⟨r.1 + (m - 1), by omega⟩ (by dsimp; omega) (by dsimp; omega); omega
  · have hy'eq := valleyFlip_eq_of_isRightInterval_two hlin2 ⟨hcov''.lt, hcov'.lt⟩ hr₂ h2r₂ hy
    have hr₂_val : r₂.1 = r.1 + (m - 1) := congrArg Fin.val (valleyFlip_inj_index y''.path
      (k₁ := ⟨r₂.1, by omega⟩) (k₂ := ⟨r.1 + (m - 1), by omega⟩) hr₂ hkm_y''
      (hy'eq.symm.trans hvf_y'))
    have hzero_next : x.path.rowSteps ⟨r.1 + m, by omega⟩ = 0 := by
      have hz2 := hzero₂ ⟨r.1 + m, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      change (rightShiftPath x.path r (m - 1) h1 h2'').rowSteps ⟨r.1 + m, by omega⟩ = 0 at hz2
      rwa [rowSteps_rightShiftPath_of_pos x.path r (by omega) h1 h2'',
        ite_eq_right (Fin.ne_of_val_ne (by dsimp; omega)),
        ite_eq_right (Fin.ne_of_val_ne (by dsimp; omega))] at hz2
    refine Or.inr ⟨by omega, r, h1, by omega, fun j hj1 hj2 ↦ ?_,
      NuPath.ext_of_prefixSum fun j ↦ ?_⟩
    · by_cases hjm : j.1 < r.1 + m
      · exact hzero j hj1 hjm
      · exact (show j = ⟨r.1 + m, by omega⟩ from Fin.ext (by dsimp; omega)) ▸ hzero_next
    · simp only [y'', hy, prefixSum_rightShiftPath, hr₂_val]
      by_cases hm1 : r.1 + 1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ r.1 + (m - 1)
      · simp only [hm1, show ¬ (r.1 + (m - 1) + 1 ≤ j.1 + 1 ∧
            j.1 + 1 ≤ r.1 + (m - 1) + 2) by omega,
          show r.1 + 1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ r.1 + (m + 1) by omega, ↓reduceIte]
      · by_cases hm2 : r.1 + (m - 1) + 1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ r.1 + (m - 1) + 2
        · simp only [hm2, show ¬ j.1 + 1 ≤ r.1 + (m - 1) by omega,
            show r.1 + 1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ r.1 + (m + 1) by omega,
            true_and, and_false, ↓reduceIte]
        · simp only [hm1, hm2, show ¬ (r.1 + 1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ r.1 + (m + 1)) by omega,
            ↓reduceIte]

/-- Classification of nontrivial linear intervals in `NuDyck ν`: for `1 ≤ ℓ`, an interval `[x, y]`
of length `ℓ` is linear if and only if it is either a left interval ($E^\ell N \to N E^\ell$) or a
right interval ($E N^\ell \to N^\ell E$). -/
theorem isLinearInterval_iff {n : ℕ} {ν : Fin (n + 1) → ℕ} {x y : NuDyck ν} {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) :
    Order.IsLinearInterval x y ℓ ↔ IsDyckLeftInterval x y ℓ ∨ IsDyckRightInterval x y ℓ := by
  constructor
  · intro h; revert y
    induction ℓ, hℓ using Nat.le_induction with
    | base =>
      intro y h; obtain ⟨k, hk, hy⟩ := NuDyck.covBy_iff.mp (Order.isLinearInterval_one_iff.mp h)
      exact Or.inl ⟨le_rfl, k, hk, by rw [leftShiftPath_one]; exact hy⟩
    | succ m hm ih =>
      intro y h
      rcases eq_or_lt_of_le hm with rfl | hm2
      · exact isLinearInterval_two_iff.mp h
      · obtain ⟨y', ⟨hlin', hcov'⟩, _⟩ :=
          Order.exists_covBy_and_isLinearInterval_of_isLinearInterval_succ h
        rcases ih hlin' with ⟨_, k, hk, hy'⟩ | ⟨_, r, h1, h2, hzero, hy'⟩
        · exact isLinearInterval_succ_of_left hm2 h hcov' hk hy'
        · exact isLinearInterval_succ_of_right hm2 h hcov' h1 h2 hzero hy'
  · rintro (hl | hr) <;> [exact hl.isLinearInterval; exact hr.isLinearInterval]

end LinearIntervals

section MarkedBijections

private lemma leftShiftIndex_eq {n : ℕ} {ν : Fin (n + 1) → ℕ} {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (p : {p : NuDyck ν × NuDyck ν // IsDyckLeftInterval p.1 p.2 ℓ}) {k : Fin n}
    (hk : ℓ ≤ p.1.1.path.rowSteps k.castSucc)
    (hy : p.1.2.path = leftShiftPath p.1.1.path k ℓ hk) (hs : (Finset.univ.filter fun i : Fin n ↦
      TauCeti.prefixSum (i.1 + 1) p.1.2.path.rowSteps <
        TauCeti.prefixSum (i.1 + 1) p.1.1.path.rowSteps).Nonempty) :
    (Finset.univ.filter fun i : Fin n ↦ TauCeti.prefixSum (i.1 + 1) p.1.2.path.rowSteps <
      TauCeti.prefixSum (i.1 + 1) p.1.1.path.rowSteps).min' hs = k := by
  have hmem : ∀ j : Fin n, (j ∈ Finset.univ.filter fun i : Fin n ↦
      TauCeti.prefixSum (i.1 + 1) p.1.2.path.rowSteps <
        TauCeti.prefixSum (i.1 + 1) p.1.1.path.rowSteps) ↔ j = k := fun j ↦ by
    simp only [mem_filter, mem_univ, true_and, hy]
    rw [← Fin.val_castSucc j, prefixSum_lt_leftShiftPath_iff p.1.1.path k hk hℓ j.castSucc]
    exact ⟨fun h ↦ Fin.ext (by simpa [Fin.ext_iff] using congrArg Fin.val h), fun h ↦ h ▸ rfl⟩
  exact (hmem _).mp (Finset.min'_mem _ hs)

/-- Bijection between left intervals of length `ℓ ≥ 1` in `NuDyck ν` and $\nu$-paths marked at a
North step `k : Fin n` preceded by at least `ℓ` East steps. -/
def leftIntervalEquivMarked {n : ℕ} (ν : Fin (n + 1) → ℕ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    {p : NuDyck ν × NuDyck ν // IsDyckLeftInterval p.1 p.2 ℓ} ≃
      {q : NuPath ν × Fin n // ℓ ≤ q.1.rowSteps q.2.castSucc} where
  toFun p :=
    let hs : (Finset.univ.filter fun k : Fin n ↦ TauCeti.prefixSum (k.1 + 1) p.1.2.path.rowSteps <
        TauCeti.prefixSum (k.1 + 1) p.1.1.path.rowSteps).Nonempty := by
      rcases p.2 with ⟨_, k, hk, hy⟩; refine ⟨k, mem_filter.mpr ⟨mem_univ k, ?_⟩⟩; rw [hy]
      exact (prefixSum_lt_leftShiftPath_iff p.1.1.path k hk hℓ k.castSucc).mpr rfl
    ⟨(p.1.1.path, (Finset.univ.filter fun k : Fin n ↦
        TauCeti.prefixSum (k.1 + 1) p.1.2.path.rowSteps <
          TauCeti.prefixSum (k.1 + 1) p.1.1.path.rowSteps).min' hs),
      by rcases p.2 with ⟨_, k, hk, hy⟩; rwa [leftShiftIndex_eq hℓ p hk hy hs]⟩
  invFun q := ⟨(⟨q.1.1⟩, ⟨leftShiftPath q.1.1 q.1.2 ℓ q.2⟩), ⟨hℓ, q.1.2, q.2, rfl⟩⟩
  left_inv p := by
    apply Subtype.ext; rcases p.2 with ⟨_, k, hk, hy⟩; ext1; · rfl
    apply NuDyck.ext; dsimp only
    have heq := leftShiftIndex_eq hℓ p hk hy (by
      refine ⟨k, mem_filter.mpr ⟨mem_univ k, ?_⟩⟩; rw [hy]
      exact (prefixSum_lt_leftShiftPath_iff p.1.1.path k hk hℓ k.castSucc).mpr rfl)
    have hcongr : ∀ {k₁ k₂ : Fin n} (hk₁ : ℓ ≤ p.1.1.path.rowSteps k₁.castSucc)
        (hk₂ : ℓ ≤ p.1.1.path.rowSteps k₂.castSucc), k₁ = k₂ →
        leftShiftPath p.1.1.path k₁ ℓ hk₁ = leftShiftPath p.1.1.path k₂ ℓ hk₂ := by
      rintro _ _ _ _ rfl; rfl
    exact (hcongr _ hk heq).trans hy.symm
  right_inv q := by
    apply Subtype.ext; ext1; · rfl
    exact leftShiftIndex_eq hℓ ⟨(⟨q.1.1⟩, ⟨leftShiftPath q.1.1 q.1.2 ℓ q.2⟩),
      ⟨hℓ, q.1.2, q.2, rfl⟩⟩ q.2 rfl ⟨q.1.2, mem_filter.mpr ⟨mem_univ _,
        (prefixSum_lt_leftShiftPath_iff q.1.1 q.1.2 q.2 hℓ q.1.2.castSucc).mpr rfl⟩⟩

@[simp, grind =] theorem leftIntervalEquivMarked_apply_fst {n : ℕ} (ν : Fin (n + 1) → ℕ)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (p : {p : NuDyck ν × NuDyck ν // IsDyckLeftInterval p.1 p.2 ℓ}) :
    (leftIntervalEquivMarked ν hℓ p).1.1 = p.1.1.path := rfl

@[simp, grind =] theorem leftIntervalEquivMarked_symm_apply {n : ℕ} (ν : Fin (n + 1) → ℕ)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (q : {q : NuPath ν × Fin n // ℓ ≤ q.1.rowSteps q.2.castSucc}) :
    ((leftIntervalEquivMarked ν hℓ).symm q).1 =
      (⟨q.1.1⟩, ⟨leftShiftPath q.1.1 q.1.2 ℓ q.2⟩) := rfl

/-- Applying `leftShiftPath` at the marked North step extracted by `leftIntervalEquivMarked`
recovers the upper endpoint path. -/
theorem leftShiftPath_leftIntervalEquivMarked {n : ℕ} (ν : Fin (n + 1) → ℕ)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (p : {p : NuDyck ν × NuDyck ν // IsDyckLeftInterval p.1 p.2 ℓ}) :
    leftShiftPath (leftIntervalEquivMarked ν hℓ p).1.1 (leftIntervalEquivMarked ν hℓ p).1.2 ℓ
      (leftIntervalEquivMarked ν hℓ p).2 = p.1.2.path :=
  (congrArg (fun x ↦ x.2.path)
    (leftIntervalEquivMarked_symm_apply ν hℓ (leftIntervalEquivMarked ν hℓ p))).symm.trans
    (congrArg (fun x : {p : NuDyck ν × NuDyck ν // IsDyckLeftInterval p.1 p.2 ℓ} ↦ x.1.2.path)
      ((leftIntervalEquivMarked ν hℓ).left_inv p))

private lemma rightShiftIndex_eq {n : ℕ} {ν : Fin (n + 1) → ℕ} {ℓ : ℕ}
    (p : {p : NuDyck ν × NuDyck ν // IsDyckRightInterval p.1 p.2 ℓ}) {r : Fin (n + 1)}
    (h1 : 1 ≤ p.1.1.path.rowSteps r) (h2 : r.1 + ℓ ≤ n)
    (hy : p.1.2.path = rightShiftPath p.1.1.path r ℓ h1 h2)
    (hs : (Finset.univ.filter fun i : Fin (n + 1) ↦
      TauCeti.prefixSum (i.1 + 1) p.1.2.path.rowSteps <
        TauCeti.prefixSum (i.1 + 1) p.1.1.path.rowSteps).Nonempty) :
    (Finset.univ.filter fun i : Fin (n + 1) ↦
      TauCeti.prefixSum (i.1 + 1) p.1.2.path.rowSteps <
        TauCeti.prefixSum (i.1 + 1) p.1.1.path.rowSteps).min' hs = r := by
  have hℓ := p.2.1
  have hmem : ∀ j : Fin (n + 1), (j ∈ Finset.univ.filter fun i : Fin (n + 1) ↦
      TauCeti.prefixSum (i.1 + 1) p.1.2.path.rowSteps <
        TauCeti.prefixSum (i.1 + 1) p.1.1.path.rowSteps) ↔ r.1 ≤ j.1 ∧ j.1 < r.1 + ℓ := fun j ↦ by
    simp only [mem_filter, mem_univ, true_and, hy]
    exact prefixSum_lt_rightShiftPath_iff p.1.1.path r h1 h2 j
  exact le_antisymm (Finset.min'_le _ r ((hmem r).mpr ⟨le_rfl, by omega⟩))
    ((hmem _).mp (Finset.min'_mem _ hs)).1

/-- Bijection between right intervals of length `ℓ ≥ 1` in `NuDyck ν` and $\nu$-paths marked at
an East step (uniquely identified as the final East step of row `r : Fin (n + 1)`) followed by at
least `ℓ` consecutive North steps. -/
def rightIntervalEquivMarked {n : ℕ} (ν : Fin (n + 1) → ℕ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    {p : NuDyck ν × NuDyck ν // IsDyckRightInterval p.1 p.2 ℓ} ≃
      {q : NuPath ν × Fin (n + 1) //
        1 ≤ q.1.rowSteps q.2 ∧ q.2.1 + ℓ ≤ n ∧
          ∀ j : Fin (n + 1), q.2.1 < j.1 → j.1 < q.2.1 + ℓ → q.1.rowSteps j = 0} where
  toFun p :=
    let hs : (Finset.univ.filter fun r : Fin (n + 1) ↦
        TauCeti.prefixSum (r.1 + 1) p.1.2.path.rowSteps <
          TauCeti.prefixSum (r.1 + 1) p.1.1.path.rowSteps).Nonempty := by
      rcases p.2 with ⟨_, r, h1, h2, _, hy⟩; refine ⟨r, mem_filter.mpr ⟨mem_univ r, ?_⟩⟩; rw [hy]
      exact (prefixSum_lt_rightShiftPath_iff p.1.1.path r h1 h2 r).mpr ⟨le_rfl, by omega⟩
    ⟨(p.1.1.path, (Finset.univ.filter fun r : Fin (n + 1) ↦
        TauCeti.prefixSum (r.1 + 1) p.1.2.path.rowSteps <
          TauCeti.prefixSum (r.1 + 1) p.1.1.path.rowSteps).min' hs),
      by rcases p.2 with ⟨_, r, h1, h2, hzero, hy⟩
         rw [rightShiftIndex_eq p h1 h2 hy hs]; exact ⟨h1, h2, hzero⟩⟩
  invFun q := ⟨(⟨q.1.1⟩, ⟨rightShiftPath q.1.1 q.1.2 ℓ q.2.1 q.2.2.1⟩),
    ⟨hℓ, q.1.2, q.2.1, q.2.2.1, q.2.2.2, rfl⟩⟩
  left_inv p := by
    apply Subtype.ext; rcases p.2 with ⟨_, r, h1, h2, _, hy⟩; ext1; · rfl
    apply NuDyck.ext; dsimp only
    have heq := rightShiftIndex_eq p h1 h2 hy (by
      refine ⟨r, mem_filter.mpr ⟨mem_univ r, ?_⟩⟩; rw [hy]
      exact (prefixSum_lt_rightShiftPath_iff p.1.1.path r h1 h2 r).mpr ⟨le_rfl, by omega⟩)
    have hcongr : ∀ {r₁ r₂ : Fin (n + 1)} (h1a : 1 ≤ p.1.1.path.rowSteps r₁) (h2a : r₁.1 + ℓ ≤ n)
        (h1b : 1 ≤ p.1.1.path.rowSteps r₂) (h2b : r₂.1 + ℓ ≤ n), r₁ = r₂ →
        rightShiftPath p.1.1.path r₁ ℓ h1a h2a = rightShiftPath p.1.1.path r₂ ℓ h1b h2b := by
      rintro _ _ _ _ _ _ rfl; rfl
    exact (hcongr _ _ h1 h2 heq).trans hy.symm
  right_inv q := by
    apply Subtype.ext; ext1; · rfl
    exact rightShiftIndex_eq ⟨(⟨q.1.1⟩, ⟨rightShiftPath q.1.1 q.1.2 ℓ q.2.1 q.2.2.1⟩),
      ⟨hℓ, q.1.2, q.2.1, q.2.2.1, q.2.2.2, rfl⟩⟩ q.2.1 q.2.2.1 rfl ⟨q.1.2,
        mem_filter.mpr ⟨mem_univ _, (prefixSum_lt_rightShiftPath_iff q.1.1 q.1.2 q.2.1 q.2.2.1
          q.1.2).mpr ⟨le_rfl, by omega⟩⟩⟩

@[simp, grind =] theorem rightIntervalEquivMarked_apply_fst {n : ℕ} (ν : Fin (n + 1) → ℕ)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (p : {p : NuDyck ν × NuDyck ν // IsDyckRightInterval p.1 p.2 ℓ}) :
    (rightIntervalEquivMarked ν hℓ p).1.1 = p.1.1.path := rfl

@[simp, grind =] theorem rightIntervalEquivMarked_symm_apply {n : ℕ} (ν : Fin (n + 1) → ℕ)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (q : {q : NuPath ν × Fin (n + 1) //
      1 ≤ q.1.rowSteps q.2 ∧ q.2.1 + ℓ ≤ n ∧
        ∀ j : Fin (n + 1), q.2.1 < j.1 → j.1 < q.2.1 + ℓ → q.1.rowSteps j = 0}) :
    ((rightIntervalEquivMarked ν hℓ).symm q).1 =
      (⟨q.1.1⟩, ⟨rightShiftPath q.1.1 q.1.2 ℓ q.2.1 q.2.2.1⟩) := rfl

/-- Applying `rightShiftPath` at the marked row extracted by `rightIntervalEquivMarked` recovers
the upper endpoint path. -/
theorem rightShiftPath_rightIntervalEquivMarked {n : ℕ} (ν : Fin (n + 1) → ℕ)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (p : {p : NuDyck ν × NuDyck ν // IsDyckRightInterval p.1 p.2 ℓ}) :
    rightShiftPath (rightIntervalEquivMarked ν hℓ p).1.1 (rightIntervalEquivMarked ν hℓ p).1.2 ℓ
      (rightIntervalEquivMarked ν hℓ p).2.1 (rightIntervalEquivMarked ν hℓ p).2.2.1 =
      p.1.2.path :=
  (congrArg (fun x ↦ x.2.path)
    (rightIntervalEquivMarked_symm_apply ν hℓ (rightIntervalEquivMarked ν hℓ p))).symm.trans
    (congrArg (fun x : {p : NuDyck ν × NuDyck ν // IsDyckRightInterval p.1 p.2 ℓ} ↦ x.1.2.path)
      ((rightIntervalEquivMarked ν hℓ).left_inv p))

/-- For `ℓ ≥ 2`, linear intervals of length `ℓ` in `NuDyck ν` decompose bijectively as the
disjoint sum of left-marked and right-marked $\nu$-paths. -/
noncomputable def linearIntervalEquivSumMarked {n : ℕ} (ν : Fin (n + 1) → ℕ) {ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) :
    {p : NuDyck ν × NuDyck ν // Order.IsLinearInterval p.1 p.2 ℓ} ≃
      {q : NuPath ν × Fin n // ℓ ≤ q.1.rowSteps q.2.castSucc} ⊕
        {q : NuPath ν × Fin (n + 1) //
          1 ≤ q.1.rowSteps q.2 ∧ q.2.1 + ℓ ≤ n ∧
            ∀ j : Fin (n + 1), q.2.1 < j.1 → j.1 < q.2.1 + ℓ → q.1.rowSteps j = 0} := by
  have hℓ1 : 1 ≤ ℓ := by omega
  classical
  refine Equiv.trans ?_ (Equiv.sumCongr (leftIntervalEquivMarked ν hℓ1)
    (rightIntervalEquivMarked ν hℓ1))
  exact
    { toFun p := if hl : IsDyckLeftInterval p.1.1 p.1.2 ℓ then Sum.inl ⟨p.1, hl⟩
        else Sum.inr ⟨p.1, ((isLinearInterval_iff hℓ1).mp p.2).resolve_left hl⟩
      invFun
        | Sum.inl p => ⟨p.1, (isLinearInterval_iff hℓ1).mpr (Or.inl p.2)⟩
        | Sum.inr p => ⟨p.1, (isLinearInterval_iff hℓ1).mpr (Or.inr p.2)⟩
      left_inv p := by dsimp only; split_ifs <;> rfl
      right_inv
        | Sum.inl p => by simp [p.2]
        | Sum.inr p => by
          simp [show ¬ IsDyckLeftInterval p.1.1 p.1.2 ℓ from
            fun hl ↦ not_isDyckLeftInterval_and_isDyckRightInterval hℓ ⟨hl, p.2⟩] }

@[simp] theorem linearIntervalEquivSumMarked_symm_inl {n : ℕ} (ν : Fin (n + 1) → ℕ) {ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) (q : {q : NuPath ν × Fin n // ℓ ≤ q.1.rowSteps q.2.castSucc}) :
    ((linearIntervalEquivSumMarked ν hℓ).symm (Sum.inl q)).1 =
      (⟨q.1.1⟩, ⟨leftShiftPath q.1.1 q.1.2 ℓ q.2⟩) := rfl

@[simp] theorem linearIntervalEquivSumMarked_symm_inr {n : ℕ} (ν : Fin (n + 1) → ℕ) {ℓ : ℕ}
    (hℓ : 2 ≤ ℓ)
    (q : {q : NuPath ν × Fin (n + 1) //
      1 ≤ q.1.rowSteps q.2 ∧ q.2.1 + ℓ ≤ n ∧
        ∀ j : Fin (n + 1), q.2.1 < j.1 → j.1 < q.2.1 + ℓ → q.1.rowSteps j = 0}) :
    ((linearIntervalEquivSumMarked ν hℓ).symm (Sum.inr q)).1 =
      (⟨q.1.1⟩, ⟨rightShiftPath q.1.1 q.1.2 ℓ q.2.1 q.2.2.1⟩) := rfl

/-- Cardinality of linear intervals of length `ℓ ≥ 2` in `NuDyck ν` equals the sum of left-marked
and right-marked $\nu$-path counts. -/
theorem card_linearIntervalsFinset_eq_sum_marked {n : ℕ} (ν : Fin (n + 1) → ℕ) {ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) :
    (Order.linearIntervalsFinset (NuDyck ν) ℓ).card =
      Nat.card {q : NuPath ν × Fin n // ℓ ≤ q.1.rowSteps q.2.castSucc} +
        Nat.card {q : NuPath ν × Fin (n + 1) //
          1 ≤ q.1.rowSteps q.2 ∧ q.2.1 + ℓ ≤ n ∧
            ∀ j : Fin (n + 1), q.2.1 < j.1 → j.1 < q.2.1 + ℓ → q.1.rowSteps j = 0} := by
  rw [Order.card_linearIntervalsFinset]
  have hc := Nat.card_congr (linearIntervalEquivSumMarked ν hℓ)
  rw [Nat.card_sum] at hc; exact hc

end MarkedBijections

end Papers.arxiv_2305_02250
