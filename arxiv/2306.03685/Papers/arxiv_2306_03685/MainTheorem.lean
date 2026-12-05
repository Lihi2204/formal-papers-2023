module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon R. Blackburn, Tuvi Etzion,
   "Permutations that Separate Close Elements, and Rectangle Packings in the Torus",
   arXiv:2306.03685, https://arxiv.org/abs/2306.03685, DOI: https://doi.org/10.37236/12711.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_03685.KnownBounds
public import Papers.arxiv_2306_03685.StructureThreads
public import Papers.arxiv_2306_03685.Construction

import Mathlib.Data.Fin.VecNotation

/-!
# Main Theorem, Characterization, Small Examples, and Explicit Torus Packing

Main theorem (`thm:main`) of `arXiv:2306.03685` (Blackburn and Etzion, "Permutations that
Separate Close Elements, and Rectangle Packings in the Torus"), together with the existence
iff characterization, the small open parameter cases, and the explicit `(6, 6)`-clash-free
permutation of `ZMod 40` from `fig:perm_example`.

## Main declarations

- `Papers.arxiv_2306_03685.thm_main`: exact formula for `sigma n k` for all `2 ≤ k < n`.
- `Papers.arxiv_2306_03685.thm_main_iff`: existence of an `((n - 1) / k, k)`-clash-free
  permutation of `ZMod n` for `1 ≤ k < n` iff `s ≤ r ∨ k = r ∨ d_s * d_k ∣ n`.
- `Papers.arxiv_2306_03685.sigma_examples_small`: exact values of `sigma n k` on the eight
  small parameter pairs highlighted in the paper.
- `Papers.arxiv_2306_03685.figPermExample40` and
  `Papers.arxiv_2306_03685.figPermExample40_isClashFree`: explicit `(6, 6)`-clash-free
  permutation of `ZMod 40` from `fig:perm_example`.

## Source correspondence

- `main.tex` (`sec:introduction`, lines 83–176):
  `fig:perm_example`, `thm:main`, the iff characterization (line 161), and the small cases
  (lines 147, 163).
-/

public section

namespace Papers.arxiv_2306_03685

/-! ### Main Theorem (`thm:main`) and Existence Characterization -/

/-- Main theorem (`thm:main`, `main.tex:151-159`): for all `2 ≤ k < n`, setting
`s = (n - 1) / k`, `r = n - s * k`, `d_k = Nat.gcd n k`, and `d_s = Nat.gcd n s`:
- if `s ≤ r` or `k = r`, then `sigma n k = s`;
- if `r < s`, `r < k`, and `d_s * d_k ∣ n`, then `sigma n k = s`;
- if `r < s`, `r < k`, and `¬ d_s * d_k ∣ n`, then `sigma n k = s - 1`. -/
theorem thm_main {n k : ℕ} (hk : 2 ≤ k) (hkn : k < n) :
    let s := (n - 1) / k
    let r := n - s * k
    let d_k := Nat.gcd n k
    let d_s := Nat.gcd n s
    (s ≤ r ∨ k = r → sigma n k = s) ∧
      (r < s → r < k → d_s * d_k ∣ n → sigma n k = s) ∧
      (r < s → r < k → ¬ d_s * d_k ∣ n → sigma n k = s - 1) := by
  intro s r d_k d_s
  refine ⟨fun h ↦ sigma_eq_div_of_ge_or_eq hk hkn h, ?_, ?_⟩
  · intro hrs hrk hdvd
    exact le_antisymm (sigma_le_div hk hkn) (le_sigma_of_dvd hk hkn hrk hrs hdvd)
  · intro hrs hrk hndvd
    rcases sigma_mem_pair hk hkn with hpred | heq
    · exact hpred
    · exfalso
      obtain ⟨π, hπ⟩ := exists_isClashFree_sigma hk hkn
      rw [heq] at hπ
      exact hndvd (thm_gap (by omega) hkn hrk hrs ⟨π, hπ⟩)

/-- Characterization (`main.tex:161`): for `1 ≤ k < n`, with `s = (n - 1) / k`,
`r = n - s * k`, `d_k = Nat.gcd n k`, and `d_s = Nat.gcd n s`, an `(s, k)`-clash-free
permutation of `ZMod n` exists if and only if `s ≤ r`, `k = r`, or `d_s * d_k ∣ n`. -/
theorem thm_main_iff {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    let s := (n - 1) / k
    let r := n - s * k
    let d_k := Nat.gcd n k
    let d_s := Nat.gcd n s
    (∃ π : Equiv.Perm (ZMod n), IsClashFree n s k π) ↔ (s ≤ r ∨ k = r ∨ d_s * d_k ∣ n) := by
  intro s r d_k d_s
  have : NeZero n := ⟨by omega⟩
  by_cases hk1 : k = 1
  · subst hk1
    have hs : s = n - 1 := by simp [s]
    have hdk : d_k = 1 := by simp [d_k]
    have hds : d_s = 1 := by
      dsimp [d_s]
      rw [hs]
      have hcop : Nat.Coprime n (n - 1) := by
        rcases n with _ | m
        · omega
        · simp [Nat.coprime_self_add_left]
      exact hcop
    have hdvd : d_s * d_k ∣ n := by
      rw [hds, hdk, mul_one]
      exact one_dvd n
    constructor
    · intro _
      right; right; exact hdvd
    · intro _
      exact ⟨Equiv.refl (ZMod n), isClashFree_one_right (Equiv.refl (ZMod n))⟩
  · have hk2 : 2 ≤ k := by omega
    have hmain := thm_main hk2 hkn
    have hrle : r ≤ k := by
      have hdiv := Nat.div_add_mod (n - 1) k
      have hmod := Nat.mod_lt (n - 1) (by omega : 0 < k)
      rw [Nat.mul_comm] at hdiv
      change s * k + (n - 1) % k = n - 1 at hdiv
      omega
    constructor
    · intro hex
      by_cases hbound : s ≤ r ∨ k = r
      · rcases hbound with hsr | hkr
        · left; exact hsr
        · right; left; exact hkr
      · push Not at hbound
        rcases hbound with ⟨hrs, hkr⟩
        have hrk : r < k := lt_of_le_of_ne hrle hkr.symm
        right; right
        exact thm_gap hk hkn hrk hrs hex
    · intro hcond
      rcases hcond with hsr | hkr | hdvd
      · have hsig : sigma n k = s := hmain.1 (Or.inl hsr)
        obtain ⟨π, hπ⟩ := exists_isClashFree_sigma hk2 hkn
        rw [hsig] at hπ
        exact ⟨π, hπ⟩
      · have hsig : sigma n k = s := hmain.1 (Or.inr hkr)
        obtain ⟨π, hπ⟩ := exists_isClashFree_sigma hk2 hkn
        rw [hsig] at hπ
        exact ⟨π, hπ⟩
      · by_cases hbound : s ≤ r ∨ k = r
        · have hsig : sigma n k = s := hmain.1 hbound
          obtain ⟨π, hπ⟩ := exists_isClashFree_sigma hk2 hkn
          rw [hsig] at hπ
          exact ⟨π, hπ⟩
        · push Not at hbound
          rcases hbound with ⟨hrs, hkr⟩
          have hrk : r < k := lt_of_le_of_ne hrle hkr.symm
          exact thm_existence hk hkn hrk hrs hdvd

/-! ### Small Open Parameter Cases (`main.tex:147,163`) -/

/-- Exact values of `sigma n k` on the eight small parameter cases discussed in
`main.tex:147,163`. -/
theorem sigma_examples_small :
    sigma 40 6 = 6 ∧ sigma 34 4 = 7 ∧ sigma 34 8 = 3 ∧ sigma 38 6 = 5 ∧
      sigma 39 6 = 5 ∧ sigma 18 4 = 3 ∧ sigma 26 4 = 5 ∧ sigma 26 6 = 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (thm_main (n := 40) (k := 6) (by decide) (by decide)).2.1
      (by decide) (by decide) (by decide)
  · exact (thm_main (n := 34) (k := 4) (by decide) (by decide)).2.2
      (by decide) (by decide) (by decide)
  · exact (thm_main (n := 34) (k := 8) (by decide) (by decide)).2.2
      (by decide) (by decide) (by decide)
  · exact (thm_main (n := 38) (k := 6) (by decide) (by decide)).2.2
      (by decide) (by decide) (by decide)
  · exact (thm_main (n := 39) (k := 6) (by decide) (by decide)).2.2
      (by decide) (by decide) (by decide)
  · exact (thm_main (n := 18) (k := 4) (by decide) (by decide)).2.2
      (by decide) (by decide) (by decide)
  · exact (thm_main (n := 26) (k := 4) (by decide) (by decide)).2.2
      (by decide) (by decide) (by decide)
  · exact (thm_main (n := 26) (k := 6) (by decide) (by decide)).2.2
      (by decide) (by decide) (by decide)

/-! ### Explicit `(6, 6)`-Clash-Free Permutation of `ZMod 40` (`fig:perm_example`) -/

private def figPermVec40 : Fin 40 → Fin 40 :=
  ![0, 6, 27, 33, 12, 18, 39, 5, 24, 30, 11, 17, 36, 2, 23, 29, 8, 14, 35, 1,
    20, 26, 7, 13, 32, 38, 19, 25, 4, 10, 31, 37, 16, 22, 3, 9, 28, 34, 15, 21]

private theorem figPermVec40_injective : Function.Injective figPermVec40 := by
  decide

private def figPermFun40 (x : ZMod 40) : ZMod 40 :=
  ((figPermVec40 ⟨x.val, x.val_lt⟩).val : ZMod 40)

private theorem figPermFun40_bijective : Function.Bijective figPermFun40 := by
  refine (Fintype.bijective_iff_injective_and_card figPermFun40).mpr ⟨?_, rfl⟩
  intro x y hxy
  have hval : (figPermVec40 ⟨x.val, x.val_lt⟩).val = (figPermVec40 ⟨y.val, y.val_lt⟩).val := by
    have h := congr_arg ZMod.val hxy
    dsimp [figPermFun40] at h
    simpa [ZMod.val_natCast_of_lt (Fin.isLt _)] using h
  have hfin : (⟨x.val, x.val_lt⟩ : Fin 40) = ⟨y.val, y.val_lt⟩ :=
    figPermVec40_injective (Fin.ext hval)
  exact ZMod.val_injective 40 (congr_arg Fin.val hfin)

/-- Explicit permutation of `ZMod 40` depicted in `fig:perm_example` (`main.tex:83-138`). -/
noncomputable def figPermExample40 : Equiv.Perm (ZMod 40) :=
  Equiv.ofBijective figPermFun40 figPermFun40_bijective

private theorem figPermExample40_apply (x : ZMod 40) :
    figPermExample40 x = ((figPermVec40 ⟨x.val, x.val_lt⟩).val : ZMod 40) :=
  Equiv.ofBijective_apply figPermFun40 figPermFun40_bijective x

private theorem figPermVec40_leeDist_check :
    ∀ i : Fin 40, ∀ d : Fin 5,
      let j : Fin 40 := ⟨(i.val + d.val + 1) % 40, Nat.mod_lt _ (by decide)⟩
      let diff : ℕ := ((figPermVec40 i).val + 40 - (figPermVec40 j).val) % 40
      6 ≤ min diff (40 - diff) := by
  decide

private theorem leeWeight_fin_cast_sub (a b : Fin 40) :
    ZMod.leeWeight ((a.val : ZMod 40) - (b.val : ZMod 40)) =
      min ((a.val + 40 - b.val) % 40) (40 - (a.val + 40 - b.val) % 40) := by
  rw [ZMod.leeWeight_def]
  have hsub : ((a.val : ZMod 40) - (b.val : ZMod 40)).val = (a.val + 40 - b.val) % 40 := by
    have : (a.val : ZMod 40) - (b.val : ZMod 40) = ((a.val + 40 - b.val : ℕ) : ZMod 40) := by
      have h40 : ((40 : ℕ) : ZMod 40) = 0 := by decide
      have hle : b.val ≤ a.val + 40 := by omega
      rw [Nat.cast_sub hle, Nat.cast_add, h40, add_zero]
    rw [this, ZMod.val_natCast]
  rw [hsub]

/-- The permutation `figPermExample40` from `fig:perm_example` (`main.tex:83-138`) is
`(6, 6)`-clash-free. -/
theorem figPermExample40_isClashFree : IsClashFree 40 6 6 figPermExample40 := by
  intro i j hij hlt
  rw [figPermExample40_apply, figPermExample40_apply, leeWeight_fin_cast_sub]
  have hlt' : ZMod.leeWeight (i - j) < 6 := hlt
  rw [leeWeight_sub_lt_iff] at hlt'
  have hcheck : ∀ u v : Fin 40, u ≠ v →
      ((∃ x : ℕ, x < 6 ∧ (u.val : ZMod 40) = (v.val : ZMod 40) + (x : ZMod 40)) ∨
        (∃ x : ℕ, x < 6 ∧ (v.val : ZMod 40) = (u.val : ZMod 40) + (x : ZMod 40))) →
      6 ≤ min (((figPermVec40 u).val + 40 - (figPermVec40 v).val) % 40)
        (40 - ((figPermVec40 u).val + 40 - (figPermVec40 v).val) % 40) := by
    intro u v huv hrel
    rcases hrel with ⟨x, hx, heq⟩ | ⟨x, hx, heq⟩
    · have hx0 : x ≠ 0 := by
        intro hx0; subst hx0; apply huv; apply Fin.ext
        have h := congr_arg ZMod.val heq
        simpa [ZMod.val_natCast_of_lt u.isLt, ZMod.val_natCast_of_lt v.isLt] using h
      have hu : u = ⟨(v.val + (x - 1) + 1) % 40, Nat.mod_lt _ (by decide)⟩ := by
        apply Fin.ext
        have h : (u.val : ZMod 40) = (((v.val + (x - 1) + 1) % 40 : ℕ) : ZMod 40) := by
          rw [show v.val + (x - 1) + 1 = v.val + x from by omega, ZMod.natCast_mod,
            Nat.cast_add, heq]
        have hval := congr_arg ZMod.val h
        rw [ZMod.val_natCast_of_lt u.isLt,
          ZMod.val_natCast_of_lt (Nat.mod_lt _ (by decide : 0 < 40))] at hval
        exact hval
      have hd := figPermVec40_leeDist_check v ⟨x - 1, by omega⟩
      dsimp only at hd
      rw [← hu] at hd
      have hcomm : min (((figPermVec40 u).val + 40 - (figPermVec40 v).val) % 40)
          (40 - ((figPermVec40 u).val + 40 - (figPermVec40 v).val) % 40) =
          min (((figPermVec40 v).val + 40 - (figPermVec40 u).val) % 40)
          (40 - ((figPermVec40 v).val + 40 - (figPermVec40 u).val) % 40) := by
        have h1 := leeWeight_sub_comm ((figPermVec40 u).val : ZMod 40)
          ((figPermVec40 v).val : ZMod 40)
        rw [leeWeight_fin_cast_sub, leeWeight_fin_cast_sub] at h1
        exact h1
      rw [hcomm]
      exact hd
    · have hx0 : x ≠ 0 := by
        intro hx0; subst hx0; apply huv; apply Fin.ext
        have h := congr_arg ZMod.val heq.symm
        simpa [ZMod.val_natCast_of_lt u.isLt, ZMod.val_natCast_of_lt v.isLt] using h
      have hv : v = ⟨(u.val + (x - 1) + 1) % 40, Nat.mod_lt _ (by decide)⟩ := by
        apply Fin.ext
        have h : (v.val : ZMod 40) = (((u.val + (x - 1) + 1) % 40 : ℕ) : ZMod 40) := by
          rw [show u.val + (x - 1) + 1 = u.val + x from by omega, ZMod.natCast_mod,
            Nat.cast_add, heq]
        have hval := congr_arg ZMod.val h
        rw [ZMod.val_natCast_of_lt v.isLt,
          ZMod.val_natCast_of_lt (Nat.mod_lt _ (by decide : 0 < 40))] at hval
        exact hval
      have hd := figPermVec40_leeDist_check u ⟨x - 1, by omega⟩
      dsimp only at hd
      rw [← hv] at hd
      exact hd
  set u : Fin 40 := ⟨i.val, i.val_lt⟩
  set v : Fin 40 := ⟨j.val, j.val_lt⟩
  have huv : u ≠ v := fun heq ↦ hij (ZMod.val_injective 40 (congr_arg Fin.val heq))
  have hi : (u.val : ZMod 40) = i := ZMod.natCast_zmod_val i
  have hj : (v.val : ZMod 40) = j := ZMod.natCast_zmod_val j
  rw [← hi, ← hj] at hlt'
  exact hcheck u v huv hlt'

end Papers.arxiv_2306_03685
