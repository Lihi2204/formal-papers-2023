module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yujie Du, Philip B. Zhang, "Enumerations of
   some pattern-avoiding Fishburn permutations", arXiv:2302.13767,
   https://arxiv.org/abs/2302.13767v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13767.InsertionHelpers
import Papers.arxiv_2302_13767.SizeFourSingleQuad

/-!
# Quadratic Enumeration of Fishburn Permutations Avoiding `321` and `1324`

Formalization of Subsection 2.3 of Yujie Du and Philip B. Zhang, *Enumerations of some
pattern-avoiding Fishburn permutations* (`arXiv:2302.13767v1`, staged in
`Fishburn.tex`), proved under standard Lean axioms:

- Classifies `F_n^{(2)}(321, 1324)` (`n ≥ 6`) by `k = π_1` (`k = 2`, `3 ≤ k ≤ n - 2`, `k = n - 1`,
  `k = n`), splitting each intermediate fiber according to whether `0`, `1`, or `≥ 2` entries from
  `{k + 1, ..., n}` appear to the left of `k - 1` (`(n - k) + (k - 2) + (k - 2) = n + k - 4`).
- Proves `|F_n^{(2)}(321, 1324)| = (3/2) n^2 - (15/2) n + 11` (`prop_321_1324_2`,
  `prop_321_1324_2_nat`) and `|F_n(321, 1324)| = (3/2) n^2 - (13/2) n + 10` for `3 ≤ n`
  (`thm_1324`, `thm_1324_nat`).

## Main declarations

- `prop_321_1324_2`, `prop_321_1324_2_nat`, `thm_1324`, `thm_1324_nat`,
  `sizeFour_single_1324_witnesses`.

## Source correspondence

- `Fishburn.tex` (`arXiv:2302.13767v1`), Subsection 2.3:
  -  (line 376) → `prop_321_1324_2`, `prop_321_1324_2_nat`.
  -  (line 363) → `thm_1324`, `thm_1324_nat`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_13767

open Equiv
open Equiv.Perm hiding Disjoint

section BoundaryAndDirectSumHelpers

private lemma headLastPerm_avoidsPattern_perm1324 (m : ℕ) :
    (headLastPerm m).AvoidsPattern perm1324 := by
  rw [avoidsPattern_perm1324_iff]
  intro i j k _ hij hjk _ ⟨_, hkj, _⟩
  have hkj' : (headLastPerm m k).val < (headLastPerm m j).val := hkj
  rw [val_headLastPerm_of_pos (by have : i.val < j.val := hij; omega),
    val_headLastPerm_of_pos (by have : i.val < j.val := hij; have : j.val < k.val := hjk; omega)]
    at hkj'
  have : j.val < k.val := hjk; omega

private lemma avoidsPattern_directSum_headLastPerm_perm1324_iff {k₀ m : ℕ} (hk : 1 ≤ k₀)
    (τ : Perm (Fin m)) :
    (directSum (headLastPerm k₀) τ).AvoidsPattern perm1324 ↔
      τ.AvoidsPattern PatternPerm.perm213 := by
  let D := directSum (headLastPerm k₀) τ
  rw [avoidsPattern_perm1324_iff, avoidsPattern_perm213_iff]
  constructor
  · intro h a b c hab hbc ⟨hba, hac⟩
    let i0 : Fin ((k₀ + 1) + m) := ⟨1, by omega⟩
    have hi0_val : (D i0).val = 0 := by
      rw [val_directSum, dite_eq_left_of_eq_true (eq_true (show 1 < k₀ + 1 by omega))]
      exact val_headLastPerm_of_pos (i := ⟨1, by omega⟩) Nat.zero_lt_one
    exact h i0 (Fin.natAdd (k₀ + 1) a) (Fin.natAdd (k₀ + 1) b) (Fin.natAdd (k₀ + 1) c)
      (Fin.lt_def.mpr (by dsimp [i0]; omega))
      (Fin.lt_def.mpr (by have : a.val < b.val := hab; simp; omega))
      (Fin.lt_def.mpr (by have : b.val < c.val := hbc; simp; omega))
      ⟨Fin.lt_def.mpr (by rw [hi0_val, directSum_natAdd]; simp),
       (directSum_natAdd_lt_natAdd_iff (headLastPerm k₀) τ b a).mpr hba,
       (directSum_natAdd_lt_natAdd_iff (headLastPerm k₀) τ a c).mpr hac⟩
  · intro h i j p q hij hjp hpq ⟨_, hpj, hjq⟩
    have hj_pos : 0 < j.val := by have : i.val < j.val := hij; omega
    have hjp' : j.val < p.val := hjp; have hpq' : p.val < q.val := hpq
    have hpj' : (D p).val < (D j).val := hpj; have hjq' : (D j).val < (D q).val := hjq
    by_cases hjk : j.val < k₀ + 1
    · by_cases hpk : p.val < k₀ + 1
      · rw [val_directSum, val_directSum, dite_eq_left_of_eq_true (eq_true hpk),
          dite_eq_left_of_eq_true (eq_true hjk),
          val_headLastPerm_of_pos (by dsimp; omega), val_headLastPerm_of_pos hj_pos] at hpj'
        dsimp at hpj'; omega
      · rw [val_directSum, val_directSum, dite_eq_right_of_eq_false (eq_false hpk),
          dite_eq_left_of_eq_true (eq_true hjk)] at hpj'
        have := (headLastPerm k₀ ⟨j.val, hjk⟩).isLt; omega
    · have hpk : ¬ p.val < k₀ + 1 := by omega
      have hqk : ¬ q.val < k₀ + 1 := by omega
      let a : Fin m := ⟨j.val - (k₀ + 1), by have := j.isLt; omega⟩
      let b : Fin m := ⟨p.val - (k₀ + 1), by have := p.isLt; omega⟩
      let c : Fin m := ⟨q.val - (k₀ + 1), by have := q.isLt; omega⟩
      rw [val_directSum, val_directSum, dite_eq_right_of_eq_false (eq_false hpk),
        dite_eq_right_of_eq_false (eq_false hjk)] at hpj'
      rw [val_directSum, val_directSum, dite_eq_right_of_eq_false (eq_false hjk),
        dite_eq_right_of_eq_false (eq_false hqk)] at hjq'
      exact h a b c (Fin.lt_def.mpr (by dsimp [a, b]; omega))
        (Fin.lt_def.mpr (by dsimp [b, c]; omega))
        ⟨Fin.lt_def.mpr (by dsimp [a, b]; omega), Fin.lt_def.mpr (by dsimp [a, c]; omega)⟩

private lemma card_filter_pos2_perm1324_head_one {r : ℕ} (hr : 1 ≤ r) :
    ((fishburnAvoidingPos2 (r + 2) [perm1324]).filter fun ω ↦ (ω 0).val = 1).card = r := by
  suffices heq : ((fishburnAvoidingPos2 (r + 2) [perm1324]).filter fun ω ↦ (ω 0).val = 1) =
      (fishburnAvoiding r [PatternPerm.perm321, PatternPerm.perm213]).image prependTwoOne by
    rw [heq, Finset.card_image_of_injective _ prependTwoOne_injective, lem_321_213 hr]
  ext ω; simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨hω, h0⟩
    have h2 := (mem_fishburnAvoidingPos2_of_lt (by omega) [perm1324] ω).mp hω
    rcases mem_fishburnAvoiding_pair.mp h2.1 with ⟨hf, h321, h1324⟩
    let τ := prependTwoOneEquiv r ⟨ω, Fin.ext h0, h2.2⟩
    have hpr : prependTwoOne τ = ω := prependTwoOne_prependTwoOneEquiv r ⟨ω, Fin.ext h0, h2.2⟩
    refine ⟨τ, mem_fishburnAvoiding_pair.mpr ⟨(isFishburn_prependTwoOne_iff τ).mp (hpr.symm ▸ hf),
      (avoidsPattern_prependTwoOne_perm321_iff τ).mp (hpr.symm ▸ h321), ?_⟩, hpr⟩
    exact (avoidsPattern_prependTwoOne_directSum_one_iff τ (by decide)).mp
      (perm1324_eq_directSum ▸ hpr.symm ▸ h1324)
  · rintro ⟨τ, hτ, rfl⟩
    rcases mem_fishburnAvoiding_pair.mp hτ with ⟨hf, h321, h213⟩
    refine ⟨?_, by rw [prependTwoOne_zero]; rfl⟩
    rw [mem_fishburnAvoidingPos2_of_lt (by omega), mem_fishburnAvoiding_pair, perm1324_eq_directSum]
    exact ⟨⟨(isFishburn_prependTwoOne_iff τ).mpr hf,
      (avoidsPattern_prependTwoOne_perm321_iff τ).mpr h321,
      (avoidsPattern_prependTwoOne_directSum_one_iff τ (by decide)).mpr h213⟩,
      prependTwoOne_one τ⟩

private lemma card_filter_pos2_perm1324_sub2 (m : ℕ) :
    ((fishburnAvoidingPos2 (m + 4) [perm1324]).filter fun ω ↦ (ω 0).val = m + 2).card =
      m + 2 := by
  refine card_filter_pos2_head_sub_two fun j ↦ ?_
  rw [avoidsPattern_perm1324_iff]; intro a b c d hab hbc _ ⟨_, hcb, hbd⟩
  have hcb' : (pos2Sub2Perm m j c).val < (pos2Sub2Perm m j b).val := hcb
  have hbd' : (pos2Sub2Perm m j b).val < (pos2Sub2Perm m j d).val := hbd
  have hab' : a.val < b.val := hab; have hbc' : b.val < c.val := hbc
  have := (pos2Sub2Perm m j d).isLt; have := j.isLt
  rw [pos2Sub2Perm_val, pos2Sub2Perm_val] at hcb'
  rw [pos2Sub2Perm_val] at hbd'; split_ifs at hcb' hbd' <;> omega

end BoundaryAndDirectSumHelpers

section MidFibers1324

private def pos1324DirectPerm {n k₀ : ℕ} (hkn : k₀ + 3 ≤ n)
    (τ : Perm (Fin (n - 1 - k₀))) : Perm (Fin n) :=
  castPerm (by omega : (k₀ + 1) + (n - 1 - k₀) = n) (directSum (headLastPerm k₀) τ)

private lemma pos1324DirectPerm_val {n k₀ : ℕ} (hkn : k₀ + 3 ≤ n)
    (τ : Perm (Fin (n - 1 - k₀))) (x : Fin n) :
    (pos1324DirectPerm hkn τ x).val =
      if hx : x.val < k₀ + 1 then (headLastPerm k₀ ⟨x.val, hx⟩).val
      else k₀ + 1 + (τ ⟨x.val - (k₀ + 1), by have := x.isLt; omega⟩).val := by
  dsimp only [pos1324DirectPerm]; rw [castPerm_apply, Fin.val_cast, val_directSum]; rfl

private lemma pos1324DirectPerm_mem_pos2 {n k₀ : ℕ} (hk : 2 ≤ k₀) (hkn : k₀ + 3 ≤ n)
    {τ : Perm (Fin (n - 1 - k₀))}
    (hτ : τ ∈ fishburnAvoiding (n - 1 - k₀) [PatternPerm.perm321, PatternPerm.perm213]) :
    pos1324DirectPerm hkn τ ∈ fishburnAvoidingPos2 n [perm1324] := by
  rcases mem_fishburnAvoiding_pair.mp hτ with ⟨hfτ, h321τ, h213τ⟩
  have hcast_fb : ∀ {a b : ℕ} (h : a = b) (σ : Perm (Fin a)),
      (castPerm h σ).IsFishburn ↔ σ.IsFishburn := fun h σ ↦ by subst h; rw [castPerm_refl]
  rw [mem_fishburnAvoidingPos2_of_lt (by omega), mem_fishburnAvoiding_pair]
  refine ⟨⟨?_, ?_, ?_⟩, Fin.ext ?_⟩
  · dsimp only [pos1324DirectPerm]; rw [hcast_fb, isFishburn_directSum_iff]
    exact ⟨headLastPerm_isFishburn k₀, hfτ⟩
  · dsimp only [pos1324DirectPerm]
    rw [avoidsPattern_castPerm_iff, avoidsPattern_directSum_perm321_iff]
    exact ⟨headLastPerm_avoidsPattern_perm321 k₀, h321τ⟩
  · dsimp only [pos1324DirectPerm]
    rw [avoidsPattern_castPerm_iff, avoidsPattern_directSum_headLastPerm_perm1324_iff (by omega) τ]
    exact h213τ
  · rw [pos1324DirectPerm_val, dite_eq_left_of_eq_true (eq_true (show 1 < k₀ + 1 by omega))]
    exact val_headLastPerm_of_pos (i := ⟨1, by omega⟩) Nat.zero_lt_one

private def pos1324SingleFun (n k₀ s i : ℕ) : ℕ :=
  if i = 0 then k₀ else if i ≤ 1 + s then i - 1 else if i = 2 + s then n - 1
  else if i ≤ k₀ + 1 then i - 2 else i - 1

private def pos1324SingleInv (n k₀ s v : ℕ) : ℕ :=
  if v ≤ s then v + 1 else if v < k₀ then v + 2 else if v = k₀ then 0
  else if v < n - 1 then v + 1 else 2 + s

private lemma pos1324SingleFun_lt {n k₀ s i : ℕ} (hkn : k₀ + 3 ≤ n) (hi : i < n) :
    pos1324SingleFun n k₀ s i < n := by
  dsimp only [pos1324SingleFun]; split_ifs <;> omega

private lemma pos1324SingleInv_lt {n k₀ s v : ℕ} (hkn : k₀ + 3 ≤ n) (hs : s < k₀ - 1) :
    pos1324SingleInv n k₀ s v < n := by
  dsimp only [pos1324SingleInv]; split_ifs <;> omega

private lemma pos1324SingleInv_pos1324SingleFun {n k₀ s i : ℕ} (hkn : k₀ + 3 ≤ n)
    (hs : s < k₀ - 1) (hi : i < n) :
    pos1324SingleInv n k₀ s (pos1324SingleFun n k₀ s i) = i := by
  dsimp only [pos1324SingleFun]
  split_ifs with h1 h2 h3 h4
  · dsimp only [pos1324SingleInv]; simp [h1]; omega
  · dsimp only [pos1324SingleInv]
    rw [ite_eq_left_iff.mpr (fun h ↦ by exfalso; omega)]; omega
  · dsimp only [pos1324SingleInv]
    rw [ite_eq_right_iff.mpr (fun h ↦ by exfalso; omega),
      ite_eq_right_iff.mpr (fun h ↦ by exfalso; omega),
      ite_eq_right_iff.mpr (fun h ↦ by exfalso; omega),
      ite_eq_right_iff.mpr (fun h ↦ by exfalso; omega)]
    omega
  · dsimp only [pos1324SingleInv]
    rw [ite_eq_right_iff.mpr (fun h ↦ by exfalso; omega),
      ite_eq_left_iff.mpr (fun h ↦ by exfalso; omega)]
    omega
  · dsimp only [pos1324SingleInv]
    rw [ite_eq_right_iff.mpr (fun h ↦ by exfalso; omega),
      ite_eq_right_iff.mpr (fun h ↦ by exfalso; omega),
      ite_eq_right_iff.mpr (fun h ↦ by exfalso; omega),
      ite_eq_left_iff.mpr (fun h ↦ by exfalso; omega)]
    omega

private lemma pos1324SingleFun_pos1324SingleInv {n k₀ s v : ℕ} (hs : s < k₀ - 1)
    (hv : v < n) : pos1324SingleFun n k₀ s (pos1324SingleInv n k₀ s v) = v := by
  dsimp only [pos1324SingleInv]
  split_ifs with h1 h2 h3 h4
  · dsimp only [pos1324SingleFun]
    rw [ite_eq_right_iff.mpr (fun h ↦ by exfalso; omega),
      ite_eq_left_iff.mpr (fun h ↦ by exfalso; omega)]
    omega
  · dsimp only [pos1324SingleFun]
    rw [ite_eq_right_iff.mpr (fun h ↦ by exfalso; omega),
      ite_eq_right_iff.mpr (fun h ↦ by exfalso; omega),
      ite_eq_right_iff.mpr (fun h ↦ by exfalso; omega),
      ite_eq_left_iff.mpr (fun h ↦ by exfalso; omega)]
    omega
  · dsimp only [pos1324SingleFun]; simp [h3]
  · dsimp only [pos1324SingleFun]
    rw [ite_eq_right_iff.mpr (fun h ↦ by exfalso; omega),
      ite_eq_right_iff.mpr (fun h ↦ by exfalso; omega),
      ite_eq_right_iff.mpr (fun h ↦ by exfalso; omega),
      ite_eq_right_iff.mpr (fun h ↦ by exfalso; omega)]
    omega
  · dsimp only [pos1324SingleFun]
    rw [ite_eq_right_iff.mpr (fun h ↦ by exfalso; omega),
      ite_eq_right_iff.mpr (fun h ↦ by exfalso; omega),
      ite_eq_left_iff.mpr (fun h ↦ by exfalso; omega)]
    omega

private def pos1324SinglePerm (n k₀ s : ℕ) (_hk : 2 ≤ k₀) (hkn : k₀ + 3 ≤ n)
    (hs : s < k₀ - 1) : Perm (Fin n) where
  toFun i := ⟨pos1324SingleFun n k₀ s i.val, pos1324SingleFun_lt hkn i.isLt⟩
  invFun v := ⟨pos1324SingleInv n k₀ s v.val, pos1324SingleInv_lt hkn hs⟩
  left_inv i := Fin.ext (pos1324SingleInv_pos1324SingleFun hkn hs i.isLt)
  right_inv v := Fin.ext (pos1324SingleFun_pos1324SingleInv hs v.isLt)

private lemma pos1324SinglePerm_val (n k₀ s : ℕ) (hk : 2 ≤ k₀) (hkn : k₀ + 3 ≤ n)
    (hs : s < k₀ - 1) (i : Fin n) :
    (pos1324SinglePerm n k₀ s hk hkn hs i).val =
      if i.val = 0 then k₀ else if i.val ≤ 1 + s then i.val - 1
      else if i.val = 2 + s then n - 1 else if i.val ≤ k₀ + 1 then i.val - 2 else i.val - 1 := rfl

private lemma pos1324SinglePerm_symm_val (n k₀ s : ℕ) (hk : 2 ≤ k₀) (hkn : k₀ + 3 ≤ n)
    (hs : s < k₀ - 1) (v : Fin n) :
    ((pos1324SinglePerm n k₀ s hk hkn hs).symm v).val = pos1324SingleInv n k₀ s v.val := rfl

private lemma pos1324SinglePerm_symm_last (n k₀ s : ℕ) (hk : 2 ≤ k₀) (hkn : k₀ + 3 ≤ n)
    (hs : s < k₀ - 1) :
    ((pos1324SinglePerm n k₀ s hk hkn hs).symm ⟨n - 1, by omega⟩).val = 2 + s := by
  rw [pos1324SinglePerm_symm_val]; dsimp only [pos1324SingleInv]
  rw [ite_eq_right_iff.mpr (fun h ↦ by exfalso; omega),
    ite_eq_right_iff.mpr (fun h ↦ by exfalso; omega),
    ite_eq_right_iff.mpr (fun h ↦ by exfalso; omega),
    ite_eq_right_iff.mpr (fun h ↦ by exfalso; omega)]

private lemma pos1324SinglePerm_mem_pos2 (n k₀ s : ℕ) (hk : 2 ≤ k₀) (hkn : k₀ + 3 ≤ n)
    (hs : s < k₀ - 1) :
    pos1324SinglePerm n k₀ s hk hkn hs ∈ fishburnAvoidingPos2 n [perm1324] := by
  let ω := pos1324SinglePerm n k₀ s hk hkn hs
  have hcompl_sm : ∀ a b : Fin n, a < b → ¬ (a.val = 0 ∨ a.val = 2 + s) →
      ¬ (b.val = 0 ∨ b.val = 2 + s) → ω a < ω b := by
    intro a b hab ha hb; have hab' : a.val < b.val := hab; push Not at ha hb
    rw [Fin.lt_def, pos1324SinglePerm_val, pos1324SinglePerm_val]; split_ifs <;> omega
  rw [mem_fishburnAvoidingPos2_of_lt (by omega), mem_fishburnAvoiding_pair]
  refine ⟨⟨?_, avoidsPattern_perm321_of_partition_strictMono ω
      (fun i ↦ i.val = 0 ∨ i.val = 2 + s) ?_ hcompl_sm, ?_⟩,
    Fin.ext (by rw [pos1324SinglePerm_val]; simp)⟩
  · refine isFishburn_of_pred_pos_lt ω fun i r hir hirv hpos ↦ ?_
    have hi_lt := i.isLt; have hr_lt := r.isLt; have hirv' : (ω i).val < (ω r).val := hirv
    rw [pos1324SinglePerm_val] at hpos hirv'; rw [pos1324SinglePerm_val (i := r)] at hirv'
    have hi2 : 2 ≤ i.val ∧ i.val ≠ 2 + s := by split_ifs at hpos hirv' <;> omega
    let p_idx : ℕ :=
      if i.val = 3 + s then 1 + s else if i.val = k₀ + 2 then 0 else i.val - 1
    refine ⟨⟨p_idx, by dsimp [p_idx]; split_ifs <;> omega⟩,
      Fin.lt_def.mpr (by dsimp [p_idx]; split_ifs <;> omega), ?_⟩
    change pos1324SingleFun n k₀ s p_idx + 1 = pos1324SingleFun n k₀ s i.val
    dsimp [p_idx]; split_ifs <;> (dsimp [pos1324SingleFun]; split_ifs <;> omega)
  · intro a b hab ha hb; have hab' : a.val < b.val := hab
    rw [Fin.lt_def, pos1324SinglePerm_val, pos1324SinglePerm_val]
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> split_ifs <;> omega
  · rw [avoidsPattern_perm1324_iff]
    intro a b c d hab hbc _ ⟨_, hcb, hbd⟩
    have hb0 : b.val ≠ 0 := by have : a.val < b.val := hab; omega
    have hc0 : c.val ≠ 0 := by have : b.val < c.val := hbc; omega
    have hb_ne : b.val ≠ 2 + s := fun _ ↦ by
      have hbd' : (ω b).val < (ω d).val := hbd; have := (ω d).isLt
      rw [pos1324SinglePerm_val] at hbd'; split_ifs at hbd' <;> omega
    have hc_ne : c.val ≠ 2 + s := fun _ ↦ by
      have hcb' : (ω c).val < (ω b).val := hcb; have := (ω b).isLt
      rw [pos1324SinglePerm_val] at hcb'; split_ifs at hcb' <;> omega
    exact lt_asymm hcb (hcompl_sm b c hbc (by tauto) (by tauto))

private def pos1324BlockFun (n k₀ s i : ℕ) : ℕ :=
  if i = 0 then k₀ else if i ≤ 1 + s then i - 1
  else if i ≤ n - k₀ + s then i + k₀ - 1 - s else i + k₀ - n

private def pos1324BlockInv (n k₀ s v : ℕ) : ℕ :=
  if v ≤ s then v + 1 else if v < k₀ then v + n - k₀
  else if v = k₀ then 0 else v + 1 + s - k₀

private lemma pos1324BlockFun_lt {n k₀ s i : ℕ} (hkn : k₀ + 3 ≤ n) (hi : i < n) :
    pos1324BlockFun n k₀ s i < n := by
  dsimp only [pos1324BlockFun]; split_ifs <;> omega

private lemma pos1324BlockInv_lt {n k₀ s v : ℕ} (hkn : k₀ + 3 ≤ n) (hs : s < k₀ - 1)
    (hv : v < n) : pos1324BlockInv n k₀ s v < n := by
  dsimp only [pos1324BlockInv]; split_ifs <;> omega

private lemma pos1324BlockInv_pos1324BlockFun {n k₀ s i : ℕ} (hkn : k₀ + 3 ≤ n)
    (hs : s < k₀ - 1) (hi : i < n) :
    pos1324BlockInv n k₀ s (pos1324BlockFun n k₀ s i) = i := by
  dsimp only [pos1324BlockFun, pos1324BlockInv]; split_ifs <;> omega

private lemma pos1324BlockFun_pos1324BlockInv {n k₀ s v : ℕ} (hkn : k₀ + 3 ≤ n)
    (hv : v < n) :
    pos1324BlockFun n k₀ s (pos1324BlockInv n k₀ s v) = v := by
  dsimp only [pos1324BlockInv]
  split_ifs with h1 h2 h3
  · dsimp only [pos1324BlockFun]
    rw [ite_eq_right_iff.mpr (fun h ↦ by exfalso; omega),
      ite_eq_left_iff.mpr (fun h ↦ by exfalso; omega)]
    omega
  · dsimp only [pos1324BlockFun]
    rw [ite_eq_right_iff.mpr (fun h ↦ by exfalso; omega),
      ite_eq_right_iff.mpr (fun h ↦ by exfalso; omega),
      ite_eq_right_iff.mpr (fun h ↦ by exfalso; omega)]
    omega
  · dsimp only [pos1324BlockFun]; simp [h3]
  · dsimp only [pos1324BlockFun]
    rw [ite_eq_right_iff.mpr (fun h ↦ by exfalso; omega),
      ite_eq_right_iff.mpr (fun h ↦ by exfalso; omega),
      ite_eq_left_iff.mpr (fun h ↦ by exfalso; omega)]
    omega

private def pos1324BlockPerm (n k₀ s : ℕ) (_hk : 2 ≤ k₀) (hkn : k₀ + 3 ≤ n)
    (hs : s < k₀ - 1) : Perm (Fin n) where
  toFun i := ⟨pos1324BlockFun n k₀ s i.val, pos1324BlockFun_lt hkn i.isLt⟩
  invFun v := ⟨pos1324BlockInv n k₀ s v.val, pos1324BlockInv_lt hkn hs v.isLt⟩
  left_inv i := Fin.ext (pos1324BlockInv_pos1324BlockFun hkn hs i.isLt)
  right_inv v := Fin.ext (pos1324BlockFun_pos1324BlockInv hkn v.isLt)

private lemma pos1324BlockPerm_val (n k₀ s : ℕ) (hk : 2 ≤ k₀) (hkn : k₀ + 3 ≤ n)
    (hs : s < k₀ - 1) (i : Fin n) :
    (pos1324BlockPerm n k₀ s hk hkn hs i).val =
      if i.val = 0 then k₀ else if i.val ≤ 1 + s then i.val - 1
      else if i.val ≤ n - k₀ + s then i.val + k₀ - 1 - s else i.val + k₀ - n := rfl

private lemma pos1324BlockPerm_symm_val (n k₀ s : ℕ) (hk : 2 ≤ k₀) (hkn : k₀ + 3 ≤ n)
    (hs : s < k₀ - 1) (v : Fin n) :
    ((pos1324BlockPerm n k₀ s hk hkn hs).symm v).val = pos1324BlockInv n k₀ s v.val := rfl

private lemma pos1324BlockPerm_symm_succ (n k₀ s : ℕ) (hk : 2 ≤ k₀) (hkn : k₀ + 3 ≤ n)
    (hs : s < k₀ - 1) :
    ((pos1324BlockPerm n k₀ s hk hkn hs).symm ⟨k₀ + 1, by omega⟩).val = 2 + s := by
  rw [pos1324BlockPerm_symm_val]; dsimp only [pos1324BlockInv]
  rw [ite_eq_right_iff.mpr (fun h ↦ by exfalso; omega),
    ite_eq_right_iff.mpr (fun h ↦ by exfalso; omega),
    ite_eq_right_iff.mpr (fun h ↦ by exfalso; omega)]
  omega

private lemma pos1324BlockPerm_lt_k0_iff {n k₀ s : ℕ} (hk : 2 ≤ k₀) (hkn : k₀ + 3 ≤ n)
    (hs : s < k₀ - 1) (i : Fin n) :
    (pos1324BlockPerm n k₀ s hk hkn hs i).val < k₀ ↔
      (1 ≤ i.val ∧ i.val ≤ 1 + s) ∨ n - k₀ + s < i.val := by
  have := i.isLt; rw [pos1324BlockPerm_val]; split_ifs <;> omega

private lemma pos1324BlockPerm_mem_pos2 (n k₀ s : ℕ) (hk : 2 ≤ k₀) (hkn : k₀ + 3 ≤ n)
    (hs : s < k₀ - 1) :
    pos1324BlockPerm n k₀ s hk hkn hs ∈ fishburnAvoidingPos2 n [perm1324] := by
  let ω := pos1324BlockPerm n k₀ s hk hkn hs
  have hlo : ∀ a b : Fin n, a < b → (ω a).val < k₀ → (ω b).val < k₀ → ω a < ω b := by
    intro a b hab ha hb; have hab' : a.val < b.val := hab
    rw [Fin.lt_def, pos1324BlockPerm_val, pos1324BlockPerm_val]
    rw [pos1324BlockPerm_val] at ha hb; split_ifs at ha hb ⊢ <;> omega
  have hhi : ∀ a b : Fin n, a < b → ¬ (ω a).val < k₀ → ¬ (ω b).val < k₀ → ω a < ω b := by
    intro a b hab ha hb; have hab' : a.val < b.val := hab
    rw [Fin.lt_def, pos1324BlockPerm_val, pos1324BlockPerm_val]
    rw [pos1324BlockPerm_val] at ha hb; split_ifs at ha hb ⊢ <;> omega
  rw [mem_fishburnAvoidingPos2_of_lt (by omega), mem_fishburnAvoiding_pair]
  refine ⟨⟨?_, avoidsPattern_perm321_of_partition_strictMono ω
      (fun i ↦ (ω i).val < k₀) hlo hhi, ?_⟩,
    Fin.ext (by rw [pos1324BlockPerm_val]; simp)⟩
  · refine isFishburn_of_pred_pos_lt ω fun i r hir hirv hpos ↦ ?_
    have hi_lt := i.isLt; have hr_lt := r.isLt; have hirv' : (ω i).val < (ω r).val := hirv
    rw [pos1324BlockPerm_val] at hpos hirv'; rw [pos1324BlockPerm_val (i := r)] at hirv'
    have hi2 : 2 ≤ i.val ∧ i.val ≠ n - k₀ + s := by split_ifs at hpos hirv' <;> omega
    let p_idx : ℕ :=
      if i.val = 2 + s then 0 else if i.val = n + 1 - k₀ + s then 1 + s else i.val - 1
    refine ⟨⟨p_idx, by dsimp [p_idx]; split_ifs <;> omega⟩,
      Fin.lt_def.mpr (by dsimp [p_idx]; split_ifs <;> omega), ?_⟩
    change pos1324BlockFun n k₀ s p_idx + 1 = pos1324BlockFun n k₀ s i.val
    dsimp [p_idx]; split_ifs <;> (dsimp [pos1324BlockFun]; split_ifs <;> omega)
  · rw [avoidsPattern_perm1324_iff]
    intro a b c d hab hbc hcd ⟨_, hcb, hbd⟩
    have hb_ge : ¬ (ω b).val < k₀ := fun hbk ↦
      lt_asymm hcb (hlo b c hbc hbk (lt_trans (Fin.lt_def.mp hcb) hbk))
    have hc_lt : (ω c).val < k₀ := by
      by_contra hck; exact lt_asymm hcb (hhi b c hbc hb_ge hck)
    have hd_ge : ¬ (ω d).val < k₀ := by have : (ω b).val < (ω d).val := hbd; omega
    have hab' : a.val < b.val := hab; have hbc' : b.val < c.val := hbc
    have hcd' : c.val < d.val := hcd
    have hb_not := (pos1324BlockPerm_lt_k0_iff hk hkn hs b).not.mp hb_ge
    have hc_rng := (pos1324BlockPerm_lt_k0_iff hk hkn hs c).mp hc_lt
    have hd_not := (pos1324BlockPerm_lt_k0_iff hk hkn hs d).not.mp hd_ge
    omega

private lemma pos_le_pred_head_of_val_le {n k₀ : ℕ} (hn : 6 ≤ n) (hk : 2 ≤ k₀)
    (hkn : k₀ + 3 ≤ n) {ω : Perm (Fin n)}
    (h321 : ω.AvoidsPattern PatternPerm.perm321)
    (h0 : (ω ⟨0, by omega⟩).val = k₀) (h1 : (ω ⟨1, by omega⟩).val = 0)
    {x : Fin n} (hx : (ω x).val ≤ k₀) :
    x ≤ ω.symm ⟨k₀ - 1, by omega⟩ := by
  let p := ω.symm ⟨k₀ - 1, by omega⟩
  have hp_v : (ω p).val = k₀ - 1 := congrArg Fin.val (ω.apply_symm_apply _)
  have hp_ge2 : 2 ≤ p.val := pos2_index_ge_two (by omega) ω (by omega) (by omega)
  change x ≤ p
  by_cases hxk : (ω x).val = k₀
  · rw [ω.injective (Fin.ext (hxk.trans h0.symm))]; exact Fin.le_def.mpr (Nat.zero_le _)
  · by_cases hx0 : (ω x).val = 0
    · rw [ω.injective (Fin.ext (hx0.trans h1.symm))]; exact Fin.le_def.mpr (by dsimp; omega)
    · by_cases hxp : (ω x).val = k₀ - 1
      · rw [ω.injective (Fin.ext (hxp.trans hp_v.symm))]
      · exact le_of_lt (low_pos_lt_of_avoids_perm321 (by omega) h321
          (show (ω x).val < (ω p).val by omega) (by rw [hp_v, h0]; omega))

private lemma card_gt_head_lt_pred_head {n k₀ : ℕ} (hn : 6 ≤ n) (hk : 2 ≤ k₀)
    (hkn : k₀ + 3 ≤ n) {ω : Perm (Fin n)}
    (h321 : ω.AvoidsPattern PatternPerm.perm321)
    (h0 : (ω ⟨0, by omega⟩).val = k₀) (h1 : (ω ⟨1, by omega⟩).val = 0) :
    k₀ ≤ (ω.symm ⟨k₀ - 1, by omega⟩).val ∧
      ((Finset.Iio (ω.symm ⟨k₀ - 1, by omega⟩)).filter
        fun x ↦ k₀ < (ω x).val).card =
        (ω.symm ⟨k₀ - 1, by omega⟩).val - k₀ := by
  let p := ω.symm ⟨k₀ - 1, by omega⟩
  have hp_v : (ω p).val = k₀ - 1 := congrArg Fin.val (ω.apply_symm_apply _)
  let L : Finset (Fin n) := (Finset.Iic (⟨k₀, by omega⟩ : Fin n)).map ω.symm.toEmbedding
  have hflt_le : ((Finset.Iic p).filter fun x ↦ (ω x).val ≤ k₀) = L := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Iic, L, Finset.mem_map, Function.Embedding.coeFn_mk]
    refine ⟨fun ⟨_, hxk⟩ ↦ ⟨ω x, Fin.le_def.mpr hxk, ω.symm_apply_apply x⟩, ?_⟩
    rintro ⟨v, hvk, rfl⟩
    have hxv : (ω (ω.symm v)).val ≤ k₀ := by rw [ω.apply_symm_apply]; exact hvk
    exact ⟨pos_le_pred_head_of_val_le hn hk hkn h321 h0 h1 hxv, hxv⟩
  have hunion : Finset.Iic p =
      ((Finset.Iic p).filter fun x ↦ (ω x).val ≤ k₀) ∪
        ((Finset.Iio p).filter fun x ↦ k₀ < (ω x).val) := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Iic, Finset.mem_Iio]
    refine ⟨fun hle ↦ ?_, fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ le_of_lt h2.1)⟩
    by_cases hxk : (ω x).val ≤ k₀
    · exact Or.inl ⟨hle, hxk⟩
    · exact Or.inr ⟨lt_of_le_of_ne hle fun h ↦ by rw [h] at hxk; omega, not_le.mp hxk⟩
  have hdisj : Disjoint ((Finset.Iic p).filter fun x ↦ (ω x).val ≤ k₀)
      ((Finset.Iio p).filter fun x ↦ k₀ < (ω x).val) :=
    Finset.disjoint_left.mpr fun x hle hgt ↦ by
      have := (Finset.mem_filter.mp hle).2; have := (Finset.mem_filter.mp hgt).2; omega
  have hcard := congrArg Finset.card hunion
  rw [Fin.card_Iic, Finset.card_union_of_disjoint hdisj, hflt_le, Finset.card_map,
    Fin.card_Iic] at hcard
  dsimp only [p] at hcard; omega

private lemma eq_pos1324DirectPerm_of_pred_eq {n k₀ : ℕ} (hn : 6 ≤ n) (hk : 2 ≤ k₀)
    (hkn : k₀ + 3 ≤ n) {ω : Perm (Fin n)} (hω : ω ∈ fishburnAvoidingPos2 n [perm1324])
    (h0 : (ω ⟨0, by omega⟩).val = k₀) (hp_eq : (ω.symm ⟨k₀ - 1, by omega⟩).val = k₀) :
    ∃ τ ∈ fishburnAvoiding (n - 1 - k₀) [PatternPerm.perm321, PatternPerm.perm213],
      pos1324DirectPerm hkn τ = ω := by
  have h2 := (mem_fishburnAvoidingPos2_of_lt (by omega) [perm1324] ω).mp hω
  rcases mem_fishburnAvoiding_pair.mp h2.1 with ⟨hf, h321, h1324⟩
  have h1 : (ω ⟨1, by omega⟩).val = 0 := congrArg Fin.val h2.2
  have hcard0 : ((Finset.Iio (ω.symm ⟨k₀ - 1, by omega⟩)).filter
      fun y ↦ k₀ < (ω y).val) = ∅ := by
    rw [← Finset.card_eq_zero, (card_gt_head_lt_pred_head hn hk hkn h321 h0 h1).2, hp_eq,
      Nat.sub_self]
  have hhi_ge : ∀ i : Fin (n - 1 - k₀), k₀ + 1 ≤ (ω ⟨k₀ + 1 + i.val, by omega⟩).val := fun i ↦ by
    by_contra hlt
    have hle := pos_le_pred_head_of_val_le hn hk hkn h321 h0 h1
      (x := ⟨k₀ + 1 + i.val, by omega⟩) (by omega)
    have hle' : k₀ + 1 + i.val ≤ (ω.symm ⟨k₀ - 1, by omega⟩).val := hle
    omega
  have hsymm_ge : ∀ v : Fin (n - 1 - k₀),
      k₀ + 1 ≤ (ω.symm ⟨k₀ + 1 + v.val, by omega⟩).val := fun v ↦ by
    by_contra hlt
    let x := ω.symm ⟨k₀ + 1 + v.val, by omega⟩
    have hx_v : (ω x).val = k₀ + 1 + v.val := congrArg Fin.val (ω.apply_symm_apply _)
    have hx_ne : x ≠ ω.symm ⟨k₀ - 1, by omega⟩ := fun h ↦ by
      have := congrArg (fun y ↦ (ω y).val) h
      have hp_v : (ω (ω.symm ⟨k₀ - 1, by omega⟩)).val = k₀ - 1 :=
        congrArg Fin.val (ω.apply_symm_apply _)
      rw [hx_v, hp_v] at this; omega
    have hx_lt : x < ω.symm ⟨k₀ - 1, by omega⟩ := lt_of_le_of_ne
      (Fin.le_def.mpr (by rw [hp_eq]; have : x.val < k₀ + 1 := not_le.mp hlt; omega)) hx_ne
    have hx_mem : x ∈ (Finset.Iio (ω.symm ⟨k₀ - 1, by omega⟩)).filter fun y ↦ k₀ < (ω y).val :=
      Finset.mem_filter.mpr ⟨Finset.mem_Iio.mpr hx_lt, by omega⟩
    rw [hcard0] at hx_mem; exact Finset.notMem_empty _ hx_mem
  let τ : Perm (Fin (n - 1 - k₀)) :=
    { toFun := fun i ↦ ⟨(ω ⟨k₀ + 1 + i.val, by omega⟩).val - (k₀ + 1), by
        have := (ω ⟨k₀ + 1 + i.val, by omega⟩).isLt; have := hhi_ge i; omega⟩
      invFun := fun v ↦ ⟨(ω.symm ⟨k₀ + 1 + v.val, by omega⟩).val - (k₀ + 1), by
        have := (ω.symm ⟨k₀ + 1 + v.val, by omega⟩).isLt; have := hsymm_ge v; omega⟩
      left_inv := fun i ↦ Fin.ext <| by
        have hi := hhi_ge i
        have hidx : (⟨k₀ + 1 + ((ω ⟨k₀ + 1 + i.val, by omega⟩).val - (k₀ + 1)),
            by omega⟩ : Fin n) = ω ⟨k₀ + 1 + i.val, by omega⟩ := Fin.ext (by dsimp; omega)
        dsimp only; rw [hidx, Equiv.symm_apply_apply]; dsimp; omega
      right_inv := fun v ↦ Fin.ext <| by
        have hv := hsymm_ge v
        have hidx : (⟨k₀ + 1 + ((ω.symm ⟨k₀ + 1 + v.val, by omega⟩).val - (k₀ + 1)),
            by omega⟩ : Fin n) = ω.symm ⟨k₀ + 1 + v.val, by omega⟩ := Fin.ext (by dsimp; omega)
        dsimp only; rw [hidx, Equiv.apply_symm_apply]; dsimp; omega }
  have hω_eq : pos1324DirectPerm hkn τ = ω := by
    refine (eq_of_eq_on_of_strictMono_compl
      (fun x : Fin n ↦ x.val = 0 ∨ k₀ + 1 ≤ x.val) ?_ ?_ ?_).symm
    · intro x hx; ext; rw [pos1324DirectPerm_val]
      rcases hx with hx0 | hxge
      · rw [show x = ⟨0, by omega⟩ from Fin.ext hx0, h0,
          dite_eq_left_of_eq_true (eq_true (show (0 : ℕ) < k₀ + 1 by omega))]
        exact (Fin.val_last k₀).symm
      · rw [dite_eq_right_of_eq_false (eq_false (show ¬ x.val < k₀ + 1 by omega))]
        have hi := hhi_ge ⟨x.val - (k₀ + 1), by have := x.isLt; omega⟩
        have hidx : (⟨k₀ + 1 + (x.val - (k₀ + 1)), by omega⟩ : Fin n) = x :=
          Fin.ext (by dsimp; omega)
        have hτx : (τ ⟨x.val - (k₀ + 1), by have := x.isLt; omega⟩).val =
            (ω ⟨k₀ + 1 + (x.val - (k₀ + 1)), by omega⟩).val - (k₀ + 1) := rfl
        rw [hidx] at hi; rw [hτx, hidx]; omega
    · intro a b ha hb hab; push Not at ha hb
      rcases lt_or_gt_of_ne (fun h ↦ hab.ne (ω.injective h)) with hlt | hgt
      · exact hlt
      · exfalso
        have ha_le : (ω a).val < k₀ := by
          by_contra hge_k
          by_cases heq_k : (ω a).val = k₀
          · exact ha.1 (congrArg Fin.val (ω.injective (Fin.ext (heq_k.trans h0.symm))))
          · have ha_lt_p : a < ω.symm ⟨k₀ - 1, by omega⟩ := by
              rcases eq_or_lt_of_le (Fin.le_def.mpr (show a.val ≤
                  (ω.symm ⟨k₀ - 1, by omega⟩).val by omega)) with heq_p | hlt_p
              · have hp_v : (ω (ω.symm ⟨k₀ - 1, by omega⟩)).val = k₀ - 1 :=
                  congrArg Fin.val (ω.apply_symm_apply _)
                rw [heq_p] at hge_k; omega
              · exact hlt_p
            have hmem : a ∈ (Finset.Iio (ω.symm ⟨k₀ - 1, by omega⟩)).filter
                fun y ↦ k₀ < (ω y).val :=
              Finset.mem_filter.mpr ⟨Finset.mem_Iio.mpr ha_lt_p, by omega⟩
            rw [hcard0] at hmem; exact Finset.notMem_empty _ hmem
        exact (avoidsPattern_perm321_iff ω).mp h321 ⟨0, by omega⟩ a b
          (Fin.lt_def.mpr (Nat.pos_of_ne_zero ha.1)) hab ⟨hgt, Fin.lt_def.mpr (h0.symm ▸ ha_le)⟩
    · intro a b ha hb hab; have hab' : a.val < b.val := hab; push Not at ha hb
      rw [Fin.lt_def, pos1324DirectPerm_val, pos1324DirectPerm_val,
        dite_eq_left_of_eq_true (eq_true ha.2), dite_eq_left_of_eq_true (eq_true hb.2),
        val_headLastPerm_of_pos (Nat.pos_of_ne_zero ha.1),
        val_headLastPerm_of_pos (Nat.pos_of_ne_zero hb.1)]
      dsimp; omega
  refine ⟨τ, ?_, hω_eq⟩
  rw [← hω_eq] at hf h321 h1324; dsimp only [pos1324DirectPerm] at hf h321 h1324
  have hcast_fb : ∀ {a b : ℕ} (h : a = b) (σ : Perm (Fin a)),
      (castPerm h σ).IsFishburn ↔ σ.IsFishburn := fun h σ ↦ by subst h; rw [castPerm_refl]
  rw [hcast_fb, isFishburn_directSum_iff] at hf
  rw [avoidsPattern_castPerm_iff, avoidsPattern_directSum_perm321_iff] at h321
  rw [avoidsPattern_castPerm_iff,
    avoidsPattern_directSum_headLastPerm_perm1324_iff (by omega) τ] at h1324
  exact mem_fishburnAvoiding_pair.mpr ⟨hf.2, h321.2, h1324⟩

private lemma eq_pos1324SinglePerm_of_pred_eq_succ {n k₀ : ℕ} (hn : 6 ≤ n) (hk : 2 ≤ k₀)
    (hkn : k₀ + 3 ≤ n) {ω : Perm (Fin n)} (hω : ω ∈ fishburnAvoidingPos2 n [perm1324])
    (h0 : (ω ⟨0, by omega⟩).val = k₀) (hp_eq : (ω.symm ⟨k₀ - 1, by omega⟩).val = k₀ + 1) :
    ∃ s : Fin (k₀ - 1), pos1324SinglePerm n k₀ s.val hk hkn s.isLt = ω := by
  have h2 := (mem_fishburnAvoidingPos2_of_lt (by omega) [perm1324] ω).mp hω
  rcases mem_fishburnAvoiding_pair.mp h2.1 with ⟨_, h321, h1324⟩
  have h1 : (ω ⟨1, by omega⟩).val = 0 := congrArg Fin.val h2.2
  let p := ω.symm ⟨k₀ - 1, by omega⟩
  have hp_v : (ω p).val = k₀ - 1 := congrArg Fin.val (ω.apply_symm_apply _)
  have hcard : ((Finset.Iio p).filter fun x ↦ k₀ < (ω x).val).card = 1 := by
    have hc := (card_gt_head_lt_pred_head hn hk hkn h321 h0 h1).2
    dsimp only [p] at *; omega
  obtain ⟨r, hr_singleton⟩ := Finset.card_eq_one.mp hcard
  rcases Finset.mem_filter.mp (hr_singleton ▸ Finset.mem_singleton_self r) with ⟨hr_lt_p, hr_gt_k⟩
  have hr_lt_p_fin : r < p := Finset.mem_Iio.mp hr_lt_p
  have hr_lt_p' : r.val < p.val := hr_lt_p_fin
  have hr_ge2 : 2 ≤ r.val := pos2_index_ge_two (by omega) ω (by omega) (by omega)
  have hr_max : (ω r).val = n - 1 := by
    by_contra hne_max
    have hr_lt_max : (ω r).val < n - 1 := by have := (ω r).isLt; omega
    let q_max := ω.symm ⟨n - 1, by omega⟩
    have hq_v : (ω q_max).val = n - 1 := congrArg Fin.val (ω.apply_symm_apply _)
    have hp_lt_q : p < q_max := by
      rcases lt_trichotomy q_max p with hqp | hqp | hpq
      · have hq_mem : q_max ∈ (Finset.Iio p).filter fun x ↦ k₀ < (ω x).val :=
          Finset.mem_filter.mpr ⟨Finset.mem_Iio.mpr hqp, by omega⟩
        rw [hr_singleton, Finset.mem_singleton] at hq_mem; rw [hq_mem] at hq_v; omega
      · rw [hqp] at hq_v; omega
      · exact hpq
    exact (avoidsPattern_perm1324_iff ω).mp h1324 ⟨1, by omega⟩ r p q_max
      (Fin.lt_def.mpr (by dsimp; omega)) hr_lt_p_fin hp_lt_q
      ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩
  let s : Fin (k₀ - 1) := ⟨r.val - 2, by dsimp [p] at hr_lt_p'; omega⟩
  refine ⟨s, (eq_of_eq_on_of_strictMono_compl
    (fun x : Fin n ↦ x.val = 0 ∨ x.val = r.val) ?_ ?_ ?_).symm⟩
  · intro x hx; ext; rw [pos1324SinglePerm_val]
    rcases hx with hx0 | hxr
    · rw [show x = ⟨0, by omega⟩ from Fin.ext hx0, h0]; simp
    · rw [show x = r from Fin.ext hxr, hr_max]; dsimp [s]; split_ifs <;> omega
  · intro a b ha hb hab; push Not at ha hb
    rcases lt_or_gt_of_ne (fun h ↦ hab.ne (ω.injective h)) with hlt | hgt
    · exact hlt
    · exfalso
      have hval_le_of_le_p : ∀ u : Fin n, u ≤ p → u.val ≠ 0 → u.val ≠ r.val →
          (ω u).val < k₀ := fun u hup hu0 hur ↦ by
        by_contra hge
        by_cases heq : (ω u).val = k₀
        · exact hu0 (congrArg Fin.val (ω.injective (Fin.ext (heq.trans h0.symm))))
        · have hup_lt : u < p := lt_of_le_of_ne hup fun h ↦ by rw [h] at hge; omega
          have hu_mem : u ∈ (Finset.Iio p).filter fun x ↦ k₀ < (ω x).val :=
            Finset.mem_filter.mpr ⟨Finset.mem_Iio.mpr hup_lt, by omega⟩
          rw [hr_singleton, Finset.mem_singleton] at hu_mem
          exact hur (congrArg Fin.val hu_mem)
      by_cases hbp : b ≤ p
      · have ha_lt_k := hval_le_of_le_p a (le_trans (le_of_lt hab) hbp) ha.1 ha.2
        exact (avoidsPattern_perm321_iff ω).mp h321 ⟨0, by omega⟩ a b
          (Fin.lt_def.mpr (Nat.pos_of_ne_zero ha.1)) hab ⟨hgt, Fin.lt_def.mpr (by omega)⟩
      · have hp_lt_b : p < b := not_le.mp hbp
        have hb_gt_k : k₀ < (ω b).val := by
          by_contra hle
          exact not_le.mpr hp_lt_b
            (pos_le_pred_head_of_val_le hn hk hkn h321 h0 h1 (not_lt.mp hle))
        by_cases hap : a ≤ p
        · have ha_lt_k := hval_le_of_le_p a hap ha.1 ha.2
          have : (ω b).val < (ω a).val := hgt; omega
        · have hr_lt_a : r < a := lt_trans hr_lt_p_fin (not_le.mp hap)
          have hne : (ω a).val ≠ n - 1 := fun h ↦ ha.2 <|
            congrArg Fin.val (ω.injective (Fin.ext (h.trans hr_max.symm)))
          exact (avoidsPattern_perm321_iff ω).mp h321 r a b hr_lt_a hab
            ⟨hgt, Fin.lt_def.mpr (by have := (ω a).isLt; omega)⟩
  · intro a b ha hb hab; have hab' : a.val < b.val := hab; push Not at ha hb
    rw [Fin.lt_def, pos1324SinglePerm_val, pos1324SinglePerm_val]; dsimp [s]; split_ifs <;> omega

private lemma eq_pos1324BlockPerm_of_pred_ge {n k₀ : ℕ} (hn : 6 ≤ n) (hk : 2 ≤ k₀)
    (hkn : k₀ + 3 ≤ n) {ω : Perm (Fin n)} (hω : ω ∈ fishburnAvoidingPos2 n [perm1324])
    (h0 : (ω ⟨0, by omega⟩).val = k₀) (hp_ge : k₀ + 2 ≤ (ω.symm ⟨k₀ - 1, by omega⟩).val) :
    ∃ s : Fin (k₀ - 1), pos1324BlockPerm n k₀ s.val hk hkn s.isLt = ω := by
  have h2 := (mem_fishburnAvoidingPos2_of_lt (by omega) [perm1324] ω).mp hω
  rcases mem_fishburnAvoiding_pair.mp h2.1 with ⟨hf, h321, h1324⟩
  have h1 : (ω ⟨1, by omega⟩).val = 0 := congrArg Fin.val h2.2
  let p := ω.symm ⟨k₀ - 1, by omega⟩
  have hp_v : (ω p).val = k₀ - 1 := congrArg Fin.val (ω.apply_symm_apply _)
  have hgt_pos : ∀ u : Fin n, k₀ < (ω u).val → 2 ≤ u.val := fun u hu ↦
    pos2_index_ge_two (by omega) ω (by omega) (by omega)
  have hhi_mono : ∀ a b : Fin n, a < b → b < p → k₀ < (ω a).val → k₀ < (ω b).val →
      ω a < ω b := fun a b hab hbp ha hb ↦ by
    rcases lt_or_gt_of_ne (fun h ↦ hab.ne (ω.injective h)) with hlt | hgt
    · exact hlt
    · exact absurd ⟨Fin.lt_def.mpr (by omega), hgt⟩
        ((avoidsPattern_perm321_iff ω).mp h321 a b p hab hbp)
  have hcontig : ∀ a m b : Fin n, a < m → m < b → b < p →
      k₀ < (ω a).val → k₀ < (ω b).val → k₀ < (ω m).val := fun a m b ham hmb hbp ha hb ↦ by
    by_contra hm_le
    have ha2 := hgt_pos a ha
    have hm_ne0 : m.val ≠ 0 := by have : a.val < m.val := ham; omega
    have hm_ne1 : m.val ≠ 1 := by have : a.val < m.val := ham; omega
    have hne0 : (ω m).val ≠ 0 := fun h ↦ hm_ne1 <|
      congrArg Fin.val (ω.injective (Fin.ext (h.trans h1.symm)))
    have hnek : (ω m).val ≠ k₀ := fun h ↦ hm_ne0 <|
      congrArg Fin.val (ω.injective (Fin.ext (h.trans h0.symm)))
    exact (avoidsPattern_perm1324_iff ω).mp h1324 ⟨1, by omega⟩ a m b
      (Fin.lt_def.mpr (by dsimp; omega)) ham hmb
      ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega),
       hhi_mono a b (ham.trans hmb) hbp ha hb⟩
  have hp_last : p.val = n - 1 := by
    by_contra hne_last
    let last_idx : Fin n := ⟨n - 1, by omega⟩
    have hp_lt_last : p < last_idx := Fin.lt_def.mpr (by have := p.isLt; dsimp [last_idx]; omega)
    let S_right : Finset (Fin n) := (Finset.Ioi p).image ω
    have hS_ne : S_right.Nonempty :=
      ⟨ω last_idx, Finset.mem_image.mpr ⟨last_idx, Finset.mem_Ioi.mpr hp_lt_last, rfl⟩⟩
    let s_max : Fin n := S_right.max' hS_ne
    obtain ⟨q_s, hq_mem, hq_eq⟩ := Finset.mem_image.mp (S_right.max'_mem hS_ne)
    have hp_lt_qs : p < q_s := Finset.mem_Ioi.mp hq_mem
    have hs_gt_k : k₀ < s_max.val := by
      by_contra hle
      exact not_le.mpr hp_lt_qs
        (pos_le_pred_head_of_val_le hn hk hkn h321 h0 h1 (x := q_s) (by omega))
    have hright_lt_left : ∀ a : Fin n, a < p → k₀ < (ω a).val → s_max < ω a := fun a hap ha ↦ by
      rcases lt_or_gt_of_ne (fun h ↦ (hap.trans hp_lt_qs).ne
          (ω.injective (h.trans hq_eq.symm))) with hlt | hgt
      · exact absurd ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega), hq_eq ▸ hlt⟩
          ((avoidsPattern_perm1324_iff ω).mp h1324 ⟨1, by omega⟩ a p q_s
            (Fin.lt_def.mpr (by have := hgt_pos a ha; dsimp; omega)) hap hp_lt_qs)
      · exact hgt
    have hcard_ge2 : 1 < ((Finset.Iio p).filter fun x ↦ k₀ < (ω x).val).card := by
      have hc := (card_gt_head_lt_pred_head hn hk hkn h321 h0 h1).2
      dsimp only [p] at *; omega
    obtain ⟨u₁, hu₁, u₂, hu₂, hu_ne⟩ := Finset.one_lt_card.mp hcard_ge2
    rcases Finset.mem_filter.mp hu₁ with ⟨hu₁_lt, hu₁_gt⟩
    rcases Finset.mem_filter.mp hu₂ with ⟨hu₂_lt, hu₂_gt⟩
    have hs_add2_lt : s_max.val + 2 < n := by
      rcases lt_or_gt_of_ne hu_ne with h12 | h21
      · have hsm1 : s_max.val < (ω u₁).val :=
          hright_lt_left u₁ (Finset.mem_Iio.mp hu₁_lt) hu₁_gt
        have h12v : (ω u₁).val < (ω u₂).val :=
          hhi_mono u₁ u₂ h12 (Finset.mem_Iio.mp hu₂_lt) hu₁_gt hu₂_gt
        have := (ω u₂).isLt; omega
      · have hsm2 : s_max.val < (ω u₂).val :=
          hright_lt_left u₂ (Finset.mem_Iio.mp hu₂_lt) hu₂_gt
        have h21v : (ω u₂).val < (ω u₁).val :=
          hhi_mono u₂ u₁ h21 (Finset.mem_Iio.mp hu₁_lt) hu₂_gt hu₁_gt
        have := (ω u₁).isLt; omega
    let i_v : Fin n := ω.symm ⟨s_max.val + 1, by omega⟩
    let i_w : Fin n := ω.symm ⟨s_max.val + 2, by omega⟩
    have hiv_val : (ω i_v).val = s_max.val + 1 := congrArg Fin.val (ω.apply_symm_apply _)
    have hiw_val : (ω i_w).val = s_max.val + 2 := congrArg Fin.val (ω.apply_symm_apply _)
    have hlt_p_of_gt_s : ∀ u : Fin n, s_max.val < (ω u).val → u < p := fun u hu ↦ by
      rcases lt_trichotomy u p with hlt | heq | hgt
      · exact hlt
      · rw [heq] at hu; omega
      · have hle := Fin.le_def.mp
          (S_right.le_max' (ω u) (Finset.mem_image.mpr ⟨u, Finset.mem_Ioi.mpr hgt, rfl⟩))
        omega
    have hiv_lt_p := hlt_p_of_gt_s i_v (by omega)
    have hiw_lt_p := hlt_p_of_gt_s i_w (by omega)
    have hiv_lt_iw : i_v < i_w := by
      rcases lt_or_gt_of_ne (fun h : i_v = i_w ↦ by rw [h] at hiv_val; omega) with hlt | hgt
      · exact hlt
      · have : (ω i_w).val < (ω i_v).val := hhi_mono i_w i_v hgt hiv_lt_p (by omega) (by omega)
        omega
    let k_next : Fin n := ⟨i_v.val + 1, by
      have : i_v.val < i_w.val := hiv_lt_iw; have := i_w.isLt; omega⟩
    have hk_le_iw : k_next ≤ i_w :=
      Fin.le_def.mpr (by have : i_v.val < i_w.val := hiv_lt_iw; dsimp [k_next]; omega)
    have hk_gt_k : k₀ < (ω k_next).val := by
      rcases eq_or_lt_of_le hk_le_iw with heq | hlt
      · rw [heq]; omega
      · exact hcontig i_v k_next i_w (Fin.lt_def.mpr (by dsimp [k_next]; omega)) hlt hiw_lt_p
          (by omega) (by omega)
    exact (isFishburn_iff_forall ω).mp hf i_v k_next q_s rfl
      (lt_trans (lt_of_le_of_lt hk_le_iw hiw_lt_p) hp_lt_qs)
      (Fin.lt_def.mpr (by rw [hq_eq]; omega))
      (hhi_mono i_v k_next (Fin.lt_def.mpr (by dsimp [k_next]; omega))
        (lt_of_le_of_lt hk_le_iw hiw_lt_p) (by omega) hk_gt_k)
      (by rw [hq_eq]; omega)
  let p_k1 := ω.symm ⟨k₀ + 1, by omega⟩
  have hpk1_v : (ω p_k1).val = k₀ + 1 := congrArg Fin.val (ω.apply_symm_apply _)
  have hpk1_ge2 : 2 ≤ p_k1.val := hgt_pos p_k1 (by omega)
  have hblk : ∀ d : ℕ, d < n - 1 - k₀ →
      ∃ hd_lt : p_k1.val + d < n - 1,
        (ω ⟨p_k1.val + d, lt_trans hd_lt (by omega)⟩).val = k₀ + 1 + d := by
    intro d; induction d with
    | zero =>
      intro _
      have hlt_p : p_k1 < p := lt_of_le_of_ne (Fin.le_def.mpr (by have := p_k1.isLt; omega))
        fun h ↦ by rw [h] at hpk1_v; omega
      exact ⟨by have : p_k1.val < p.val := hlt_p; omega, hpk1_v⟩
    | succ d ih =>
      intro hd1; obtain ⟨hd_lt, hd_v⟩ := ih (by omega)
      let prev : Fin n := ⟨p_k1.val + d, lt_trans hd_lt (by omega)⟩
      let q := ω.symm ⟨k₀ + 1 + (d + 1), by omega⟩
      have hq_v : (ω q).val = k₀ + 1 + (d + 1) := congrArg Fin.val (ω.apply_symm_apply _)
      have hq_lt_p : q < p := lt_of_le_of_ne (Fin.le_def.mpr (by have := q.isLt; omega))
        fun h ↦ by rw [h] at hq_v; omega
      have hp_lt_q : prev < q := by
        rcases lt_or_gt_of_ne (fun h : prev = q ↦ by
            have hv := congrArg (fun x ↦ (ω x).val) h; dsimp [prev] at hv; omega) with hlt | hgt
        · exact hlt
        · have hlt_v : (ω q).val < (ω prev).val :=
            hhi_mono q prev hgt (Fin.lt_def.mpr (by dsimp [prev]; omega)) (by omega)
              (by dsimp [prev]; omega)
          dsimp [prev] at hlt_v; omega
      have hp_lt_q' : p_k1.val + d < q.val := hp_lt_q
      have hq_lt_p' : q.val < p.val := hq_lt_p
      have hd1_lt : p_k1.val + (d + 1) < n - 1 := by omega
      refine ⟨hd1_lt, ?_⟩
      have hq_eq : q.val = p_k1.val + (d + 1) := by
        by_contra hne
        let m_idx : Fin n := ⟨p_k1.val + (d + 1), lt_trans hd1_lt (by omega)⟩
        have hm_lt_q : m_idx < q := Fin.lt_def.mpr (by dsimp [m_idx]; omega)
        have hprev_lt_m : prev < m_idx := Fin.lt_def.mpr (by dsimp [prev, m_idx]; omega)
        have hm_gt_k : k₀ < (ω m_idx).val :=
          hcontig prev m_idx q hprev_lt_m hm_lt_q hq_lt_p (by dsimp [prev]; omega) (by omega)
        have hm_gt_d : (ω prev).val < (ω m_idx).val :=
          hhi_mono prev m_idx hprev_lt_m (hm_lt_q.trans hq_lt_p) (by dsimp [prev]; omega) hm_gt_k
        have hm_lt_qv : (ω m_idx).val < (ω q).val :=
          hhi_mono m_idx q hm_lt_q hq_lt_p hm_gt_k (by omega)
        dsimp [prev] at hm_gt_d; omega
      rw [show (⟨p_k1.val + (d + 1), lt_trans hd1_lt (by omega)⟩ : Fin n) = q from
        Fin.ext hq_eq.symm]
      exact hq_v
  obtain ⟨hend_lt, _⟩ := hblk (n - 2 - k₀) (by omega)
  let s : Fin (k₀ - 1) := ⟨p_k1.val - 2, by omega⟩
  have hs_val : s.val = p_k1.val - 2 := rfl
  refine ⟨s, (eq_of_eq_on_of_strictMono_compl
    (fun i : Fin n ↦ i.val = 0 ∨ (2 + s.val ≤ i.val ∧ i.val ≤ n - k₀ + s.val)) ?_ ?_ ?_).symm⟩
  · intro x hx; ext; rw [pos1324BlockPerm_val]
    rcases hx with hx0 | ⟨hxlo, hxhi⟩
    · rw [show x = ⟨0, by omega⟩ from Fin.ext hx0, h0]; simp
    · obtain ⟨hd_lt, hd_v⟩ := hblk (x.val - (2 + s.val)) (by omega)
      have hidx :
          (⟨p_k1.val + (x.val - (2 + s.val)), lt_trans hd_lt (by omega)⟩ : Fin n) = x :=
        Fin.ext (by dsimp; omega)
      have hxv : (ω x).val = k₀ + 1 + (x.val - (2 + s.val)) := by rw [← hd_v, hidx]
      rw [hxv]; split_ifs <;> omega
  · intro a b ha hb hab; push Not at ha hb
    rcases lt_or_gt_of_ne (fun h ↦ hab.ne (ω.injective h)) with hlt | hgt
    · exact hlt
    · exfalso
      have ha_lt_k : (ω a).val < k₀ := by
        by_contra hge
        by_cases heq : (ω a).val = k₀
        · exact ha.1 (congrArg Fin.val (ω.injective (Fin.ext (heq.trans h0.symm))))
        · obtain ⟨hd_lt, hd_v⟩ := hblk ((ω a).val - (k₀ + 1)) (by have := (ω a).isLt; omega)
          have haeq : a = ⟨p_k1.val + ((ω a).val - (k₀ + 1)), lt_trans hd_lt (by omega)⟩ :=
            ω.injective (Fin.ext (by omega))
          have hv := congrArg Fin.val haeq; dsimp at hv
          have := (ω a).isLt; omega
      exact (avoidsPattern_perm321_iff ω).mp h321 ⟨0, by omega⟩ a b
        (Fin.lt_def.mpr (Nat.pos_of_ne_zero ha.1)) hab ⟨hgt, Fin.lt_def.mpr (h0.symm ▸ ha_lt_k)⟩
  · intro a b ha hb hab; have hab' : a.val < b.val := hab; push Not at ha hb
    rw [Fin.lt_def, pos1324BlockPerm_val, pos1324BlockPerm_val]; split_ifs <;> omega

private lemma card_filter_pos2_perm1324_mid {n k₀ : ℕ} (hn : 6 ≤ n) (hk : 2 ≤ k₀)
    (hkn : k₀ + 3 ≤ n) :
    ((fishburnAvoidingPos2 n [perm1324]).filter
      fun ω ↦ (ω ⟨0, by omega⟩).val = k₀).card = n + k₀ - 3 := by
  let F := (fishburnAvoidingPos2 n [perm1324]).filter fun ω ↦ (ω ⟨0, by omega⟩).val = k₀
  let F₀ := F.filter fun ω ↦ (ω.symm ⟨k₀ - 1, by omega⟩).val = k₀
  let F₁ := F.filter fun ω ↦ (ω.symm ⟨k₀ - 1, by omega⟩).val = k₀ + 1
  let F₂ := F.filter fun ω ↦ k₀ + 2 ≤ (ω.symm ⟨k₀ - 1, by omega⟩).val
  have hF_union : F = F₀ ∪ (F₁ ∪ F₂) := by
    ext ω; simp only [F₀, F₁, F₂, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hF ↦ ?_, fun h ↦ h.elim (fun h0 ↦ h0.1)
      (fun h12 ↦ h12.elim (fun h1 ↦ h1.1) (fun h2 ↦ h2.1))⟩
    have hflt := Finset.mem_filter.mp hF
    have h2 := (mem_fishburnAvoidingPos2_of_lt (by omega) [perm1324] ω).mp hflt.1
    have hge := (card_gt_head_lt_pred_head hn hk hkn
      (mem_fishburnAvoiding_pair.mp h2.1).2.1 hflt.2 (congrArg Fin.val h2.2)).1
    by_cases hp0 : (ω.symm ⟨k₀ - 1, by omega⟩).val = k₀
    · exact Or.inl ⟨hF, hp0⟩
    · by_cases hp1 : (ω.symm ⟨k₀ - 1, by omega⟩).val = k₀ + 1
      · exact Or.inr (Or.inl ⟨hF, hp1⟩)
      · exact Or.inr (Or.inr ⟨hF, by omega⟩)
  have hd12 : Disjoint F₁ F₂ := Finset.disjoint_left.mpr fun ω h1 h2 ↦ by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hd0 : Disjoint F₀ (F₁ ∪ F₂) := Finset.disjoint_left.mpr fun ω h0 h12 ↦ by
    have := (Finset.mem_filter.mp h0).2
    rcases Finset.mem_union.mp h12 with h1 | h2
    · have := (Finset.mem_filter.mp h1).2; omega
    · have := (Finset.mem_filter.mp h2).2; omega
  have hF0 : F₀ = (fishburnAvoiding (n - 1 - k₀)
      [PatternPerm.perm321, PatternPerm.perm213]).image (pos1324DirectPerm hkn) := by
    ext ω; simp only [F₀, F, Finset.mem_filter, Finset.mem_image]
    refine ⟨fun ⟨⟨hω, h0⟩, hp0⟩ ↦ eq_pos1324DirectPerm_of_pred_eq hn hk hkn hω h0 hp0, ?_⟩
    rintro ⟨τ, hτ, rfl⟩
    refine ⟨⟨pos1324DirectPerm_mem_pos2 hk hkn hτ, ?_⟩, ?_⟩
    · rw [pos1324DirectPerm_val,
        dite_eq_left_of_eq_true (eq_true (show (0 : ℕ) < k₀ + 1 by omega))]
      exact Fin.val_last k₀
    · have hsymm : (pos1324DirectPerm hkn τ).symm ⟨k₀ - 1, by omega⟩ = ⟨k₀, by omega⟩ := by
        apply (Equiv.symm_apply_eq _).mpr; ext
        rw [pos1324DirectPerm_val, dite_eq_left_of_eq_true (eq_true (by dsimp; omega)),
          val_headLastPerm_of_pos (by dsimp; omega)]
      exact congrArg Fin.val hsymm
  have hF0_inj : Function.Injective (pos1324DirectPerm hkn) := fun τ₁ τ₂ h ↦
    (directSum_inj.mp (castPerm_injective _ h)).2
  have hF1 : F₁ = Finset.univ.image
      (fun s : Fin (k₀ - 1) ↦ pos1324SinglePerm n k₀ s.val hk hkn s.isLt) := by
    ext ω; simp only [F₁, F, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨⟨hω, h0⟩, hp1⟩ ↦ eq_pos1324SinglePerm_of_pred_eq_succ hn hk hkn hω h0 hp1, ?_⟩
    rintro ⟨s, rfl⟩
    refine ⟨⟨pos1324SinglePerm_mem_pos2 n k₀ s.val hk hkn s.isLt,
      by rw [pos1324SinglePerm_val]; simp⟩, ?_⟩
    have := s.isLt; change pos1324SingleInv n k₀ s.val (k₀ - 1) = k₀ + 1
    dsimp [pos1324SingleInv]; split_ifs <;> omega
  have hF1_inj : Function.Injective
      (fun s : Fin (k₀ - 1) ↦ pos1324SinglePerm n k₀ s.val hk hkn s.isLt) := fun s₁ s₂ h ↦ by
    have hs := congrArg (fun ω : Perm (Fin n) ↦ (ω.symm ⟨n - 1, by omega⟩).val) h
    rw [pos1324SinglePerm_symm_last, pos1324SinglePerm_symm_last] at hs
    exact Fin.ext (by omega)
  have hF2 : F₂ = Finset.univ.image
      (fun s : Fin (k₀ - 1) ↦ pos1324BlockPerm n k₀ s.val hk hkn s.isLt) := by
    ext ω; simp only [F₂, F, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨⟨hω, h0⟩, hp2⟩ ↦ eq_pos1324BlockPerm_of_pred_ge hn hk hkn hω h0 hp2, ?_⟩
    rintro ⟨s, rfl⟩
    refine ⟨⟨pos1324BlockPerm_mem_pos2 n k₀ s.val hk hkn s.isLt,
      by rw [pos1324BlockPerm_val]; simp⟩, ?_⟩
    have := s.isLt; change k₀ + 2 ≤ pos1324BlockInv n k₀ s.val (k₀ - 1)
    dsimp [pos1324BlockInv]; split_ifs <;> omega
  have hF2_inj : Function.Injective
      (fun s : Fin (k₀ - 1) ↦ pos1324BlockPerm n k₀ s.val hk hkn s.isLt) := fun s₁ s₂ h ↦ by
    have hs := congrArg (fun ω : Perm (Fin n) ↦ (ω.symm ⟨k₀ + 1, by omega⟩).val) h
    rw [pos1324BlockPerm_symm_succ, pos1324BlockPerm_symm_succ] at hs
    exact Fin.ext (by omega)
  change F.card = n + k₀ - 3
  rw [hF_union, Finset.card_union_of_disjoint hd0, Finset.card_union_of_disjoint hd12,
    hF0, Finset.card_image_of_injective _ hF0_inj, lem_321_213 (by omega : 1 ≤ n - 1 - k₀),
    hF1, Finset.card_image_of_injective _ hF1_inj, Finset.card_fin,
    hF2, Finset.card_image_of_injective _ hF2_inj, Finset.card_fin]
  omega

end MidFibers1324

section MainTheorems1324

private lemma two_mul_sum_mid_1324 (m : ℕ) :
    2 * (∑ k₀ ∈ Finset.Icc 2 (m + 3), (m + 6 + k₀ - 3)) = (m + 2) * (3 * m + 11) := by
  induction m with
  | zero => decide
  | succ m ih =>
    have hsplit : Finset.Icc 2 (m + 4) = insert (m + 4) (Finset.Icc 2 (m + 3)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hcard : (Finset.Icc 2 (m + 3)).card = m + 2 := by rw [Nat.card_Icc]; omega
    have hsum_add : (∑ k₀ ∈ Finset.Icc 2 (m + 3), (m + 7 + k₀ - 3)) =
        (∑ k₀ ∈ Finset.Icc 2 (m + 3), (m + 6 + k₀ - 3)) + (m + 2) := by
      calc (∑ k₀ ∈ Finset.Icc 2 (m + 3), (m + 7 + k₀ - 3))
          = ∑ k₀ ∈ Finset.Icc 2 (m + 3), ((m + 6 + k₀ - 3) + 1) :=
            Finset.sum_congr rfl fun k₀ _ ↦ by omega
        _ = (∑ k₀ ∈ Finset.Icc 2 (m + 3), (m + 6 + k₀ - 3)) + (m + 2) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, hcard, smul_eq_mul, mul_one]
    rw [hsplit, Finset.sum_insert (by rw [Finset.mem_Icc]; omega), hsum_add]
    have hmul1 : (m + 2) * (3 * m + 11) = 3 * m ^ 2 + 17 * m + 22 := by ring
    have hmul2 : (m + 1 + 2) * (3 * (m + 1) + 11) = 3 * m ^ 2 + 23 * m + 42 := by ring
    omega

/-- For `3 ≤ n`, `|F_n^{(2)}(321, 1324)| = (3 * n ^ 2 + 22 - 15 * n) / 2`. -/
theorem prop_321_1324_2_nat {n : ℕ} (hn : 3 ≤ n) :
    (fishburnAvoidingPos2 n [perm1324]).card = (3 * n ^ 2 + 22 - 15 * n) / 2 := by
  by_cases hn3 : n = 3
  · subst hn3; decide
  · by_cases hn4 : n = 4
    · subst hn4; decide
    · by_cases hn5 : n = 5
      · subst hn5; decide
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 6 ≤ n by omega)
        have hpart : Finset.Icc 1 (m + 5) =
            insert 1 (insert (m + 4) (insert (m + 5) (Finset.Icc 2 (m + 3)))) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hn1 : 1 ∉ insert (m + 4) (insert (m + 5) (Finset.Icc 2 (m + 3))) := by
          simp only [Finset.mem_insert, Finset.mem_Icc]; omega
        have hn2 : m + 4 ∉ insert (m + 5) (Finset.Icc 2 (m + 3)) := by
          simp only [Finset.mem_insert, Finset.mem_Icc]; omega
        have hn3' : m + 5 ∉ Finset.Icc 2 (m + 3) := by rw [Finset.mem_Icc]; omega
        have hc_sub2 : ((fishburnAvoidingPos2 ((m + 4) + 2) [perm1324]).filter
            fun ω ↦ (ω 0).val = m + 4).card = m + 4 := card_filter_pos2_perm1324_sub2 (m + 2)
        have hmid : (∑ x ∈ Finset.Icc 2 (m + 3),
            ((fishburnAvoidingPos2 ((m + 4) + 2) [perm1324]).filter
              fun ω ↦ (ω 0).val = x).card) =
            ∑ x ∈ Finset.Icc 2 (m + 3), (m + 6 + x - 3) :=
          Finset.sum_congr rfl fun x hx ↦ card_filter_pos2_perm1324_mid (n := (m + 4) + 2)
            (k₀ := x) (by omega) (Finset.mem_Icc.mp hx).1
            (by have := (Finset.mem_Icc.mp hx).2; omega)
        have htot : (fishburnAvoidingPos2 (m + 6) [perm1324]).card =
            (m + 4) + ((m + 4) + (1 + ∑ x ∈ Finset.Icc 2 (m + 3), (m + 6 + x - 3))) := by
          rw [show m + 6 = (m + 4) + 2 from rfl,
            Finset.card_eq_sum_card_fiberwise
              (f := fun ω : Perm (Fin ((m + 4) + 2)) ↦ (ω 0).val) (t := Finset.Icc 1 (m + 5))
              (fun ω hω ↦ Finset.mem_coe.mpr (head_val_mem_Icc_of_pos2 hω)),
            hpart, Finset.sum_insert hn1, Finset.sum_insert hn2, Finset.sum_insert hn3',
            card_filter_pos2_perm1324_head_one (by omega : 1 ≤ m + 4),
            card_filter_pos2_head_last (m := m + 4) (fun σ hσ ↦
              (List.mem_singleton.mp hσ) ▸ headLastPerm_avoidsPattern_perm1324 _),
            hc_sub2, hmid]
        have h2sum := two_mul_sum_mid_1324 m
        have hmul : (m + 2) * (3 * m + 11) = 3 * m ^ 2 + 17 * m + 22 := by ring
        have hsq : 3 * (m + 6) ^ 2 + 22 = 3 * m ^ 2 + 36 * m + 130 := by ring
        omega

/-- For `3 ≤ n`, `|F_n^{(2)}(321, 1324)| = (3/2) n^2 - (15/2) n + 11` in `ℚ`. -/
theorem prop_321_1324_2 {n : ℕ} (hn : 3 ≤ n) :
    ((fishburnAvoidingPos2 n [perm1324]).card : ℚ) =
      (3 / 2 : ℚ) * (n : ℚ) ^ 2 - (15 / 2 : ℚ) * (n : ℚ) + 11 := by
  have hnat := prop_321_1324_2_nat hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hpar : (3 * (k + 3) ^ 2 + 22 - 15 * (k + 3)) % 2 = 0 := by
    have hsq : 3 * (k + 3) ^ 2 + 22 = 3 * k ^ 2 + 18 * k + 49 := by ring
    rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · have : 3 * (r + r) ^ 2 + 18 * (r + r) + 49 = 12 * r ^ 2 + 36 * r + 49 := by ring
      omega
    · have : 3 * (2 * r + 1) ^ 2 + 18 * (2 * r + 1) + 49 = 12 * r ^ 2 + 48 * r + 70 := by ring
      omega
  have hle : 15 * (k + 3) ≤ 3 * (k + 3) ^ 2 + 22 := by nlinarith
  have hnat_add : 2 * (fishburnAvoidingPos2 (k + 3) [perm1324]).card + 15 * (k + 3) =
      3 * (k + 3) ^ 2 + 22 := by omega
  have hq : ((2 * (fishburnAvoidingPos2 (k + 3) [perm1324]).card +
      15 * (k + 3) : ℕ) : ℚ) = ((3 * (k + 3) ^ 2 + 22 : ℕ) : ℚ) := by exact_mod_cast hnat_add
  push_cast at hq ⊢; linarith

/-- For `3 ≤ n`, `|F_n(321, 1324)| = (3/2) n^2 - (13/2) n + 10` in `ℚ`. -/
theorem thm_1324 {n : ℕ} (hn : 3 ≤ n) :
    ((fishburnAvoiding n [PatternPerm.perm321, perm1324]).card : ℚ) =
      (3 / 2 : ℚ) * (n : ℚ) ^ 2 - (13 / 2 : ℚ) * (n : ℚ) + 10 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hsplit : (fishburnAvoiding (m + 3) [PatternPerm.perm321, perm1324]).card =
      (m + 2) + (fishburnAvoidingPos2 (m + 3) [perm1324]).card := by
    rw [card_fishburnAvoiding_perm321_eq_add (by omega) [perm1324],
      show m + 3 = (m + 2) + 1 from rfl, perm1324_eq_directSum,
      card_fishburnAvoidingPos1_succ_directSum_one (m + 2) PatternPerm.perm213,
      lem_321_213 (by omega : 1 ≤ m + 2), ← perm1324_eq_directSum]
  have hpos2 := prop_321_1324_2 (by omega : 3 ≤ m + 3)
  have hcast : ((fishburnAvoiding (m + 3) [PatternPerm.perm321, perm1324]).card : ℚ) =
      ((m + 2 : ℕ) : ℚ) + ((fishburnAvoidingPos2 (m + 3) [perm1324]).card : ℚ) := by
    exact_mod_cast hsplit
  rw [hcast, hpos2]; push_cast; ring

/-- For `3 ≤ n`, `|F_n(321, 1324)| = (3 * n ^ 2 + 20 - 13 * n) / 2`. -/
theorem thm_1324_nat {n : ℕ} (hn : 3 ≤ n) :
    (fishburnAvoiding n [PatternPerm.perm321, perm1324]).card =
      (3 * n ^ 2 + 20 - 13 * n) / 2 := by
  have hq := thm_1324 hn
  have hle : 13 * n ≤ 3 * n ^ 2 + 20 := by nlinarith
  have h2q : ((2 * (fishburnAvoiding n [PatternPerm.perm321, perm1324]).card +
      13 * n : ℕ) : ℚ) = ((3 * n ^ 2 + 20 : ℕ) : ℚ) := by push_cast; linarith
  have h2n : 2 * (fishburnAvoiding n [PatternPerm.perm321, perm1324]).card + 13 * n =
      3 * n ^ 2 + 20 := by exact_mod_cast h2q
  omega

end MainTheorems1324

section ConcreteWitnesses1324

/-- Concrete evaluation witnesses on `Fin 4` and `Fin 5` for Subsection 2.3. -/
theorem sizeFour_single_1324_witnesses :
    (fishburnAvoidingPos2 4 [perm1324]).card = 5 ∧
      (fishburnAvoiding 4 [PatternPerm.perm321, perm1324]).card = 8 ∧
      (fishburnAvoidingPos2 5 [perm1324]).card = 11 ∧
      (fishburnAvoiding 5 [PatternPerm.perm321, perm1324]).card = 15 := by
  decide

end ConcreteWitnesses1324

end Papers.arxiv_2302_13767
