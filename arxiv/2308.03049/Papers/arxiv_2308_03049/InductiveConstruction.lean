module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alon Agin, "Constructing Displacement
   Vectors", arXiv:2308.03049, https://arxiv.org/abs/2308.03049, DOI:
   https://doi.org/10.2140/cnt.2024.13.239. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.SetTheory.Cardinal.Continuum
public import Papers.arxiv_2308_03049.StepExtension

/-!
# Inductive Construction of Displacement Vector Sequences (Theorem 2)

Formalizes the inductive tree construction of continuum many sequences of integer approximation
vectors $\vec{w}_n = (q_n, \vec{p}_n) \in \mathbb{N} \times \mathbb{Z}^2$ realizing prescribed
open length intervals $I_n \subset [0, M_{\|\cdot\|}]$, direction cones $\Omega(\theta, \delta)$
with alternating opposite quadrants, and recurrence-admissible residue sequences $z_n \bmod m$
whenever $\|\cdot\|$ admits a best ellipsoid norm with first weight $a = 1$.

## Main declarations

- **Inductive tree and Cauchy margin control**: `exists_tree_theorem_two_strong`.
- **Main inductive theorem (`Theorem 2`)**: `theorem_two`.
- **Concrete witness**: `theorem_two_concrete_witness`.

## Source correspondence

- `main.tex`, lines 384–440: Theorem 2 (`theorem_two`).
- `main.tex`, lines 498–546, 1277–1542: base triple, inductive step
  for `(2.1)`–`(2.7)` and $\mathbb{Z}^3$-basis invariance (`exists_tree_theorem_two_strong`).

-/

@[expose] public section

open Filter Matrix Metric Set Topology
open scoped Cardinal

namespace Papers.arxiv_2308_03049

/-! ### Inductive Binary Tree and Main Continuum Existence -/

section TheoremTwoTree

private noncomputable def stepChoicePair {N : Seminorm ℝ (Fin 2 → ℝ)} {c D : ℝ}
    (hBest : IsBestEllipsoid N 1 c D) (θ : ℝ) {δ : ℝ} (I : ℕ → Set ℝ)
    (hI_open : ∀ n : ℕ, ∃ a b : ℝ, a < b ∧ I n = Set.Ioo a b)
    (hI_sub : ∀ n : ℕ, I n ⊆ Set.Icc 0 (bestEllipsoidVal N))
    {m : ℕ} (hm : 0 < m) {z : ℕ → ℕ} (hz_rec : IsCongrRecurrence m z)
    (n : ℕ) (hn : 1 ≤ n) (w : ℕ → Fin 3 → ℤ)
    (hw : StepProps N θ δ I m z (n - 1) w) :
    {p : (Fin 3 → ℤ) × (Fin 3 → ℤ) //
      p.1 0 < p.2 0 ∧
      StepProps N θ δ I m z n (Function.update w (n + 2) p.1) ∧
      StepProps N θ δ I m z n (Function.update w (n + 2) p.2)} := by
  classical
  have hex := exists_two_ext_stepProps hBest θ I hI_open hI_sub hm hz_rec hn hw
  exact ⟨(Classical.choose hex, Classical.choose (Classical.choose_spec hex)),
    Classical.choose_spec (Classical.choose_spec hex)⟩

private noncomputable def treeStage {N : Seminorm ℝ (Fin 2 → ℝ)} {c D : ℝ}
    (hBest : IsBestEllipsoid N 1 c D) (θ : ℝ) {δ : ℝ} (hδ : 0 < δ) (I : ℕ → Set ℝ)
    (hI_open : ∀ n : ℕ, ∃ a b : ℝ, a < b ∧ I n = Set.Ioo a b)
    (hI_sub : ∀ n : ℕ, I n ⊆ Set.Icc 0 (bestEllipsoidVal N))
    {m : ℕ} (hm : 0 < m) {z : ℕ → ℕ} (hz_rec : IsCongrRecurrence m z)
    (b : ℕ → Bool) :
    ∀ n : ℕ, {w : ℕ → Fin 3 → ℤ // StepProps N θ δ I m z n w}
  | 0 => by
      classical
      have hex := exists_base_stepProps N θ hδ I m z
      exact ⟨Classical.choose hex, Classical.choose_spec hex⟩
  | n + 1 =>
      let prev := treeStage hBest θ hδ I hI_open hI_sub hm hz_rec b n
      let pair := stepChoicePair hBest θ I hI_open hI_sub hm hz_rec (n + 1)
        (Nat.le_add_left 1 n) prev.1 prev.2
      if b n then
        ⟨Function.update prev.1 (n + 3) pair.1.2, pair.2.2.2⟩
      else
        ⟨Function.update prev.1 (n + 3) pair.1.1, pair.2.2.1⟩

private lemma treeStage_succ_apply_le {N : Seminorm ℝ (Fin 2 → ℝ)} {c D : ℝ}
    (hBest : IsBestEllipsoid N 1 c D) (θ : ℝ) {δ : ℝ} (hδ : 0 < δ) (I : ℕ → Set ℝ)
    (hI_open : ∀ n : ℕ, ∃ a b : ℝ, a < b ∧ I n = Set.Ioo a b)
    (hI_sub : ∀ n : ℕ, I n ⊆ Set.Icc 0 (bestEllipsoidVal N))
    {m : ℕ} (hm : 0 < m) {z : ℕ → ℕ} (hz_rec : IsCongrRecurrence m z)
    (b : ℕ → Bool) (n k : ℕ) (hk : k ≤ n + 2) :
    (treeStage hBest θ hδ I hI_open hI_sub hm hz_rec b (n + 1)).1 k =
      (treeStage hBest θ hδ I hI_open hI_sub hm hz_rec b n).1 k := by
  dsimp only [treeStage]
  split_ifs <;> exact Function.update_of_ne (by omega) _ _

private lemma treeStage_le_eq {N : Seminorm ℝ (Fin 2 → ℝ)} {c D : ℝ}
    (hBest : IsBestEllipsoid N 1 c D) (θ : ℝ) {δ : ℝ} (hδ : 0 < δ) (I : ℕ → Set ℝ)
    (hI_open : ∀ n : ℕ, ∃ a b : ℝ, a < b ∧ I n = Set.Ioo a b)
    (hI_sub : ∀ n : ℕ, I n ⊆ Set.Icc 0 (bestEllipsoidVal N))
    {m : ℕ} (hm : 0 < m) {z : ℕ → ℕ} (hz_rec : IsCongrRecurrence m z)
    (b : ℕ → Bool) {s n k : ℕ} (hsn : s ≤ n) (hk : k ≤ s + 2) :
    (treeStage hBest θ hδ I hI_open hI_sub hm hz_rec b n).1 k =
      (treeStage hBest θ hδ I hI_open hI_sub hm hz_rec b s).1 k := by
  induction n with
  | zero =>
    obtain rfl : s = 0 := by omega
    rfl
  | succ n' ih =>
    rcases eq_or_lt_of_le hsn with rfl | hlt
    · rfl
    · have hle : s ≤ n' := Nat.lt_succ_iff.mp hlt
      rw [treeStage_succ_apply_le _ _ _ _ _ _ _ _ _ _ _ (hk.trans (by omega)), ih hle]

private lemma treeStage_congr {N : Seminorm ℝ (Fin 2 → ℝ)} {c D : ℝ}
    (hBest : IsBestEllipsoid N 1 c D) (θ : ℝ) {δ : ℝ} (hδ : 0 < δ) (I : ℕ → Set ℝ)
    (hI_open : ∀ n : ℕ, ∃ a b : ℝ, a < b ∧ I n = Set.Ioo a b)
    (hI_sub : ∀ n : ℕ, I n ⊆ Set.Icc 0 (bestEllipsoidVal N))
    {m : ℕ} (hm : 0 < m) {z : ℕ → ℕ} (hz_rec : IsCongrRecurrence m z)
    {b₁ b₂ : ℕ → Bool} (n : ℕ) (hagree : ∀ k : ℕ, k < n → b₁ k = b₂ k) :
    treeStage hBest θ hδ I hI_open hI_sub hm hz_rec b₁ n =
      treeStage hBest θ hδ I hI_open hI_sub hm hz_rec b₂ n := by
  induction n with
  | zero => rfl
  | succ n' ih =>
    have hst := ih fun k hk ↦ hagree k (hk.trans (Nat.lt_succ_self n'))
    have hbit : b₁ n' = b₂ n' := hagree n' (Nat.lt_succ_self n')
    let stepFn : {w // StepProps N θ δ I m z n' w} → Bool →
        {w // StepProps N θ δ I m z (n' + 1) w} := fun prev bit ↦
      let pair := stepChoicePair hBest θ I hI_open hI_sub hm hz_rec (n' + 1)
        (Nat.le_add_left 1 n') prev.1 prev.2
      if bit then ⟨Function.update prev.1 (n' + 3) pair.1.2, pair.2.2.2⟩
      else ⟨Function.update prev.1 (n' + 3) pair.1.1, pair.2.2.1⟩
    change stepFn (treeStage hBest θ hδ I hI_open hI_sub hm hz_rec b₁ n') (b₁ n') =
      stepFn (treeStage hBest θ hδ I hI_open hI_sub hm hz_rec b₂ n') (b₂ n')
    rw [hst, hbit]

/-- Constructs an injective binary-tree family `(q b, p b)` (`b : ℕ → Bool`) for a definite
seminorm `N` with best ellipsoid `(1, c, D)`, cone `interior (coneRegion θ δ)` (`0 < δ`), nonempty
open intervals `I n ⊆ [0, M_N]`, modulus `m > 0`, and congruence-admissible target sequence `z`,
such that each `(q b, p b)` satisfies `IsTheoremTwoSeq`, coordinate nonvanishing of every
`stepDisp`, and geometric Cauchy margins
`|stepDisp k j i - stepDisp (k - 1) j i| ≤ 2 ^ (-(k - j + 1)) * |stepDisp j j i|`. -/
theorem exists_tree_theorem_two_strong {N : Seminorm ℝ (Fin 2 → ℝ)} {c D : ℝ}
    (hBest : IsBestEllipsoid N 1 c D) (θ : ℝ) {δ : ℝ} (hδ : 0 < δ) (I : ℕ → Set ℝ)
    (hI_open : ∀ n : ℕ, ∃ a b : ℝ, a < b ∧ I n = Set.Ioo a b)
    (hI_sub : ∀ n : ℕ, I n ⊆ Set.Icc 0 (bestEllipsoidVal N))
    {m : ℕ} (hm : 0 < m) (z : ℕ → ℕ) (hz_rec : IsCongrRecurrence m z) :
    ∃ (q : (ℕ → Bool) → ℕ → ℕ) (p : (ℕ → Bool) → ℕ → Fin 2 → ℤ),
      Function.Injective q ∧
      ∀ b : ℕ → Bool,
        IsTheoremTwoSeq N θ δ I m z (q b) (p b) ∧
        (∀ n j : ℕ, 1 ≤ j → j ≤ n →
          stepDisp (q b) (p b) n j 0 ≠ 0 ∧ stepDisp (q b) (p b) n j 1 ≠ 0) ∧
        (∀ k j : ℕ, 1 ≤ j → j < k → ∀ i : Fin 2,
          |stepDisp (q b) (p b) k j i - stepDisp (q b) (p b) (k - 1) j i| ≤
            (1 / (2 : ℝ) ^ (k - j + 1)) * |stepDisp (q b) (p b) j j i|) := by
  classical
  let f := treeStage hBest θ hδ I hI_open hI_sub hm hz_rec
  let q : (ℕ → Bool) → ℕ → ℕ := fun b k ↦ stepSeqQ (f b k).1 k
  let p : (ℕ → Bool) → ℕ → Fin 2 → ℤ := fun b k ↦ stepSeqP (f b k).1 k
  have hq_stage (b : ℕ → Bool) {s n : ℕ} (hsn : s ≤ n) :
      q b s = stepSeqQ (f b n).1 s := by
    simp only [q, stepSeqQ_apply]
    rw [treeStage_le_eq hBest θ hδ I hI_open hI_sub hm hz_rec b hsn le_rfl]
  have hp_stage (b : ℕ → Bool) {s n : ℕ} (hsn : s ≤ n) :
      p b s = stepSeqP (f b n).1 s := by
    simp only [p, stepSeqP_apply]
    rw [treeStage_le_eq hBest θ hδ I hI_open hI_sub hm hz_rec b hsn le_rfl]
  have hv_stage (b : ℕ → Bool) {k n : ℕ} (hkn : k ≤ n) :
      approxVec (q b) (p b) k = approxVec (stepSeqQ (f b n).1) (stepSeqP (f b n).1) k := by
    simp [approxVec_def, hq_stage b hkn, hp_stage b hkn]
  have hd_stage (b : ℕ → Bool) {k j n : ℕ} (hkn : k ≤ n) (hj : j ≤ k + 1) :
      stepDisp (q b) (p b) k j = stepDisp (stepSeqQ (f b n).1) (stepSeqP (f b n).1) k j := by
    simp [stepDisp_def, hv_stage b hkn, hq_stage b (by omega : j - 1 ≤ n),
      hp_stage b (by omega : j - 1 ≤ n)]
  have hr_stage (b : ℕ → Bool) {k j n : ℕ} (hkn : k ≤ n) (hj : j ≤ k + 1) :
      stepRadius N (q b) (p b) k j =
        stepRadius N (stepSeqQ (f b n).1) (stepSeqP (f b n).1) k j := by
    simp [stepRadius_def, hd_stage b hkn hj]
  have hc_stage (b : ℕ → Bool) {k j n : ℕ} (hkn : k ≤ n) (hjk : j ≤ k) :
      stepCylinder N (q b) (p b) k j =
        stepCylinder N (stepSeqQ (f b n).1) (stepSeqP (f b n).1) k j := by
    simp only [stepCylinder_def, TauCeti.bestApproxCylinder_def, hv_stage b hkn,
      hq_stage b (hjk.trans hkn), hq_stage b (by omega : j - 1 ≤ n),
      hp_stage b (by omega : j - 1 ≤ n)]
  have hw_stage (b : ℕ → Bool) {k n : ℕ} (hkn : k ≤ n) :
      approxLatVec (q b k) (p b k) = (f b n).1 (k + 2) := by
    rw [hq_stage b hkn, hp_stage b hkn]
    exact approxLatVec_stepSeq ((f b n).2.fst_pos k hkn).le
  refine ⟨q, p, ?_, fun b ↦ ?_⟩
  · intro b₁ b₂ hq
    by_contra hne
    have hex : ∃ k : ℕ, b₁ k ≠ b₂ k := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    let n₀ : ℕ := Nat.find hex
    have hagree : ∀ k : ℕ, k < n₀ → b₁ k = b₂ k := fun k hk ↦ by
      by_contra hbk
      exact Nat.find_min hex hk hbk
    have hbit : b₁ n₀ ≠ b₂ n₀ := Nat.find_spec hex
    have hprev : f b₁ n₀ = f b₂ n₀ :=
      treeStage_congr hBest θ hδ I hI_open hI_sub hm hz_rec n₀ hagree
    let valOf : {w // StepProps N θ δ I m z n₀ w} → Bool → Fin 3 → ℤ := fun s bit ↦
      let pair := stepChoicePair hBest θ I hI_open hI_sub hm hz_rec (n₀ + 1)
        (Nat.le_add_left 1 n₀) s.1 s.2
      if bit then pair.1.2 else pair.1.1
    have h_eq (b : ℕ → Bool) : (f b (n₀ + 1)).1 (n₀ + 3) = valOf (f b n₀) (b n₀) := by
      change (treeStage hBest θ hδ I hI_open hI_sub hm hz_rec b (n₀ + 1)).1 (n₀ + 3) = _
      dsimp only [treeStage, valOf]
      split_ifs <;> simp [f, Function.update_self]
    let pair := stepChoicePair hBest θ I hI_open hI_sub hm hz_rec (n₀ + 1)
      (Nat.le_add_left 1 n₀) (f b₁ n₀).1 (f b₁ n₀).2
    have h1_eq : (f b₁ (n₀ + 1)).1 (n₀ + 3) = if b₁ n₀ then pair.1.2 else pair.1.1 := h_eq b₁
    have h2_eq : (f b₂ (n₀ + 1)).1 (n₀ + 3) = if b₂ n₀ then pair.1.2 else pair.1.1 := by
      rw [h_eq b₂, ← hprev]
    have hpos0 : 0 < pair.1.1 0 := by
      have hp := pair.2.2.1.fst_pos (n₀ + 1) le_rfl
      simpa [show n₀ + 1 + 2 = n₀ + 3 by omega, Function.update_self] using hp
    have hpos1 : 0 < pair.1.2 0 := hpos0.trans pair.2.1
    have hqeq := congrFun hq (n₀ + 1)
    dsimp only [q, stepSeqQ_apply] at hqeq
    rw [show n₀ + 1 + 2 = n₀ + 3 by omega, h1_eq, h2_eq] at hqeq
    cases hb₁ : b₁ n₀ <;> cases hb₂ : b₂ n₀
    · exact absurd (hb₁.trans hb₂.symm) hbit
    · have hqeq' : (pair.1.1 0).toNat = (pair.1.2 0).toNat := by simpa [hb₁, hb₂] using hqeq
      have hcast : ((pair.1.1 0).toNat : ℤ) = (pair.1.2 0).toNat := by exact_mod_cast hqeq'
      rw [Int.toNat_of_nonneg hpos0.le, Int.toNat_of_nonneg hpos1.le] at hcast
      omega
    · have hqeq' : (pair.1.2 0).toNat = (pair.1.1 0).toNat := by simpa [hb₁, hb₂] using hqeq
      have hcast : ((pair.1.2 0).toNat : ℤ) = (pair.1.1 0).toNat := by exact_mod_cast hqeq'
      rw [Int.toNat_of_nonneg hpos1.le, Int.toNat_of_nonneg hpos0.le] at hcast
      omega
    · exact absurd (hb₁.trans hb₂.symm) hbit
  · refine ⟨⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
    · intro n hn
      rw [hc_stage b le_rfl le_rfl, hw_stage b le_rfl,
        hw_stage b (k := n - 1) (n := n) (by omega), show n - 1 + 2 = n + 1 by omega]
      exact (f b n).2.cyl_self n hn le_rfl
    · intro n j hj1 hjn1
      rw [hc_stage b le_rfl (by omega), hw_stage b (k := j) (n := n) (by omega),
        hw_stage b (k := j - 1) (n := n) (by omega), show j - 1 + 2 = j + 1 by omega]
      rw [(f b n).2.cyl_prev n j hj1 (by omega) le_rfl]
      intro y hy
      rcases hy with ⟨z, hz, rfl⟩
      refine ⟨z, ?_, rfl⟩
      rcases hz with rfl | rfl | rfl <;> simp
    · intro n j hj1 hjn
      rw [hc_stage b le_rfl hjn]
      exact (f b n).2.cyl_disj n j hj1 hjn le_rfl
    · simp only [q, stepSeqQ_apply, (f b 0).2.w2_eq]; norm_num
    · intro n hn
      rw [hq_stage b (s := n) (n := n) le_rfl, hq_stage b (s := n - 1) (n := n) (by omega)]
      exact (f b n).2.growth n hn le_rfl
    · intro n j hj2 hjn
      rw [hr_stage b (k := n) (j := j) (n := n) le_rfl (by omega),
        hr_stage b (k := n) (j := j - 1) (n := n) le_rfl (by omega)]
      have hrad := (f b n).2.rad_dec n j (by omega) hjn le_rfl
      simp only [show j ≠ 1 by omega, ↓reduceIte] at hrad
      exact hrad
    · intro n j hj1 hjn
      rw [hq_stage b hjn, hr_stage b le_rfl (by omega)]
      exact (f b n).2.len_mem n j hj1 hjn le_rfl
    · intro n hn
      rw [hv_stage b le_rfl, hv_stage b (k := n - 1) (n := n) (by omega)]
      exact (f b n).2.cauchy n hn le_rfl
    · intro n j hj1 hjn
      rw [hd_stage b le_rfl (by omega)]
      exact ((f b n).2.disp_cone n j hj1 hjn le_rfl).1
    · intro n j hj1 hjn
      rw [hd_stage b (k := n) (j := j) (n := n) le_rfl (by omega),
        hd_stage b (k := n) (j := j + 1) (n := n) le_rfl (by omega)]
      exact (f b n).2.disp_opp n j hj1 hjn le_rfl
    · intro n hn
      have hmod := (f b n).2.congr n le_rfl
      have hq_eq : (q b n : ℤ) = (f b n).1 (n + 2) 0 := by
        simpa [q] using stepSeqQ_cast ((f b n).2.fst_pos n le_rfl).le
      rw [congrTargetExt_of_one_le z hn] at hmod
      exact Int.natCast_modEq_iff.mp (hq_eq ▸ hmod)
    · intro n hn2
      rw [hw_stage b (k := n - 2) (n := n) (by omega),
        hw_stage b (k := n - 1) (n := n) (by omega), hw_stage b le_rfl]
      rw [show n - 2 + 2 = n by omega, show n - 1 + 2 = n + 1 by omega]
      exact ((f b n).2.basis n le_rfl).swap_01.swap_12.swap_01
    · intro n j hj1 hjn
      rw [hd_stage b le_rfl (by omega)]
      exact (f b n).2.disp_cone n j hj1 hjn le_rfl |>.2
    · intro k j hj1 hjk i
      rw [hd_stage b (k := k) (j := j) (n := k) le_rfl (by omega),
        hd_stage b (k := k - 1) (j := j) (n := k) (by omega) (by omega),
        hd_stage b (k := j) (j := j) (n := k) (by omega) (Nat.le_succ j)]
      exact (f b k).2.disp_margin k j hj1 hjk le_rfl i

/-- Continuum realizability for `IsTheoremTwoSeq`: if `N` admits a best ellipsoid `(1, c, D)`,
then for every `θ : ℝ`, `δ > 0`, sequence of nonempty open intervals `I n ⊆ [0, M_N]`, modulus
`m > 0`, and congruence-admissible target sequence `z`, there exist continuum many sequences
`(q, p)` satisfying `IsTheoremTwoSeq N θ δ I m z q p`, and
`bestEllipsoidVal N = (4 * c / (4 * D ^ 2 - 1)) ^ (1 / 4 : ℝ) > 0`. -/
theorem theorem_two {N : Seminorm ℝ (Fin 2 → ℝ)} {c D : ℝ}
    (hBest : IsBestEllipsoid N 1 c D) (θ : ℝ) {δ : ℝ} (hδ : 0 < δ) (I : ℕ → Set ℝ)
    (hI_open : ∀ n : ℕ, ∃ a b : ℝ, a < b ∧ I n = Set.Ioo a b)
    (hI_sub : ∀ n : ℕ, I n ⊆ Set.Icc 0 (bestEllipsoidVal N))
    {m : ℕ} (hm : 0 < m) (z : ℕ → ℕ) (hz_rec : IsCongrRecurrence m z) :
    #({qp : (ℕ → ℕ) × (ℕ → Fin 2 → ℤ) | IsTheoremTwoSeq N θ δ I m z qp.1 qp.2}) = 𝔠 ∧
      bestEllipsoidVal N = (4 * c / (4 * D ^ 2 - 1)) ^ (1 / 4 : ℝ) ∧
      0 < bestEllipsoidVal N := by
  obtain ⟨q, p, hq_inj, hprops⟩ :=
    exists_tree_theorem_two_strong hBest θ hδ I hI_open hI_sub hm z hz_rec
  let S : Set ((ℕ → ℕ) × (ℕ → Fin 2 → ℤ)) :=
    {qp | IsTheoremTwoSeq N θ δ I m z qp.1 qp.2}
  have hcard : #S = 𝔠 := by
    refine le_antisymm ?_ ?_
    · have hsub : #S ≤ #((ℕ → ℕ) × (ℕ → Fin 2 → ℤ)) := Cardinal.mk_set_le S
      have hprod : #((ℕ → ℕ) × (ℕ → Fin 2 → ℤ)) ≤ 𝔠 := by
        have h1 : #(ℕ → ℕ) = 𝔠 := by simp
        have h2 : #(ℕ → Fin 2 → ℤ) = 𝔠 := by
          have hfin : #(Fin 2 → ℤ) = ℵ₀ := by simp
          simp only [Cardinal.mk_pi, Cardinal.prod_const, Cardinal.lift_id, Cardinal.mk_nat, hfin,
            Cardinal.aleph0_power_aleph0]
        simp only [Cardinal.mk_prod, Cardinal.lift_id, h1, h2, Cardinal.continuum_mul_self, le_rfl]
      exact hsub.trans hprod
    · let g : (ℕ → Bool) → S := fun b ↦ ⟨(q b, p b), (hprops b).1⟩
      have hg_inj : Function.Injective g := fun b₁ b₂ h ↦
        hq_inj (congrArg (fun x : S ↦ x.1.1) h)
      have hbool : #(ℕ → Bool) = 𝔠 := by simp
      exact hbool ▸ Cardinal.mk_le_of_injective hg_inj
  refine ⟨hcard, ?_, bestEllipsoidVal_pos hBest.isDefinite⟩
  rw [hBest.bestEllipsoidVal_eq, ellipsoidBoundConstant_def, mul_one]

/-- Concrete intended-domain witness for `theorem_two`: for the `l¹` taxicab norm
`lpSeminorm 2 1 le_rfl` (which has best ellipsoid `(1, 1, √2)` with `D > 1`), target interval
`(1 / 4, bestEllipsoidVal N)`, cone `Ω(π / 4, π / 8)`, and residue sequence `1 mod 3`,
continuum many `IsTheoremTwoSeq` sequences exist and `bestEllipsoidVal N = √2 * 7 ^ (-1 / 4)`. -/
theorem theorem_two_concrete_witness :
    let N := lpSeminorm 2 1 le_rfl
    let I : ℕ → Set ℝ := fun _ ↦ Set.Ioo (1 / 4) (bestEllipsoidVal N)
    #({qp : (ℕ → ℕ) × (ℕ → Fin 2 → ℤ) |
      IsTheoremTwoSeq N (Real.pi / 4) (Real.pi / 8) I 3 (fun _ ↦ 1) qp.1 qp.2}) = 𝔠 ∧
      bestEllipsoidVal N = Real.sqrt 2 * (7 : ℝ) ^ (-(1 / 4 : ℝ)) := by
  intro N I
  obtain ⟨_, hBest, hval, _⟩ := lpSeminorm_one_witness
  have hlt : (1 / 4 : ℝ) < bestEllipsoidVal N := by
    have hpow : ((1 / 4 : ℝ) ^ 4) < (Real.sqrt 2 * (7 : ℝ) ^ (-(1 / 4 : ℝ))) ^ 4 := by
      have h7 : ((7 : ℝ) ^ (-(1 / 4 : ℝ))) ^ 4 = (7 : ℝ)⁻¹ := by
        rw [← Real.rpow_natCast ((7 : ℝ) ^ _) 4, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [mul_pow, show (Real.sqrt 2) ^ 4 = 4 by
        rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (by norm_num)]; norm_num, h7]
      norm_num
    rw [hval]
    exact (pow_lt_pow_iff_left₀ (by norm_num) (by positivity) (by norm_num : 4 ≠ 0)).mp hpow
  refine ⟨(theorem_two hBest (Real.pi / 4) (by positivity) I (fun _ ↦ ⟨1 / 4, bestEllipsoidVal N,
      hlt, rfl⟩) (fun _ _ hx ↦ ⟨(by linarith : (0 : ℝ) ≤ 1 / 4).trans hx.1.le, hx.2.le⟩)
      (by norm_num) (fun _ ↦ 1) stepCylinder_concrete_witness.1).1, hval⟩

end TheoremTwoTree

end Papers.arxiv_2308_03049
