module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Giannelli, Giada Volpato, "Sylow
   branching coefficients and hook partitions", arXiv:2301.07580v1,
   https://arxiv.org/abs/2301.07580. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_07580.LinearBranching
public import Papers.arxiv_2301_07580.SylowDegrees

import TauCeti.Data.ZMod.FinEquiv
import TauCeti.RepresentationTheory.CharacterTable.Determined
import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes
import TauCeti.RepresentationTheory.Symmetric.Specht.SignTranspose

/-!
# Degree-Two Branching Counts and Small-Power Examples

This module formalizes in Lean under standard Lean axioms the degree-$2$ branching count formula
and small-power examples from Section 5 of Eugenio Giannelli and Giada Volpato,
*Sylow branching coefficients and hook partitions* (`arXiv:2301.07580v1`):

1. **Degree-$1$ hook-degree set and Lemma 5.4 (`lem: a_n^x`, `main.tex:428–470`)**:
   `hookDegreeSet_zero` ($\mathcal{H}_n^0 = \bar{\mathcal{B}}_n(n)$ for $n \ge 1$),
   `degTwoConstituentCount` ($a_n^x$), `degTwoConstituentCount_eq_min`
   ($a_n^x = \min(x, 2^n - 1 - x)$ for $n \ge 2$ and $x < 2^n$), and the immediate deduction
   `hookDegreeSet_twoPow_one` ($\mathcal{H}_{2^n}^1 = \bar{\mathcal{B}}_{2^n}(2^n - 1)$).
2. **Example 5.1 (`ex: n=1,2,3`, `main.tex:372–386`)**: complete computations for $n = 2, 4, 8$,
   including $\mathrm{cd}(P_4) = \{1, 2\}$, $\mathcal{H}_4^0 = \bar{\mathcal{B}}_4(4)$,
   $\mathcal{H}_4^1 = \bar{\mathcal{B}}_4(3)$, explicit character equations
   $\chi^{(4)}\downarrow_{P_4} = \mathcal{X}(0, 0)$ and
   $\chi^{(3, 1)}\downarrow_{P_4} = \mathcal{X}(0, 1) + \varphi$, $\mathrm{cd}(P_8) = \{1, 2, 4\}$,
   $\mathcal{H}_8^0 = \bar{\mathcal{B}}_8(8)$, $\mathcal{H}_8^1 = \mathcal{H}_8^2 =
   \bar{\mathcal{B}}_8(7)$, exact constituent counts $(1, 2, 3)$ for
   $\chi^{(6, 1^2)}\downarrow_{P_8}$ and $(1, 3, 5)$ for $\chi^{(5, 1^3)}\downarrow_{P_8}$,
   and inclusion of the unique degree-$4$ constituent of $\chi^{(7, 1)}\downarrow_{P_8}$
   among the three degree-$4$ constituents of $\chi^{(6, 1^2)}\downarrow_{P_8}$.

## Source correspondence & errata

Source: `main.tex` (`arXiv:2301.07580v1`), Section 5, lines 372–386
and 428–470. No source discrepancies affect the statements proved here.
-/

@[expose] public section

open CategoryTheory Finset
open TauCeti (spechtModuleℂ littlewoodRichardsonCoeff irreducibleCharacters irreducibleConstituents)
open Nat.Partition (hookPartition)
open scoped BigOperators

namespace Papers.arxiv_2301_07580

/-! ### Helper Lemmas -/

private theorem two_pow_succ_eq_add' (n : ℕ) : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by
  rw [pow_succ, mul_two]

private theorem equivCast_hookPartition' {m n x : ℕ} (h : m = n) :
    Equiv.cast (congrArg Nat.Partition h) (hookPartition m x) = hookPartition n x := by
  subst h; rfl

/-- The conjugate of the hook partition `(n - x, 1^x)` is `(x + 1, 1^(n - 1 - x))`. -/
theorem hookPartition_conjugate {n x : ℕ} (hx : x < n) :
    (hookPartition n x).conjugate = hookPartition n (n - 1 - x) := by
  have h := (isHookPartition_conjugate_iff.mpr (isHookPartition_hookPartition hx)).eq_hookPartition
    (by omega)
  rwa [YoungDiagram.ofPartition_conjugate, YoungDiagram.colLen_transpose,
    Nat.Partition.rowLen_ofPartition_hookPartition_zero hx,
    show n - x - 1 = n - 1 - x by omega] at h

private theorem mem_sylowConstituents_twoPow_iff {n k : ℕ} [hP : Fintype (sylowTwoPowSubgroup n)]
    {lam : (2 ^ n).Partition} {φ : sylowTwoPowSubgroup n → ℂ} :
    φ ∈ sylowConstituentsOfTwoPowDeg (sylowTwoPow n) lam k ↔
      φ ∈ irreducibleConstituents ℂ
        ((sylowTwoPowSubgroup n).resFDRep (spechtModuleℂ lam)).character ∧ φ 1 = (2 ^ k : ℂ) := by
  cases Subsingleton.elim (Fintype.ofFinite (sylowTwoPow n).toSubgroup) hP; rfl

private theorem eq_of_two_pow_cast_eq {a b : ℕ} (h : (2 ^ a : ℂ) = (2 ^ b : ℂ)) : a = b :=
  Nat.pow_right_injective (by decide : 2 ≤ 2) (Nat.cast_injective (R := ℂ) (by simpa using h))

/-- Extracting a character of `sylowTwoPowGroup n` witnessing membership in
`hookDegreeSet (sylowTwoPow n) k`. -/
theorem mem_hookDegreeSet_sylowTwoPow_exists {n k : ℕ}
    [Fintype (sylowTwoPowSubgroup n)] {lam : (2 ^ n).Partition}
    (h : lam ∈ hookDegreeSet (sylowTwoPow n) k) :
    ∃ ψ : sylowTwoPowGroup n → ℂ,
      (ψ ∘ (sylowTwoPowMulEquiv n).symm) ∈ irreducibleConstituents ℂ
        ((sylowTwoPowSubgroup n).resFDRep (spechtModuleℂ lam)).character ∧
      ψ 1 = (2 ^ k : ℂ) := by
  obtain ⟨_, ψsub, hc, hd⟩ := mem_hookDegreeSet_sylowTwoPow_iff.mp h
  refine ⟨ψsub ∘ sylowTwoPowMulEquiv n, ?_, by simpa using hd⟩
  rwa [show (ψsub ∘ sylowTwoPowMulEquiv n) ∘ (sylowTwoPowMulEquiv n).symm = ψsub from
    funext fun y ↦ congrArg ψsub ((sylowTwoPowMulEquiv n).apply_symm_apply y)]

/-- Degree evaluation for an induced character of `sylowTwoPowGroup (n + 1)`. -/
theorem wreathIndChar_twoPow_apply_one {n : ℕ} {f : sylowTwoPowGroup (n + 1) → ℂ}
    {φ₁ φ₂ : sylowTwoPowGroup n → ℂ} (h : f = wreathIndChar (G := sylowTwoPowGroup n) φ₁ φ₂) :
    f 1 = 2 * φ₁ 1 * φ₂ 1 :=
  (congrFun h (1 : sylowTwoPowGroup (n + 1))).trans
    (wreathIndChar_one (G := sylowTwoPowGroup n) _ _)

/-- Degree evaluation for an extended character of `sylowTwoPowGroup (n + 1)`. -/
theorem wreathExtendChar_twoPow_apply_one {n : ℕ} {f : sylowTwoPowGroup (n + 1) → ℂ}
    {φ : sylowTwoPowGroup n → ℂ} {α : Multiplicative (ZMod 2) → ℂ}
    (hα : α ∈ irreducibleCharacters ℂ (Multiplicative (ZMod 2)))
    (h : f = wreathExtendChar (G := sylowTwoPowGroup n) (H := Multiplicative (ZMod 2)) (X := ZMod 2)
      φ α) : f 1 = φ 1 ^ 2 :=
  (congrFun h (1 : sylowTwoPowGroup (n + 1))).trans
    (wreathExtendChar_one_zmodTwo (G := sylowTwoPowGroup n) φ hα)

private theorem character_res_hookPartition_zero {n : ℕ} (hn : 1 ≤ n)
    (K : Subgroup (Equiv.Perm (Fin n))) :
    (K.resFDRep (spechtModuleℂ (hookPartition n 0))).character = 1 := funext fun x ↦ by
  change (spechtModuleℂ (hookPartition n 0)).character (x : Equiv.Perm (Fin n)) = 1
  rw [Nat.Partition.hookPartition_zero hn, TauCeti.character_spechtModuleℂ_intCast,
    TauCeti.spechtChar_indiscrete, Int.cast_one]

private theorem hookPartition_zero_notMem_hookDegreeSet_of_pos {n k : ℕ} (hn : 1 ≤ n)
    (hk : 1 ≤ k) (P : Sylow 2 (Equiv.Perm (Fin n))) :
    hookPartition n 0 ∉ hookDegreeSet P k := by
  let _ : Fintype P.toSubgroup := Fintype.ofFinite P.toSubgroup
  intro hmem
  obtain ⟨_, φ, hφ, hdeg⟩ := (mem_hookDegreeSet_iff P).mp hmem
  rw [character_res_hookPartition_zero hn P.toSubgroup,
    TauCeti.irreducibleConstituents_eq_singleton_of_mem (one_mem_linearCharacters _).1,
    Set.mem_singleton_iff] at hφ
  rw [hφ, Pi.one_apply] at hdeg
  have hpow : 2 ^ k = 1 := Nat.cast_injective (R := ℂ) (by simpa using hdeg.symm)
  have h2le : 2 ≤ 2 ^ k := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hk)
  omega

/-- For any positive degree exponent $k \ge 1$, the trivial and sign partitions cannot lie in
$\mathcal{H}_n^k$, so $\mathcal{H}_n^k \subseteq \bar{\mathcal{B}}_n(n - 1)$. -/
theorem hookDegreeSet_subset_hookBox_sub_one {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (P : Sylow 2 (Equiv.Perm (Fin n))) :
    hookDegreeSet P k ⊆ hookBox n (n - 1) := by
  intro lam hlam
  obtain ⟨x, hx, rfl⟩ := (mem_hookPartitions_iff_exists_hookPartition hn).mp hlam.1
  have hx0 : x ≠ 0 := by
    rintro rfl; exact hookPartition_zero_notMem_hookDegreeSet_of_pos hn hk P hlam
  have hxn : x ≠ n - 1 := by
    rintro rfl
    have hconj := (conj_mem_hookDegreeSet_iff P k).mpr hlam
    rw [hookPartition_conjugate hx, show n - 1 - (n - 1) = 0 by omega] at hconj
    exact hookPartition_zero_notMem_hookDegreeSet_of_pos hn hk P hconj
  exact (hookPartition_mem_hookBox_iff hx).mpr ⟨by omega, by omega⟩

private theorem wreathLinearCharGroup_zero_seq' :
    ∀ (n : ℕ), wreathLinearCharGroup n (fun _ ↦ 0) = 1
  | 0 => rfl
  | n + 1 => by
      funext (w : TauCeti.PermutationWreathProduct (sylowTwoPowGroup n)
        (Multiplicative (ZMod 2)) (ZMod 2))
      change wreathExtendChar (G := sylowTwoPowGroup n) (H := Multiplicative (ZMod 2))
        (X := ZMod 2) (wreathLinearCharGroup n (fun _ ↦ 0)) (phiTwo 0) w = 1
      rw [wreathLinearCharGroup_zero_seq' n, phiTwo_zero, wreathExtendChar_apply,
        Pi.one_apply, mul_one]
      have h1 : (1 : sylowTwoPowGroup n → ℂ) =
          (FDRep.ofLinearCharacter (1 : sylowTwoPowGroup n →* ℂˣ)).character :=
        funext fun _ ↦ by simp [FDRep.char_ofLinearCharacter]
      rw [h1, ← character_wreathTensorExt, character_wreathTensorExt_ofLinearCharacter]; simp

private theorem eq_of_comp_sylowTwoPowMulEquiv_symm {n : ℕ} {f g : sylowTwoPowGroup n → ℂ}
    (h : f ∘ (sylowTwoPowMulEquiv n).symm = g ∘ (sylowTwoPowMulEquiv n).symm) : f = g :=
  funext fun w ↦ by
    have hv := congrFun h (sylowTwoPowMulEquiv n w)
    simp only [Function.comp_apply, MulEquiv.symm_apply_apply] at hv
    exact hv

private theorem exists_hookLinear_of_linear_sylowTwoPowGroup {n : ℕ} {ψ : sylowTwoPowGroup n → ℂ}
    (hψ : ψ ∈ irreducibleCharacters ℂ (sylowTwoPowGroup n)) (h1 : ψ 1 = 1) :
    ∃ a < 2 ^ n, ψ = wreathLinearCharGroup n (hookLinearSeq n a) := by
  have hlin : (ψ ∘ (sylowTwoPowMulEquiv n).symm) ∈ linearCharacters (sylowTwoPowSubgroup n) :=
    ⟨comp_mem_irreducibleCharacters_of_mulEquiv (sylowTwoPowMulEquiv n).symm hψ, by simpa using h1⟩
  obtain ⟨⟨a, ha⟩, hLa⟩ := (uniqueLinearHookCharEquiv n).surjective ⟨_, hlin⟩
  refine ⟨a, ha, eq_of_comp_sylowTwoPowMulEquiv_symm ?_⟩
  exact (congrArg Subtype.val hLa).symm

/-! ### Section 1: $\mathcal{H}_n^0$ and Lemma 5.4 (`lem: a_n^x`) -/

/-- For every $n \ge 1$ and every Sylow $2$-subgroup $P$ of $\mathfrak{S}_n$,
$\mathcal{H}_n^0 = \mathcal{H}(n) = \bar{\mathcal{B}}_n(n)$. -/
theorem hookDegreeSet_zero {n : ℕ} (hn : 1 ≤ n) (P : Sylow 2 (Equiv.Perm (Fin n))) :
    hookDegreeSet P 0 = hookBox n n := by
  let _ : Fintype P.toSubgroup := Fintype.ofFinite P.toSubgroup
  rw [hookBox_self]
  refine Set.Subset.antisymm (hookDegreeSet_subset_hookPartitions P 0) fun lam hlam ↦ ?_
  obtain ⟨L, hLlin, hLconst⟩ := exists_linear_constituent_of_isHookPartition hn P hlam
  exact (mem_hookDegreeSet_iff P).mpr ⟨hlam, L, hLconst, by simpa using hLlin.2⟩

/-- For every $n \in \mathbb{N}$, $x < 2^n$, and Sylow $2$-subgroup $P$ of $\mathfrak{S}_{2^n}$,
$\chi^{(2^n - x, 1^x)}\downarrow_P$ has a unique linear constituent. -/
theorem natCard_sylowConstituentsOfTwoPowDeg_zero {n : ℕ}
    (P : Sylow 2 (Equiv.Perm (Fin (2 ^ n)))) {x : ℕ} (hx : x < 2 ^ n) :
    Nat.card (sylowConstituentsOfTwoPowDeg P (hookPartition (2 ^ n) x) 0) = 1 := by
  let _ : Fintype P.toSubgroup := Fintype.ofFinite P.toSubgroup
  obtain ⟨L, ⟨hLlin, hLconst⟩, hLuniq⟩ := (existsUnique_linearConstituent_sylow_twoPow_hookPartition
    n P (hookPartition_mem_hookPartitions hx)).1
  have hset : sylowConstituentsOfTwoPowDeg P (hookPartition (2 ^ n) x) 0 = {L} := by
    ext φ; rw [mem_sylowConstituentsOfTwoPowDeg_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨hc, h1⟩ ↦ hLuniq φ ⟨⟨TauCeti.irreducibleConstituents_subset_irreducibleCharacters _
      hc, by simpa using h1⟩, hc⟩, fun h ↦ h ▸ ⟨hLconst, by simpa using hLlin.2⟩⟩
  rw [hset, Nat.card_unique]

/-- The number $a_n^x$ of distinct irreducible constituents of degree $2$ in
$\chi^{(2^n - x, 1^x)}\downarrow_{P_{2^n}}$ (`main.tex:430`). -/
noncomputable def degTwoConstituentCount {n : ℕ} (P : Sylow 2 (Equiv.Perm (Fin (2 ^ n))))
    (x : ℕ) : ℕ :=
  Nat.card (sylowConstituentsOfTwoPowDeg P (hookPartition (2 ^ n) x) 1)

/-- Defining equation for `degTwoConstituentCount`. -/
theorem degTwoConstituentCount_def {n : ℕ} (P : Sylow 2 (Equiv.Perm (Fin (2 ^ n)))) (x : ℕ) :
    degTwoConstituentCount P x =
      Nat.card (sylowConstituentsOfTwoPowDeg P (hookPartition (2 ^ n) x) 1) := rfl

/-- Independence of `degTwoConstituentCount P x` from the Sylow $2$-subgroup $P$. -/
theorem degTwoConstituentCount_eq {n : ℕ} (P Q : Sylow 2 (Equiv.Perm (Fin (2 ^ n)))) (x : ℕ) :
    degTwoConstituentCount P x = degTwoConstituentCount Q x :=
  natCard_sylowConstituentsOfTwoPowDeg_eq P Q (hookPartition (2 ^ n) x) 1

private theorem card_orderedHookPairs {m x : ℕ} (hx : x < 2 ^ m) :
    (((Finset.range (2 ^ m)) ×ˢ (Finset.range (2 ^ m))).filter
      (fun p : ℕ × ℕ ↦ p.1 < p.2 ∧ (p.1 + p.2 = x ∨ p.1 + p.2 + 1 = x))).card = x := by
  let U := (Finset.range (2 ^ m)) ×ˢ (Finset.range (2 ^ m))
  let S₁ := U.filter (fun p : ℕ × ℕ ↦ p.1 < p.2 ∧ p.1 + p.2 = x)
  let S₂ := U.filter (fun p : ℕ × ℕ ↦ p.1 < p.2 ∧ p.1 + p.2 + 1 = x)
  have hunion : U.filter (fun p : ℕ × ℕ ↦ p.1 < p.2 ∧ (p.1 + p.2 = x ∨ p.1 + p.2 + 1 = x)) =
      S₁ ∪ S₂ := by ext p; simp only [S₁, S₂, Finset.mem_filter, Finset.mem_union]; tauto
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
    simp only [S₁, S₂, Finset.mem_filter] at h1 h2; omega
  have hcard1 : S₁.card = x / 2 + x % 2 := by
    rw [← Finset.card_range (x / 2 + x % 2)]
    refine Finset.card_bij (fun p _ ↦ p.1)
      (fun p hp ↦ by
        simp only [S₁, U, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢; omega)
      (fun p₁ h₁ p₂ h₂ h ↦ by
        simp only [S₁, Finset.mem_filter] at h₁ h₂; exact Prod.ext h (by omega))
      (fun a ha ↦ ⟨(a, x - a), by
        simp only [S₁, U, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ha ⊢; omega,
        rfl⟩)
  have hcard2 : S₂.card = x / 2 := by
    rw [← Finset.card_range (x / 2)]
    refine Finset.card_bij (fun p _ ↦ p.1)
      (fun p hp ↦ by
        simp only [S₂, U, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢; omega)
      (fun p₁ h₁ p₂ h₂ h ↦ by
        simp only [S₂, Finset.mem_filter] at h₁ h₂; exact Prod.ext h (by omega))
      (fun a ha ↦ ⟨(a, x - 1 - a), by
        simp only [S₂, U, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ha ⊢; omega,
        rfl⟩)
  rw [hunion, Finset.card_union_of_disjoint hdisj, hcard1, hcard2]; omega

private theorem degTwoConstituentCount_sylowTwoPow_of_lt_half {m x : ℕ} (hx : x < 2 ^ m) :
    degTwoConstituentCount (sylowTwoPow (m + 1)) x = x := by
  classical
  let _ : Fintype (sylowTwoPowSubgroup m) := Fintype.ofFinite _
  let _ : Fintype (sylowTwoPowSubgroup (m + 1)) := Fintype.ofFinite _
  have hx' : x < 2 ^ (m + 1) := lt_trans hx (by rw [pow_succ]; omega)
  let L : ℕ → sylowTwoPowGroup m → ℂ := fun t ↦ wreathLinearCharGroup m (hookLinearSeq m t)
  have hL_irr : ∀ t, L t ∈ irreducibleCharacters ℂ (sylowTwoPowGroup m) := fun t ↦
    wreathLinearCharGroup_mem_irreducibleCharacters m _
  have hL_inj : ∀ {a b}, a < 2 ^ m → b < 2 ^ m → L a = L b → a = b := fun ha hb h ↦
    hookLinearSeq_injOn m ha hb (wreathLinearCharGroup_injective m h)
  let S : Finset (ℕ × ℕ) :=
    ((Finset.range (2 ^ m)) ×ˢ (Finset.range (2 ^ m))).filter
      (fun p : ℕ × ℕ ↦ p.1 < p.2 ∧ (p.1 + p.2 = x ∨ p.1 + p.2 + 1 = x))
  let f : S → sylowConstituentsOfTwoPowDeg (sylowTwoPow (m + 1))
      (hookPartition (2 ^ (m + 1)) x) 1 := fun p ↦
    have hp := Finset.mem_filter.mp p.2
    have ha := Finset.mem_range.mp (Finset.mem_product.mp hp.1).1
    have hb := Finset.mem_range.mp (Finset.mem_product.mp hp.1).2
    have hne : L p.1.1 ≠ L p.1.2 := fun h ↦ absurd (hL_inj ha hb h) (ne_of_lt hp.2.1)
    let g : sylowTwoPowSubgroup (m + 1) → ℂ :=
      wreathIndChar (G := sylowTwoPowGroup m) (L p.1.1) (L p.1.2) ∘
        (sylowTwoPowMulEquiv (m + 1)).symm
    ⟨g, mem_sylowConstituents_twoPow_iff.mpr
      ⟨(wreathIndChar_mem_irreducibleConstituents_sylowTwoPow_iff _ (hL_irr _) (hL_irr _)
          hne).mpr ⟨hookPartition (2 ^ m) p.1.1, hookPartition (2 ^ m) p.1.2, by
            rw [equivCast_hookPartition' (two_pow_succ_eq_add' m),
              littlewoodRichardsonCoeff_hookPartition (by omega) ha hb, ite_eq_left hp.2.2]
            exact one_ne_zero,
          ((uniqueLinearConstituent_sylowTwoPow_hookPartition m ha).1 _
            (uniqueLinearHookChar_mem_linearCharacters m _)).mpr rfl,
          ((uniqueLinearConstituent_sylowTwoPow_hookPartition m hb).1 _
            (uniqueLinearHookChar_mem_linearCharacters m _)).mpr rfl⟩, by
        change wreathIndChar (G := sylowTwoPowGroup m) (L p.1.1) (L p.1.2)
          ((sylowTwoPowMulEquiv (m + 1)).symm 1) = (2 ^ 1 : ℂ)
        rw [map_one, wreathIndChar_twoPow_apply_one (n := m) rfl]
        dsimp only [L]
        rw [wreathLinearCharGroup_apply_one, wreathLinearCharGroup_apply_one]; norm_num⟩⟩
  have hf_inj : Function.Injective f := fun p q hpq ↦ by
    have hval := eq_of_comp_sylowTwoPowMulEquiv_symm (congrArg Subtype.val hpq)
    have hp := Finset.mem_filter.mp p.2; have hq := Finset.mem_filter.mp q.2
    obtain ⟨hpa, hpb⟩ := Finset.mem_product.mp hp.1; obtain ⟨hqa, hqb⟩ := Finset.mem_product.mp hq.1
    rw [Finset.mem_range] at hpa hpb hqa hqb
    rcases (wreathIndChar_eq_iff (G := sylowTwoPowGroup m) (hL_irr _) (hL_irr _)
        (hL_irr _) (hL_irr _)).mp hval with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Subtype.ext (Prod.ext (hL_inj hpa hqa h1) (hL_inj hpb hqb h2))
    · have := hL_inj hpa hqb h1; have := hL_inj hpb hqa h2; omega
  have hf_surj : Function.Surjective f := fun ⟨φ, hφ⟩ ↦ by
    obtain ⟨hφconst, hφdeg⟩ := mem_sylowConstituents_twoPow_iff.mp hφ
    let θ : sylowTwoPowGroup (m + 1) → ℂ := φ ∘ sylowTwoPowMulEquiv (m + 1)
    have hθdeg : θ 1 = 2 := by
      change φ (sylowTwoPowMulEquiv (m + 1) 1) = 2; rw [map_one, hφdeg]; norm_num
    have hθcomp : θ ∘ (sylowTwoPowMulEquiv (m + 1)).symm = φ :=
      funext fun y ↦ congrArg φ ((sylowTwoPowMulEquiv (m + 1)).apply_symm_apply y)
    have hθ' : (θ : TauCeti.PermutationWreathProduct (sylowTwoPowGroup m)
        (Multiplicative (ZMod 2)) (ZMod 2) → ℂ) ∈ _ :=
      comp_mem_irreducibleCharacters_of_mulEquiv (sylowTwoPowMulEquiv (m + 1))
        (TauCeti.irreducibleConstituents_subset_irreducibleCharacters _ hφconst)
    rcases (mem_irreducibleCharacters_cyclicWreath_two_iff (G := sylowTwoPowGroup m)).mp hθ' with
      ⟨ψ, hψ, α, hα, heq⟩ | ⟨ψ₁, hψ₁, ψ₂, hψ₂, hne, heq⟩
    · obtain ⟨d, _, hd⟩ := exists_pos_degree_of_mem_irreducibleCharacters hψ
      rw [wreathExtendChar_twoPow_apply_one hα heq, hd] at hθdeg
      have hsq : d ^ 2 = 2 := Nat.cast_injective (R := ℂ) (by simpa using hθdeg)
      rcases le_or_gt d 1 with hd1 | hd2 <;> nlinarith
    · obtain ⟨d₁, hd₁pos, hd₁⟩ := exists_pos_degree_of_mem_irreducibleCharacters hψ₁
      obtain ⟨d₂, hd₂pos, hd₂⟩ := exists_pos_degree_of_mem_irreducibleCharacters hψ₂
      rw [wreathIndChar_twoPow_apply_one heq, hd₁, hd₂] at hθdeg
      have hmul : 2 * d₁ * d₂ = 2 := Nat.cast_injective (R := ℂ) (by push_cast; exact hθdeg)
      obtain ⟨a, ha, rfl⟩ := exists_hookLinear_of_linear_sylowTwoPowGroup hψ₁
        (by rw [hd₁]; norm_cast; nlinarith)
      obtain ⟨b, hb, rfl⟩ := exists_hookLinear_of_linear_sylowTwoPowGroup hψ₂
        (by rw [hd₂]; norm_cast; nlinarith)
      have hcomp_eq : wreathIndChar (G := sylowTwoPowGroup m) (L a) (L b) ∘
          (sylowTwoPowMulEquiv (m + 1)).symm = φ :=
        (congrArg (· ∘ (sylowTwoPowMulEquiv (m + 1)).symm) heq.symm).trans hθcomp
      obtain ⟨μ₁, hμ₁, μ₂, hμ₂, hlr, hc₁, hc₂⟩ :=
        (wreathIndChar_mem_irreducibleConstituents_sylowTwoPow_hook_iff
          (hookPartition_mem_hookPartitions hx') (hL_irr a) (hL_irr b) hne).mp
            (hcomp_eq.symm ▸ hφconst)
      obtain ⟨c₁, hc₁lt, rfl⟩ :=
        (mem_hookPartitions_iff_exists_hookPartition Nat.one_le_two_pow).mp hμ₁
      obtain ⟨c₂, hc₂lt, rfl⟩ :=
        (mem_hookPartitions_iff_exists_hookPartition Nat.one_le_two_pow).mp hμ₂
      have hac₁ : a = c₁ := uniqueLinearHookChar_injOn m ha hc₁lt <|
        ((uniqueLinearConstituent_sylowTwoPow_hookPartition m hc₁lt).1 _
          (uniqueLinearHookChar_mem_linearCharacters m a)).mp hc₁
      have hbc₂ : b = c₂ := uniqueLinearHookChar_injOn m hb hc₂lt <|
        ((uniqueLinearConstituent_sylowTwoPow_hookPartition m hc₂lt).1 _
          (uniqueLinearHookChar_mem_linearCharacters m b)).mp hc₂
      subst hac₁; subst hbc₂
      rw [equivCast_hookPartition' (two_pow_succ_eq_add' m),
        littlewoodRichardsonCoeff_hookPartition (by omega) ha hb] at hlr
      have hab_sum : a + b = x ∨ a + b + 1 = x := by
        by_contra hnot; rw [ite_eq_right hnot] at hlr; exact hlr rfl
      rcases lt_or_gt_of_ne (fun h ↦ hne (congrArg L h)) with hlt | hgt
      · exact ⟨⟨(a, b), Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr ha, Finset.mem_range.mpr hb⟩,
              hlt, hab_sum⟩⟩, Subtype.ext hcomp_eq⟩
      · refine ⟨⟨(b, a), Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hb, Finset.mem_range.mpr ha⟩,
              hgt, by omega⟩⟩, Subtype.ext ?_⟩
        change wreathIndChar (G := sylowTwoPowGroup m) (L b) (L a) ∘ _ = φ
        rw [wreathIndChar_symm (G := sylowTwoPowGroup m) (hL_irr b) (hL_irr a)]; exact hcomp_eq
  rw [degTwoConstituentCount_def, ← Nat.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩),
    Nat.card_eq_fintype_card, Fintype.card_coe]
  exact card_orderedHookPairs hx

/-- **Lemma 5.4** (`lem: a_n^x`, `main.tex:432–466`): for $n \ge 2$, every Sylow $2$-subgroup $P$
of $\mathfrak{S}_{2^n}$, and every $x < 2^n$, $a_n^x = \min(x, 2^n - 1 - x)$. -/
theorem degTwoConstituentCount_eq_min {n : ℕ} (hn : 2 ≤ n)
    (P : Sylow 2 (Equiv.Perm (Fin (2 ^ n)))) {x : ℕ} (hx : x < 2 ^ n) :
    degTwoConstituentCount P x = min x (2 ^ n - 1 - x) := by
  rw [degTwoConstituentCount_eq P (sylowTwoPow n)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
  have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := two_pow_succ_eq_add' m
  by_cases hx_half : x < 2 ^ m
  · rw [degTwoConstituentCount_sylowTwoPow_of_lt_half hx_half]; omega
  · have hlt' : 2 ^ (m + 1) - 1 - x < 2 ^ m := by omega
    rw [degTwoConstituentCount_def, ← natCard_sylowConstituentsOfTwoPowDeg_conjugate,
      hookPartition_conjugate hx, ← degTwoConstituentCount_def,
      degTwoConstituentCount_sylowTwoPow_of_lt_half hlt']; omega

/-- Deduction from Lemma 5.4 (`main.tex:468–469`): for every $n \ge 2$ and every Sylow $2$-subgroup
$P$ of $\mathfrak{S}_{2^n}$, $\mathcal{H}_{2^n}^1 = \bar{\mathcal{B}}_{2^n}(2^n - 1)$. -/
theorem hookDegreeSet_twoPow_one {n : ℕ} (hn : 2 ≤ n)
    (P : Sylow 2 (Equiv.Perm (Fin (2 ^ n)))) :
    hookDegreeSet P 1 = hookBox (2 ^ n) (2 ^ n - 1) := by
  ext lam; rw [mem_hookDegreeSet_iff_natCard_pos]
  by_cases hhook : lam ∈ hookPartitions (2 ^ n)
  · obtain ⟨x, hx, rfl⟩ := (mem_hookPartitions_iff_exists_hookPartition Nat.one_le_two_pow).mp hhook
    rw [and_iff_right hhook, ← degTwoConstituentCount_def, degTwoConstituentCount_eq_min hn P hx,
      hookPartition_mem_hookBox_iff hx]
    have h4 : 4 ≤ 2 ^ n := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hn)
    omega
  · simp [hhook, mem_hookBox_iff]

/-! ### Section 2: Example 5.1 (`ex: n=1,2,3`, `main.tex:372–386`) -/

/-- Example 5.1 ($n = 2$): $\mathrm{cd}(P_2) = \{1\}$. -/
theorem characterDegrees_sylowTwo_two (P : Sylow 2 (Equiv.Perm (Fin 2))) :
    characterDegrees P = {1} := by
  rw [characterDegrees_sylowTwo_eq 2 P, show alphaNat 2 = 0 from alphaNat_twoPow 1]; ext d; simp

/-- Example 5.1 ($n = 2$): $\mathcal{H}_2^0 = \bar{\mathcal{B}}_2(2)$. -/
theorem hookDegreeSet_two_zero (P : Sylow 2 (Equiv.Perm (Fin 2))) :
    hookDegreeSet P 0 = hookBox 2 2 := hookDegreeSet_zero (by decide) P

/-- Example 5.1 ($n = 4$): $\mathrm{cd}(P_4) = \{1, 2\}$. -/
theorem characterDegrees_sylowTwo_four (P : Sylow 2 (Equiv.Perm (Fin 4))) :
    characterDegrees P = {1, 2} := by
  rw [characterDegrees_sylowTwo_eq 4 P, show alphaNat 4 = 1 from alphaNat_twoPow 2]
  ext d; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨j, hj, hd⟩ ↦ by rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp [hd],
    fun h ↦ h.elim (fun hd ↦ ⟨0, by omega, by simpa using hd⟩)
      (fun hd ↦ ⟨1, le_rfl, by simpa using hd⟩)⟩

/-- Example 5.1 ($n = 4$): $\mathcal{H}_4^0 = \bar{\mathcal{B}}_4(4)$. -/
theorem hookDegreeSet_four_zero (P : Sylow 2 (Equiv.Perm (Fin 4))) :
    hookDegreeSet P 0 = hookBox 4 4 := hookDegreeSet_zero (by decide) P

/-- Example 5.1 ($n = 4$): $\mathcal{H}_4^1 = \bar{\mathcal{B}}_4(3)$. -/
theorem hookDegreeSet_four_one (P : Sylow 2 (Equiv.Perm (Fin 4))) :
    hookDegreeSet P 1 = hookBox 4 3 := hookDegreeSet_twoPow_one (n := 2) le_rfl P

/-- Example 5.1 ($n = 4$): $\mathcal{H}_4^1 = \{(3, 1), (2, 1^2)\}$. -/
theorem hookDegreeSet_four_one_eq_pair (P : Sylow 2 (Equiv.Perm (Fin 4))) :
    hookDegreeSet P 1 = {hookPartition 4 1, hookPartition 4 2} := by
  rw [hookDegreeSet_four_one P]; ext lam; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    obtain ⟨x, hx, rfl⟩ := (mem_hookPartitions_iff_exists_hookPartition (by decide)).mp
      (mem_hookBox_iff.mp h).2
    have hxb := (hookPartition_mem_hookBox_iff hx).mp h
    rcases (by omega : x = 1 ∨ x = 2) with rfl | rfl <;> simp
  · rintro (rfl | rfl) <;> rw [hookPartition_mem_hookBox_iff (by decide)] <;> decide

/-- Example 5.1 ($n = 4$, `main.tex:378`): $\chi^{(4)}\downarrow_{P_4} = \mathcal{X}(0, 0) = 1$. -/
theorem character_res_sylowTwoPow_four_zero :
    ((sylowTwoPowSubgroup 2).resFDRep (spechtModuleℂ (hookPartition 4 0))).character =
      wreathLinearChar 2 ![0, 0] := by
  have h1 := character_res_hookPartition_zero (n := 4) (by decide) (sylowTwoPowSubgroup 2)
  have hseq : (![0, 0] : Fin 2 → ZMod 2) = fun _ ↦ 0 := funext fun i ↦ by fin_cases i <;> rfl
  rw [hseq]; funext x
  have hx := congrFun h1 x
  change _ = wreathLinearCharGroup 2 (fun _ ↦ 0) ((sylowTwoPowMulEquiv 2).symm x)
  rw [wreathLinearCharGroup_zero_seq' 2, Pi.one_apply]; exact hx

/-- Example 5.1 ($n = 4$, `main.tex:378`):
$\chi^{(3, 1)}\downarrow_{P_4} = \mathcal{X}(0, 1) + \varphi$. -/
theorem character_res_sylowTwoPow_four_one :
    ((sylowTwoPowSubgroup 2).resFDRep (spechtModuleℂ (hookPartition 4 1))).character =
      wreathLinearChar 2 ![0, 1] + sylowFourDegTwoChar := by
  have hdecomp := character_res_sylowTwoPow_hookOne (n := 2) (by decide)
  rw [Fin.sum_univ_two] at hdecomp
  have h0 : hookOneConstituent 2 0 = wreathLinearChar 2 ![0, 1] := by
    have hseq : hookLinearSeq 2 1 = ![0, 1] := funext fun i ↦ by fin_cases i <;> decide
    funext x
    change wreathLinearCharGroup 2 (hookLinearSeq 2 1) ((sylowTwoPowMulEquiv 2).symm x) = _
    rw [hseq]; rfl
  have h1 : hookOneConstituent 2 1 = sylowFourDegTwoChar := by
    have hgrp := eq_sylowFourDegTwoCharGroup_of_apply_one_eq_two
      (hookOneConstituentGroup_mem_irreducibleCharacters 2 1) (by simp)
    funext x; change hookOneConstituentGroup 2 1 ((sylowTwoPowMulEquiv 2).symm x) = _
    rw [hgrp]; rfl
  simpa [h0, h1] using hdecomp

private theorem branchingCoeff_sylowTwoPow_four_degTwo (x : ℕ) (hx : x < 4) :
    branchingCoeff (sylowTwoPowSubgroup 2) (spechtModuleℂ (hookPartition 4 x))
      sylowFourDegTwoChar = if x = 1 ∨ x = 2 then 1 else 0 := by
  let _ : Fintype (sylowTwoPowSubgroup 2) := Fintype.ofFinite _
  have hφirr : sylowFourDegTwoChar ∈ irreducibleCharacters ℂ (sylowTwoPowSubgroup 2) :=
    comp_mem_irreducibleCharacters_of_mulEquiv (sylowTwoPowMulEquiv 2).symm
      sylowFourDegTwoCharGroup_mem_irreducibleCharacters
  have hφdeg : sylowFourDegTwoChar 1 = 2 := by
    change sylowFourDegTwoCharGroup ((sylowTwoPowMulEquiv 2).symm 1) = 2
    rw [map_one, sylowFourDegTwoCharGroup_apply_one]
  have hbc1 : branchingCoeff (sylowTwoPowSubgroup 2) (spechtModuleℂ (hookPartition 4 1))
      sylowFourDegTwoChar = 1 := by
    have h1_eq : sylowFourDegTwoChar = hookOneConstituent 2 1 := by
      have hgrp := eq_sylowFourDegTwoCharGroup_of_apply_one_eq_two
        (hookOneConstituentGroup_mem_irreducibleCharacters 2 1) (by simp)
      funext y; change sylowFourDegTwoCharGroup _ = hookOneConstituentGroup 2 1 _; rw [hgrp]
    have h := branchingCoeff_sylowTwoPow_hookOne (n := 2) (by decide) hφirr
    rw [ite_eq_left ⟨1, h1_eq⟩] at h; exact h
  have hzero : ∀ y < 4, ¬(y = 1 ∨ y = 2) →
      branchingCoeff (sylowTwoPowSubgroup 2) (spechtModuleℂ (hookPartition 4 y))
        sylowFourDegTwoChar = 0 := fun y hy hnot ↦ by
    by_contra hne
    have h4 : hookPartition 4 y ∈ hookDegreeSet (sylowTwoPow 2) 1 :=
      (mem_hookDegreeSet_iff_nonempty _).mpr ⟨hookPartition_mem_hookPartitions hy, _,
        mem_sylowConstituents_twoPow_iff.mpr ⟨(branchingCoeff_ne_zero_iff _ _ _).mp hne,
          by simpa using hφdeg⟩⟩
    rw [hookDegreeSet_four_one, hookPartition_mem_hookBox_iff hy] at h4; omega
  rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) with rfl | rfl | rfl | rfl
  · rw [ite_eq_right (by decide)]; exact hzero 0 (by decide) (by decide)
  · simp [hbc1]
  · simp only [or_true, ite_true]
    let sgn : sylowTwoPowSubgroup 2 → ℂ :=
      fun g ↦ ((Equiv.Perm.sign (g : Equiv.Perm (Fin 4)) : ℤ) : ℂ)
    have hsgn : sgn ∈ linearCharacters (sylowTwoPowSubgroup 2) :=
      mem_linearCharacters_iff_exists_hom.mpr
        ⟨(Units.map (Int.castRingHom ℂ).toMonoidHom).comp
          (Equiv.Perm.sign.comp (sylowTwoPowSubgroup 2).subtype), funext fun g ↦ by simp [sgn]⟩
    have hφsgn : sylowFourDegTwoChar * sgn = sylowFourDegTwoChar := by
      have hirr := (mul_mem_irreducibleCharacters_iff_of_mem_linearCharacters hsgn _).mpr hφirr
      have hgrp := eq_sylowFourDegTwoCharGroup_of_apply_one_eq_two
        (comp_mem_irreducibleCharacters_of_mulEquiv (sylowTwoPowMulEquiv 2) hirr)
        (by simpa [Pi.mul_apply, hsgn.2] using hφdeg)
      funext y; have hv := congrFun hgrp ((sylowTwoPowMulEquiv 2).symm y)
      simp only [Function.comp_apply, MulEquiv.apply_symm_apply] at hv; exact hv
    rw [← hbc1]; apply Nat.cast_injective (R := ℂ)
    rw [cast_branchingCoeff _ _ hφirr, show hookPartition 4 2 = (hookPartition 4 1).conjugate by
        rw [hookPartition_conjugate (by decide)], cast_branchingCoeff _ _ hφirr]
    congr 1; refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [TauCeti.character_spechtModuleℂ_intCast, TauCeti.spechtChar_conjugate,
      TauCeti.character_spechtModuleℂ_intCast, Int.cast_mul]
    have hmul : sylowFourDegTwoChar g⁻¹ * sgn g⁻¹ = sylowFourDegTwoChar g⁻¹ := congrFun hφsgn g⁻¹
    calc ((Equiv.Perm.sign (g : Equiv.Perm (Fin 4)) : ℤ) : ℂ) *
          (TauCeti.spechtChar (hookPartition 4 1) (g : Equiv.Perm (Fin 4)) : ℂ) *
          sylowFourDegTwoChar g⁻¹
        = (TauCeti.spechtChar (hookPartition 4 1) (g : Equiv.Perm (Fin 4)) : ℂ) *
          (sylowFourDegTwoChar g⁻¹ * sgn g⁻¹) := by simp [sgn, map_inv]; ring
      _ = _ := by rw [hmul]
  · rw [ite_eq_right (by decide)]; exact hzero 3 (by decide) (by decide)

private abbrev W4 :=
  TauCeti.PermutationWreathProduct (Equiv.Perm (Fin 4)) (Multiplicative (ZMod 2)) (ZMod 2)

private abbrev W4Base : Subgroup W4 :=
  TauCeti.PermutationWreathProduct.baseSubgroup
    (D := Equiv.Perm (Fin 4)) (Q := Multiplicative (ZMod 2)) (X := ZMod 2)

private def w4ToPerm : W4 →* Equiv.Perm (Fin 8) :=
  (TauCeti.PermutationWreathProduct.zmodProdFinPowEquiv 2 2).permCongrHom.toMonoidHom.comp
    (TauCeti.PermutationWreathProduct.imprimitivePermHom
      (D := Equiv.Perm (Fin 4)) (Q := Multiplicative (ZMod 2)) (X := ZMod 2)
      (MonoidHom.id (Equiv.Perm (Fin 4))))

private theorem w4ToPerm_injective : Function.Injective w4ToPerm := fun w₁ w₂ h ↦ by
  have himp := (TauCeti.PermutationWreathProduct.zmodProdFinPowEquiv 2 2).permCongrHom.injective h
  have happ : ∀ b y, (w₁.right • b, w₁.left (w₁.right • b) y) =
      (w₂.right • b, w₂.left (w₂.right • b) y) := fun b y ↦ by
    simpa [TauCeti.PermutationWreathProduct.imprimitivePermHom_apply] using
      congrFun (congrArg DFunLike.coe himp) (b, y)
  have hr : w₁.right = w₂.right := by
    have h0 := congrArg Prod.fst (happ 0 0)
    change Multiplicative.toAdd w₁.right + 0 = Multiplicative.toAdd w₂.right + 0 at h0
    rw [add_zero, add_zero] at h0
    exact Multiplicative.toAdd.injective h0
  refine SemidirectProduct.ext (funext fun c ↦ Equiv.ext fun y ↦ ?_) hr
  have hc := congrArg Prod.snd (happ (w₁.right⁻¹ • c) y)
  simpa [hr] using hc

private def sylowEightToW4 :
    TauCeti.PermutationWreathProduct (sylowTwoPowGroup 2) (Multiplicative (ZMod 2)) (ZMod 2) →*
      W4 where
  toFun w := ⟨fun b ↦ TauCeti.PermutationWreathProduct.iteratedCyclicWreathToPerm 2 2 (w.left b),
    w.right⟩
  map_one' := SemidirectProduct.ext (funext fun _ ↦ map_one _) rfl
  map_mul' _ _ := SemidirectProduct.ext (funext fun _ ↦ map_mul _ _ _) rfl

private theorem w4ToPerm_sylowEightToW4
    (w : TauCeti.PermutationWreathProduct (sylowTwoPowGroup 2) (Multiplicative (ZMod 2)) (ZMod 2)) :
    w4ToPerm (sylowEightToW4 w) =
      TauCeti.PermutationWreathProduct.iteratedCyclicWreathToPerm 2 3 w := by
  apply Equiv.ext; intro z
  obtain ⟨⟨b, y⟩, rfl⟩ := (TauCeti.PermutationWreathProduct.zmodProdFinPowEquiv 2 2).surjective z
  change (TauCeti.PermutationWreathProduct.zmodProdFinPowEquiv 2 2).permCongr _ _ =
    (TauCeti.PermutationWreathProduct.zmodProdFinPowEquiv 2 2).permCongr _ _
  simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply,
    TauCeti.PermutationWreathProduct.imprimitivePermHom_apply, sylowEightToW4,
    MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.id_apply]
  exact congrArg _ (TauCeti.PermutationWreathProduct.imprimitivePermHom_apply
    (TauCeti.PermutationWreathProduct.iteratedCyclicWreathToPerm 2 2) w (b, y)).symm

private theorem w4ToPerm_inl (f : ZMod 2 → Equiv.Perm (Fin 4)) :
    w4ToPerm (SemidirectProduct.inl f) =
      compPermHom ![4, 4] (sum_twoPowPair 2) (twoBlockPerm (f 0) (f 1)) := by
  have h0 : ∀ y : Fin 4, TauCeti.PermutationWreathProduct.zmodProdFinPowEquiv 2 2 (0, y) =
      compBlockEquiv ![4, 4] (sum_twoPowPair 2) ⟨0, y⟩ := fun y ↦ by fin_cases y <;> decide
  have h1 : ∀ y : Fin 4, TauCeti.PermutationWreathProduct.zmodProdFinPowEquiv 2 2 (1, y) =
      compBlockEquiv ![4, 4] (sum_twoPowPair 2) ⟨1, y⟩ := fun y ↦ by fin_cases y <;> decide
  apply Equiv.ext; intro z
  obtain ⟨⟨b, y⟩, rfl⟩ := (TauCeti.PermutationWreathProduct.zmodProdFinPowEquiv 2 2).surjective z
  change (TauCeti.PermutationWreathProduct.zmodProdFinPowEquiv 2 2).permCongr _ _ = _
  simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply,
    TauCeti.PermutationWreathProduct.imprimitivePermHom_apply,
    SemidirectProduct.right_inl, one_smul, SemidirectProduct.left_inl, MonoidHom.id_apply]
  rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) b with rfl | rfl
  · rw [h0, h0]
    exact (compPermHom_apply_compBlockEquiv ![4, 4] (sum_twoPowPair 2)
      (twoBlockPerm (f 0) (f 1)) 0 y).symm
  · rw [h1, h1]
    exact (compPermHom_apply_compBlockEquiv ![4, 4] (sum_twoPowPair 2)
      (twoBlockPerm (f 0) (f 1)) 1 y).symm

private theorem wreathExtendChar_sylowFourDegTwo_mem_eight_three (b : ZMod 2) :
    let _ : Fintype (sylowTwoPowSubgroup 3) := Fintype.ofFinite _
    (wreathExtendChar (G := sylowTwoPowGroup 2) (H := Multiplicative (ZMod 2)) (X := ZMod 2)
        sylowFourDegTwoCharGroup (phiTwo b) ∘ (sylowTwoPowMulEquiv 3).symm) ∈
      irreducibleConstituents ℂ
        ((sylowTwoPowSubgroup 3).resFDRep (spechtModuleℂ (hookPartition 8 3))).character := by
  classical
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Finite W4 := finite_permWreath
  let _ : Fintype W4 := Fintype.ofFinite W4; let _ : Fintype W4Base := Fintype.ofFinite W4Base
  let _ : Fintype w4ToPerm.range := Fintype.ofFinite _
  let _ : Fintype (w4ToPerm.comp W4Base.subtype).range := Fintype.ofFinite _
  let _ : Fintype (sylowTwoPowSubgroup 2) := Fintype.ofFinite _
  let _ : Fintype (sylowTwoPowSubgroup 3) := Fintype.ofFinite _
  let _ : Fintype (sylowTwoPowGroup 2) := Fintype.ofFinite _
  let _ : Fintype (sylowTwoPowGroup 3) := Fintype.ofFinite _
  let χ₁ : Equiv.Perm (Fin 4) → ℂ := (spechtModuleℂ (hookPartition 4 1)).character
  let χ₂ : Equiv.Perm (Fin 4) → ℂ := (spechtModuleℂ (hookPartition 4 2)).character
  have hχ₁ : χ₁ ∈ irreducibleCharacters ℂ (Equiv.Perm (Fin 4)) :=
    FDRep.character_mem_irreducibleCharacters _
  have hχ₂ : χ₂ ∈ irreducibleCharacters ℂ (Equiv.Perm (Fin 4)) :=
    FDRep.character_mem_irreducibleCharacters _
  have hχne : χ₁ ≠ χ₂ := fun h ↦ by
    have hv := congrFun h
      (TauCeti.PermutationWreathProduct.iteratedCyclicWreathToPerm 2 2 (wreathFullCycle 2))
    dsimp only [χ₁, χ₂] at hv
    rw [character_spechtModuleℂ_hookPartition_of_cycleType_singleton (n := 4) (by decide) _
          (parts_partition_wreathFullCycle 2),
      character_spechtModuleℂ_hookPartition_of_cycleType_singleton (n := 4) (by decide) _
          (parts_partition_wreathFullCycle 2)] at hv
    norm_num at hv
  let θ : W4 → ℂ := wreathIndChar (G := Equiv.Perm (Fin 4)) χ₁ χ₂
  let eW : W4 ≃* w4ToPerm.range := MonoidHom.ofInjective w4ToPerm_injective
  let eB : W4Base ≃* (w4ToPerm.comp W4Base.subtype).range :=
    MonoidHom.ofInjective (w4ToPerm_injective.comp Subtype.val_injective)
  have hbase_mem : ((fun x : W4Base ↦ χ₁ (x.1.left 0) * χ₂ (x.1.left 1)) ∘ eB.symm) ∈
      irreducibleConstituents ℂ
        (((w4ToPerm.comp W4Base.subtype).range).resFDRep
          (spechtModuleℂ (hookPartition 8 3))).character := by
    let e2 : W4Base ≃* (∀ i : Fin 2, Equiv.Perm (Fin (![4, 4] i))) :=
      { toFun := fun x ↦ twoBlockPerm (x.1.left 0) (x.1.left 1)
        invFun := fun g ↦ ⟨SemidirectProduct.inl (fun c : ZMod 2 ↦ if c = 0 then g 0 else g 1),
          by rw [TauCeti.PermutationWreathProduct.mem_baseSubgroup_iff]; simp⟩
        left_inv := fun x ↦ Subtype.ext <| SemidirectProduct.ext (funext fun c ↦ by
            rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) c with rfl | rfl <;> simp)
          ((TauCeti.PermutationWreathProduct.mem_baseSubgroup_iff x.1).mp x.2).symm
        right_inv := fun g ↦ funext fun i ↦ by fin_cases i <;> rfl
        map_mul' := fun x y ↦ funext fun i ↦ by
          have hx := (TauCeti.PermutationWreathProduct.mem_baseSubgroup_iff x.1).mp x.2
          fin_cases i <;> simp [twoBlockPerm_zero, twoBlockPerm_one, hx] <;> rfl }
    let μ : ∀ i : Fin 2, (![4, 4] i).Partition :=
      Fin.cons (α := fun i : Fin 2 ↦ (![4, 4] i).Partition) (hookPartition 4 1)
        (Fin.cons (α := fun i : Fin 1 ↦ (![4, 4] i.succ).Partition) (hookPartition 4 2)
          (fun i ↦ i.elim0))
    let Vres : FDRep ℂ (∀ i : Fin 2, Equiv.Perm (Fin (![4, 4] i))) :=
      (Action.res (FGModuleCat ℂ) (compPermHom ![4, 4] (sum_twoPowPair 2))).obj
        (spechtModuleℂ (hookPartition 8 3))
    rw [← comp_mem_irreducibleConstituents_mulEquiv_iff eB,
      show ((fun x : W4Base ↦ χ₁ (x.1.left 0) * χ₂ (x.1.left 1)) ∘ eB.symm) ∘ eB =
          (compSpechtRep μ).character ∘ e2 from funext fun x ↦ by
        simp only [Function.comp_apply, MulEquiv.symm_apply_apply, character_compSpechtRep,
          Fin.prod_univ_two]; rfl,
      show (((w4ToPerm.comp W4Base.subtype).range).resFDRep
          (spechtModuleℂ (hookPartition 8 3))).character ∘ eB = Vres.character ∘ e2 from
        funext fun x ↦ by
          have hxinl : x.1 = SemidirectProduct.inl x.1.left := SemidirectProduct.ext rfl
            ((TauCeti.PermutationWreathProduct.mem_baseSubgroup_iff x.1).mp x.2)
          change (spechtModuleℂ _).character (w4ToPerm x.1) = _
          rw [hxinl, w4ToPerm_inl]; rfl,
      comp_mem_irreducibleConstituents_mulEquiv_iff e2, TauCeti.mem_irreducibleConstituents_iff]
    refine ⟨mem_irreducibleCharacters_depPi_iff.mpr ⟨fun i ↦ (spechtModuleℂ (μ i)).character,
      fun i ↦ FDRep.character_mem_irreducibleCharacters _,
      funext fun g ↦ character_compSpechtRep μ g⟩, ?_⟩
    have hpair := natCast_multiLR_eq_characterPairing ![4, 4] (sum_twoPowPair 2)
      (hookPartition 8 3) μ
    rw [TauCeti.ClassFunction.characterPairing_symm,
      TauCeti.ClassFunction.characterPairing_ofFDRep] at hpair
    rw [← hpair, multiLR_two (hookPartition 8 3) (hookPartition 4 1) (hookPartition 4 2),
      littlewoodRichardsonCoeff_hookPartition (by decide) (by decide) (by decide)]
    norm_num
  have hle_BW : (w4ToPerm.comp W4Base.subtype).range ≤ w4ToPerm.range := by
    rintro _ ⟨x, rfl⟩; exact ⟨x.1, rfl⟩
  have hθ_mem : (θ ∘ eW.symm) ∈ irreducibleConstituents ℂ
      ((w4ToPerm.range).resFDRep (spechtModuleℂ (hookPartition 8 3))).character := by
    obtain ⟨η', hη'const, hη'lie⟩ :=
      (mem_irreducibleConstituents_res_iff_exists_of_le hle_BW _ _).mp hbase_mem
    have hη_lie : (η' ∘ eW) ∈
        irrLyingOver W4Base (fun x : W4Base ↦ χ₁ (x.1.left 0) * χ₂ (x.1.left 1)) := by
      rw [mem_irrLyingOver_iff]
      refine ⟨comp_mem_irreducibleCharacters_of_mulEquiv eW
        (TauCeti.irreducibleConstituents_subset_irreducibleCharacters _ hη'const), ?_⟩
      have hsub := (comp_mem_irreducibleConstituents_mulEquiv_iff eB
        (η' ∘ Subgroup.inclusion hle_BW) _).mpr hη'lie
      rwa [show ((fun x : W4Base ↦ χ₁ (x.1.left 0) * χ₂ (x.1.left 1)) ∘ eB.symm) ∘ eB =
          (fun x : W4Base ↦ χ₁ (x.1.left 0) * χ₂ (x.1.left 1)) from funext fun x ↦ by simp,
        show (η' ∘ Subgroup.inclusion hle_BW) ∘ eB = (η' ∘ eW) ∘ W4Base.subtype from
          funext fun x ↦ congrArg η' (Subtype.ext rfl)] at hsub
    have hsingle := irrLyingOver_cyclicWreath_prime_eq_singleton 2 (G := Equiv.Perm (Fin 4))
      (φ := fun c : ZMod 2 ↦ if c = 0 then χ₁ else χ₂)
      (fun c ↦ by by_cases hc : c = 0 <;> simp [hc, hχ₁, hχ₂]) ⟨0, 1, by simpa using hχne⟩
    rw [show (fun x : W4Base ↦ ∏ c : ZMod 2, (if c = 0 then χ₁ else χ₂) (x.1.left c)) =
        fun x : W4Base ↦ χ₁ (x.1.left 0) * χ₂ (x.1.left 1) from funext fun x ↦ by
      rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.prod_pair (by decide)]
      simp [show (1 : ZMod 2) ≠ 0 by decide],
      ← wreathIndChar_eq_wreathPrimeIndChar (G := Equiv.Perm (Fin 4))] at hsingle
    have hη_eq : η' ∘ eW = θ := by rw [hsingle] at hη_lie; exact Set.mem_singleton_iff.mp hη_lie
    rwa [show θ ∘ eW.symm = η' from hη_eq ▸ funext fun y ↦ congrArg η' (eW.apply_symm_apply y)]
  have hle_PW : sylowTwoPowSubgroup 3 ≤ w4ToPerm.range := by
    rintro _ ⟨w, rfl⟩; exact ⟨sylowEightToW4 w, w4ToPerm_sylowEightToW4 w⟩
  rw [mem_irreducibleConstituents_res_iff_exists_of_le hle_PW]
  refine ⟨θ ∘ eW.symm, hθ_mem, ?_⟩
  rw [← comp_mem_irreducibleConstituents_mulEquiv_iff (sylowTwoPowMulEquiv 3)]
  let W3 := TauCeti.PermutationWreathProduct (sylowTwoPowGroup 2)
    (Multiplicative (ZMod 2)) (ZMod 2)
  let _ : Finite W3 := finite_permWreath
  let _ : Fintype W3 := Fintype.ofFinite _
  let E : W3 → ℂ :=
    wreathExtendChar (G := sylowTwoPowGroup 2) (H := Multiplicative (ZMod 2))
      (X := ZMod 2) sylowFourDegTwoCharGroup (phiTwo b)
  let θP : W3 → ℂ := fun w ↦ θ (sylowEightToW4 w)
  have hmem : E ∈ irreducibleConstituents ℂ θP := by
    rw [TauCeti.mem_irreducibleConstituents_iff]
    refine ⟨wreathExtendChar_mem_irreducibleCharacters (G := sylowTwoPowGroup 2)
      sylowFourDegTwoCharGroup_mem_irreducibleCharacters (phiTwo_mem_irreducibleCharacters b), ?_⟩
    let ePair : ((sylowTwoPowGroup 2 × sylowTwoPowGroup 2) × Multiplicative (ZMod 2)) ≃ W3 :=
      { toFun := fun ⟨⟨w₀, w₁⟩, h⟩ ↦ ⟨fun c : ZMod 2 ↦ if c = 0 then w₀ else w₁, h⟩
        invFun := fun w ↦ ⟨⟨w.left 0, w.left 1⟩, w.right⟩
        left_inv := fun ⟨⟨w₀, w₁⟩, h⟩ ↦ by simp [show (1 : ZMod 2) ≠ 0 by decide]
        right_inv := fun w ↦ SemidirectProduct.ext (funext fun c ↦ by
          rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) c with rfl | rfl <;>
            simp [show (1 : ZMod 2) ≠ 0 by decide]) rfl }
    suffices hpair : (Nat.card W3 : ℂ)⁻¹ * ∑ w, θP w * E w⁻¹ = 1 by
      rw [hpair]; exact one_ne_zero
    rw [← Fintype.sum_equiv ePair _ _ fun _ ↦ rfl, Fintype.sum_prod_type_right,
      show (Finset.univ : Finset (Multiplicative (ZMod 2))) =
        {1, Multiplicative.ofAdd 1} by decide, Finset.sum_pair (by decide)]
    have hvanish : ∑ p : sylowTwoPowGroup 2 × sylowTwoPowGroup 2,
        θP (ePair (p, Multiplicative.ofAdd 1)) * E (ePair (p, Multiplicative.ofAdd 1))⁻¹ = 0 :=
      Finset.sum_eq_zero fun p _ ↦ by
        have h0 := wreathIndChar_of_right_ne_one (G := Equiv.Perm (Fin 4)) χ₁ χ₂
          (w := sylowEightToW4 (ePair (p, Multiplicative.ofAdd 1)))
          (by change Multiplicative.ofAdd (1 : ZMod 2) ≠ 1; decide)
        change θ _ * _ = 0; dsimp only [θ]; rw [h0, zero_mul]
    rw [hvanish, add_zero, Fintype.sum_prod_type]
    have hterm : ∀ w₀ w₁ : sylowTwoPowGroup 2,
        θP (ePair ((w₀, w₁), 1)) * E (ePair ((w₀, w₁), 1))⁻¹ =
          (χ₁ (TauCeti.PermutationWreathProduct.iteratedCyclicWreathToPerm 2 2 w₀) *
            sylowFourDegTwoCharGroup w₀⁻¹) *
          (χ₂ (TauCeti.PermutationWreathProduct.iteratedCyclicWreathToPerm 2 2 w₁) *
            sylowFourDegTwoCharGroup w₁⁻¹) +
          (χ₂ (TauCeti.PermutationWreathProduct.iteratedCyclicWreathToPerm 2 2 w₀) *
            sylowFourDegTwoCharGroup w₀⁻¹) *
          (χ₁ (TauCeti.PermutationWreathProduct.iteratedCyclicWreathToPerm 2 2 w₁) *
            sylowFourDegTwoCharGroup w₁⁻¹) := fun w₀ w₁ ↦ by
      have hinv : (ePair ((w₀, w₁), 1))⁻¹ =
          (SemidirectProduct.inl (fun c : ZMod 2 ↦ if c = 0 then w₀⁻¹ else w₁⁻¹) : W3) := by
        change (SemidirectProduct.inl (fun c : ZMod 2 ↦ if c = 0 then w₀ else w₁) : W3)⁻¹ = _
        rw [← map_inv]; congr 1; ext c; simp only [Pi.inv_apply]; split_ifs <;> rfl
      have hEv : E (ePair ((w₀, w₁), 1))⁻¹ =
          sylowFourDegTwoCharGroup w₀⁻¹ * sylowFourDegTwoCharGroup w₁⁻¹ := by
        rw [hinv]; dsimp only [E]
        rw [wreathExtendChar_apply, SemidirectProduct.right_inl, phiTwo_apply_one, mul_one,
          wreathTensorExtChar_inl, show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
          Finset.prod_pair (by decide)]
        simp [show (1 : ZMod 2) ≠ 0 by decide]
      rw [hEv]; dsimp only [θP, θ]
      rw [wreathIndChar_of_right_eq_one hχ₁ hχ₂ rfl]
      have hl0 : (sylowEightToW4 (ePair ((w₀, w₁), 1))).left 0 =
          TauCeti.PermutationWreathProduct.iteratedCyclicWreathToPerm 2 2 w₀ := rfl
      have hl1 : (sylowEightToW4 (ePair ((w₀, w₁), 1))).left 1 =
          TauCeti.PermutationWreathProduct.iteratedCyclicWreathToPerm 2 2 w₁ := by
        change TauCeti.PermutationWreathProduct.iteratedCyclicWreathToPerm 2 2
          (if (1 : ZMod 2) = 0 then w₀ else w₁) = _
        simp [show (1 : ZMod 2) ≠ 0 by decide]
      rw [hl0, hl1]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    have hsum_k : ∀ k ∈ ({1, 2} : Set ℕ),
        (∑ w : sylowTwoPowGroup 2, (spechtModuleℂ (hookPartition 4 k)).character
          (TauCeti.PermutationWreathProduct.iteratedCyclicWreathToPerm 2 2 w) *
            sylowFourDegTwoCharGroup w⁻¹) = (Nat.card (sylowTwoPowGroup 2) : ℂ) := fun k hk ↦ by
      have hφirr : sylowFourDegTwoChar ∈ irreducibleCharacters ℂ (sylowTwoPowSubgroup 2) :=
        comp_mem_irreducibleCharacters_of_mulEquiv (sylowTwoPowMulEquiv 2).symm
          sylowFourDegTwoCharGroup_mem_irreducibleCharacters
      have hcast := cast_branchingCoeff (sylowTwoPowSubgroup 2)
        (spechtModuleℂ (hookPartition 4 k)) hφirr
      rw [branchingCoeff_sylowTwoPow_four_degTwo k (by rcases hk with rfl | rfl <;> decide),
        ite_eq_left (by rcases hk with rfl | rfl <;> simp), Nat.cast_one,
        ← Nat.card_congr (sylowTwoPowMulEquiv 2).toEquiv,
        ← Fintype.sum_equiv (sylowTwoPowMulEquiv 2).toEquiv
          (fun w : sylowTwoPowGroup 2 ↦ (spechtModuleℂ (hookPartition 4 k)).character
            (TauCeti.PermutationWreathProduct.iteratedCyclicWreathToPerm 2 2 w) *
              sylowFourDegTwoCharGroup w⁻¹) _ fun w ↦ by
            change _ = (spechtModuleℂ (hookPartition 4 k)).character
              (TauCeti.PermutationWreathProduct.iteratedCyclicWreathToPerm 2 2 w) *
              sylowFourDegTwoCharGroup ((sylowTwoPowMulEquiv 2).symm ((sylowTwoPowMulEquiv 2 w)⁻¹))
            rw [← map_inv, MulEquiv.symm_apply_apply]] at hcast
      have hne0 : (Nat.card (sylowTwoPowGroup 2) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
      calc _ = (Nat.card (sylowTwoPowGroup 2) : ℂ) *
            ((Nat.card (sylowTwoPowGroup 2) : ℂ)⁻¹ * _) := by field_simp
        _ = (Nat.card (sylowTwoPowGroup 2) : ℂ) * 1 := by rw [← hcast]
        _ = _ := mul_one _
    dsimp only [χ₁, χ₂]
    rw [hsum_k 1 (by simp), hsum_k 2 (by simp), show Nat.card W3 = Nat.card (sylowTwoPowGroup 3)
      from rfl, natCard_sylowTwoPowGroup 3, natCard_sylowTwoPowGroup 2]
    norm_num
  have hEeq : (E ∘ (sylowTwoPowMulEquiv 3).symm) ∘ (sylowTwoPowMulEquiv 3) = E :=
    funext fun w ↦ congrArg E ((sylowTwoPowMulEquiv 3).symm_apply_apply w)
  have hθeq : (((θ ∘ eW.symm) ∘ Subgroup.inclusion hle_PW) ∘ sylowTwoPowMulEquiv 3) = θP :=
    funext fun w ↦ by
      have hw : Subgroup.inclusion hle_PW (sylowTwoPowMulEquiv 3 w) = eW (sylowEightToW4 w) :=
        Subtype.ext (w4ToPerm_sylowEightToW4 w).symm
      change θ (eW.symm (Subgroup.inclusion hle_PW (sylowTwoPowMulEquiv 3 w))) =
        θ (sylowEightToW4 w)
      rw [hw, MulEquiv.symm_apply_apply]
  change (E ∘ (sylowTwoPowMulEquiv 3).symm) ∘ (sylowTwoPowMulEquiv 3) ∈ _
  rw [hEeq, hθeq]
  exact hmem

/-- Example 5.1 ($n = 8$): $\mathrm{cd}(P_8) = \{1, 2, 4\}$. -/
theorem characterDegrees_sylowTwo_eight (P : Sylow 2 (Equiv.Perm (Fin 8))) :
    characterDegrees P = {1, 2, 4} := by
  rw [characterDegrees_sylowTwo_eq 8 P, show alphaNat 8 = 2 from alphaNat_twoPow 3]
  ext d; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨j, hj, hd⟩ ↦ by rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
      simp [hd], fun h ↦ by rcases h with hd | hd | hd
                            · exact ⟨0, by omega, by simpa using hd⟩
                            · exact ⟨1, by omega, by simpa using hd⟩
                            · exact ⟨2, le_rfl, by simpa using hd⟩⟩

/-- Example 5.1 ($n = 8$): $\mathcal{H}_8^0 = \bar{\mathcal{B}}_8(8)$. -/
theorem hookDegreeSet_eight_zero (P : Sylow 2 (Equiv.Perm (Fin 8))) :
    hookDegreeSet P 0 = hookBox 8 8 := hookDegreeSet_zero (by decide) P

/-- Example 5.1 ($n = 8$): $\mathcal{H}_8^1 = \bar{\mathcal{B}}_8(7)$. -/
theorem hookDegreeSet_eight_one (P : Sylow 2 (Equiv.Perm (Fin 8))) :
    hookDegreeSet P 1 = hookBox 8 7 := hookDegreeSet_twoPow_one (n := 3) (by decide) P

private noncomputable def degFourIndChar (a : ℕ) : sylowTwoPowSubgroup 3 → ℂ :=
  wreathIndChar (G := sylowTwoPowGroup 2)
    (wreathLinearCharGroup 2 (hookLinearSeq 2 a)) sylowFourDegTwoCharGroup ∘
    (sylowTwoPowMulEquiv 3).symm

private noncomputable def degFourExtChar (b : ZMod 2) : sylowTwoPowSubgroup 3 → ℂ :=
  wreathExtendChar (G := sylowTwoPowGroup 2) (H := Multiplicative (ZMod 2)) (X := ZMod 2)
    sylowFourDegTwoCharGroup (phiTwo b) ∘ (sylowTwoPowMulEquiv 3).symm

private theorem degFourIndChar_apply_one (a : ℕ) : degFourIndChar a 1 = (2 ^ 2 : ℂ) := by
  change wreathIndChar (G := sylowTwoPowGroup 2) _ _ ((sylowTwoPowMulEquiv 3).symm 1) = _
  rw [map_one, wreathIndChar_twoPow_apply_one (n := 2) rfl, wreathLinearCharGroup_apply_one,
    sylowFourDegTwoCharGroup_apply_one]; norm_num

private theorem degFourExtChar_apply_one (b : ZMod 2) : degFourExtChar b 1 = (2 ^ 2 : ℂ) := by
  change wreathExtendChar (G := sylowTwoPowGroup 2) (H := Multiplicative (ZMod 2)) (X := ZMod 2)
    _ _ ((sylowTwoPowMulEquiv 3).symm 1) = _
  rw [map_one, wreathExtendChar_twoPow_apply_one (n := 2) (phiTwo_mem_irreducibleCharacters b) rfl,
    sylowFourDegTwoCharGroup_apply_one]

private theorem degFourIndChar_injOn {a₁ a₂ : ℕ} (h₁ : a₁ < 4) (h₂ : a₂ < 4)
    (heq : degFourIndChar a₁ = degFourIndChar a₂) : a₁ = a₂ := by
  have hgrp := eq_of_comp_sylowTwoPowMulEquiv_symm heq
  rcases (wreathIndChar_eq_iff (G := sylowTwoPowGroup 2)
      (wreathLinearCharGroup_mem_irreducibleCharacters 2 _)
      sylowFourDegTwoCharGroup_mem_irreducibleCharacters
      (wreathLinearCharGroup_mem_irreducibleCharacters 2 _)
      sylowFourDegTwoCharGroup_mem_irreducibleCharacters).mp hgrp with ⟨h, _⟩ | ⟨h, _⟩
  · exact hookLinearSeq_injOn 2 h₁ h₂ (wreathLinearCharGroup_injective 2 h)
  · have := congrFun h 1
    rw [wreathLinearCharGroup_apply_one, sylowFourDegTwoCharGroup_apply_one] at this
    norm_num at this

private theorem degFourExtChar_injective : Function.Injective degFourExtChar := fun b₁ b₂ h ↦
  phiTwo_injective <| (wreathExtendChar_eq_iff (G := sylowTwoPowGroup 2)
    sylowFourDegTwoCharGroup_mem_irreducibleCharacters
    (phiTwo_mem_irreducibleCharacters b₁) (phiTwo_mem_irreducibleCharacters b₂)).mp
      (eq_of_comp_sylowTwoPowMulEquiv_symm h)

private theorem degFourExtChar_ne_degFourIndChar (b : ZMod 2) (a : ℕ) :
    degFourExtChar b ≠ degFourIndChar a := fun h ↦ by
  have hne : wreathLinearCharGroup 2 (hookLinearSeq 2 a) ≠ sylowFourDegTwoCharGroup := fun he ↦ by
    have := congrFun he 1
    rw [wreathLinearCharGroup_apply_one, sylowFourDegTwoCharGroup_apply_one] at this
    norm_num at this
  exact wreathExtendChar_ne_wreathIndChar (G := sylowTwoPowGroup 2)
    sylowFourDegTwoCharGroup_mem_irreducibleCharacters (phiTwo_mem_irreducibleCharacters b)
    (wreathLinearCharGroup_mem_irreducibleCharacters 2 _)
    sylowFourDegTwoCharGroup_mem_irreducibleCharacters hne
    (eq_of_comp_sylowTwoPowMulEquiv_symm h)

private theorem eq_degFourIndChar_or_degFourExtChar {φ : sylowTwoPowSubgroup 3 → ℂ}
    (hφ : φ ∈ irreducibleCharacters ℂ (sylowTwoPowSubgroup 3)) (hdeg : φ 1 = (2 ^ 2 : ℂ)) :
    (∃ a < 4, φ = degFourIndChar a) ∨ (∃ b : ZMod 2, φ = degFourExtChar b) := by
  let θ : sylowTwoPowGroup 3 → ℂ := φ ∘ sylowTwoPowMulEquiv 3
  have hθdeg : θ 1 = 4 := by
    have h : θ 1 = (2 ^ 2 : ℂ) := by simpa [θ] using hdeg
    rw [h]; norm_num
  have hθcomp : θ ∘ (sylowTwoPowMulEquiv 3).symm = φ :=
    funext fun y ↦ congrArg φ ((sylowTwoPowMulEquiv 3).apply_symm_apply y)
  have hθ' : (θ : TauCeti.PermutationWreathProduct (sylowTwoPowGroup 2)
      (Multiplicative (ZMod 2)) (ZMod 2) → ℂ) ∈ _ :=
    comp_mem_irreducibleCharacters_of_mulEquiv (sylowTwoPowMulEquiv 3) hφ
  have hcd4 : ∀ {ψ : sylowTwoPowGroup 2 → ℂ},
      ψ ∈ irreducibleCharacters ℂ (sylowTwoPowGroup 2) → ψ 1 = 1 ∨ ψ 1 = 2 := fun {ψ} hψ ↦ by
    obtain ⟨d, _, hd⟩ := exists_pos_degree_of_mem_irreducibleCharacters hψ
    have hmem : d ∈ characterDegrees (sylowTwoPowGroup 2) := ⟨ψ, hψ, hd⟩
    rw [characterDegrees_sylowTwoPowGroup_eq 2, alphaTwoPow_two] at hmem
    obtain ⟨j, hj, rfl⟩ := hmem
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> [left; right] <;> simpa using hd
  rcases (mem_irreducibleCharacters_cyclicWreath_two_iff (G := sylowTwoPowGroup 2)).mp hθ' with
    ⟨ψ, hψ, α, hα, heq⟩ | ⟨ψ₁, hψ₁, ψ₂, hψ₂, hne, heq⟩
  · rcases hcd4 hψ with h1 | h2
    · rw [wreathExtendChar_twoPow_apply_one hα heq, h1] at hθdeg; norm_num at hθdeg
    · have hψeq := eq_sylowFourDegTwoCharGroup_of_apply_one_eq_two hψ h2
      rcases mem_irreducibleCharacters_zmodTwo_iff.mp hα with rfl | rfl
      · exact Or.inr ⟨0, hθcomp.symm.trans (congrArg (· ∘ _) (by rw [heq, hψeq]))⟩
      · exact Or.inr ⟨1, hθcomp.symm.trans (congrArg (· ∘ _) (by rw [heq, hψeq]))⟩
  · rcases hcd4 hψ₁ with h1 | h1 <;> rcases hcd4 hψ₂ with h2 | h2
    · rw [wreathIndChar_twoPow_apply_one heq, h1, h2] at hθdeg; norm_num at hθdeg
    · obtain ⟨a, ha, rfl⟩ := exists_hookLinear_of_linear_sylowTwoPowGroup hψ₁ h1
      exact Or.inl ⟨a, ha, hθcomp.symm.trans (congrArg (· ∘ _)
        (by rw [heq, eq_sylowFourDegTwoCharGroup_of_apply_one_eq_two hψ₂ h2]))⟩
    · obtain ⟨a, ha, rfl⟩ := exists_hookLinear_of_linear_sylowTwoPowGroup hψ₂ h2
      exact Or.inl ⟨a, ha, hθcomp.symm.trans (congrArg (· ∘ _) (by
        rw [heq, eq_sylowFourDegTwoCharGroup_of_apply_one_eq_two hψ₁ h1,
          wreathIndChar_symm (G := sylowTwoPowGroup 2)
            sylowFourDegTwoCharGroup_mem_irreducibleCharacters
            (wreathLinearCharGroup_mem_irreducibleCharacters 2 (hookLinearSeq 2 a))]))⟩
    · exact absurd ((eq_sylowFourDegTwoCharGroup_of_apply_one_eq_two hψ₁ h1).trans
        (eq_sylowFourDegTwoCharGroup_of_apply_one_eq_two hψ₂ h2).symm) hne

private theorem degFourIndChar_mem_eight_iff {x a : ℕ} (hx : x < 8) (ha : a < 4) :
    degFourIndChar a ∈ sylowConstituentsOfTwoPowDeg (sylowTwoPow 3) (hookPartition 8 x) 2 ↔
      a + 1 = x ∨ a + 2 = x ∨ a + 3 = x := by
  let _ : Fintype (sylowTwoPowSubgroup 2) := Fintype.ofFinite _
  let _ : Fintype (sylowTwoPowSubgroup 3) := Fintype.ofFinite _
  have hne : wreathLinearCharGroup 2 (hookLinearSeq 2 a) ≠ sylowFourDegTwoCharGroup := fun h ↦ by
    have h1 := congrFun h 1
    rw [wreathLinearCharGroup_apply_one, sylowFourDegTwoCharGroup_apply_one] at h1; norm_num at h1
  rw [mem_sylowConstituents_twoPow_iff, and_iff_left (degFourIndChar_apply_one a)]
  have hbridge := wreathIndChar_mem_irreducibleConstituents_sylowTwoPow_hook_iff (n := 2)
    (lam := hookPartition (2 ^ 3) x) (hookPartition_mem_hookPartitions hx)
    (wreathLinearCharGroup_mem_irreducibleCharacters 2 (hookLinearSeq 2 a))
    sylowFourDegTwoCharGroup_mem_irreducibleCharacters hne
  change (wreathIndChar (G := sylowTwoPowGroup 2)
      (wreathLinearCharGroup 2 (hookLinearSeq 2 a)) sylowFourDegTwoCharGroup ∘
      (sylowTwoPowMulEquiv (2 + 1)).symm) ∈
    irreducibleConstituents ℂ ((sylowTwoPowSubgroup (2 + 1)).resFDRep
      (spechtModuleℂ (hookPartition (2 ^ 3) x))).character ↔ _
  rw [hbridge]
  constructor
  · rintro ⟨μ₁, hμ₁, μ₂, hμ₂, hlr, hc₁, hc₂⟩
    obtain ⟨c₁, hc₁lt, rfl⟩ := (mem_hookPartitions_iff_exists_hookPartition (by decide)).mp hμ₁
    obtain ⟨c₂, hc₂lt, rfl⟩ := (mem_hookPartitions_iff_exists_hookPartition (by decide)).mp hμ₂
    have hac₁ : a = c₁ := uniqueLinearHookChar_injOn 2 ha hc₁lt <|
      ((uniqueLinearConstituent_sylowTwoPow_hookPartition 2 hc₁lt).1 _
        (uniqueLinearHookChar_mem_linearCharacters 2 a)).mp hc₁
    have hc₂12 : c₂ = 1 ∨ c₂ = 2 := by
      have hbc := branchingCoeff_sylowTwoPow_four_degTwo c₂ hc₂lt
      by_contra hnot; rw [ite_eq_right hnot] at hbc
      exact (branchingCoeff_ne_zero_iff _ _ _).mpr hc₂ hbc
    subst hac₁
    rw [equivCast_hookPartition' (two_pow_succ_eq_add' 2),
      littlewoodRichardsonCoeff_hookPartition (a := 2 ^ 2) (b := 2 ^ 2) (by omega) ha hc₂lt] at hlr
    have hsum : a + c₂ = x ∨ a + c₂ + 1 = x := by
      by_contra hnot; rw [ite_eq_right hnot] at hlr; exact hlr rfl
    rcases hc₂12 with rfl | rfl <;> omega
  · intro h
    obtain ⟨c₂, hc₂12, hsum⟩ : ∃ c₂, (c₂ = 1 ∨ c₂ = 2) ∧ (a + c₂ = x ∨ a + c₂ + 1 = x) := by
      rcases h with h1 | h2 | h3
      · exact ⟨1, Or.inl rfl, Or.inl h1⟩
      · exact ⟨1, Or.inl rfl, Or.inr h2⟩
      · exact ⟨2, Or.inr rfl, Or.inr h3⟩
    have hc₂lt : c₂ < 2 ^ 2 := by rcases hc₂12 with rfl | rfl <;> decide
    refine ⟨hookPartition (2 ^ 2) a, hookPartition_mem_hookPartitions ha,
      hookPartition (2 ^ 2) c₂, hookPartition_mem_hookPartitions hc₂lt, ?_, ?_, ?_⟩
    · rw [equivCast_hookPartition' (two_pow_succ_eq_add' 2),
        littlewoodRichardsonCoeff_hookPartition (a := 2 ^ 2) (b := 2 ^ 2) (by omega) ha hc₂lt,
        ite_eq_left hsum]
      exact one_ne_zero
    · exact ((uniqueLinearConstituent_sylowTwoPow_hookPartition 2 ha).1 _
        (uniqueLinearHookChar_mem_linearCharacters 2 a)).mpr rfl
    · rw [← branchingCoeff_ne_zero_iff]
      change branchingCoeff (sylowTwoPowSubgroup 2) (spechtModuleℂ (hookPartition 4 c₂))
        sylowFourDegTwoChar ≠ 0
      rw [branchingCoeff_sylowTwoPow_four_degTwo c₂ hc₂lt, ite_eq_left hc₂12]; exact one_ne_zero

private theorem hookOneConstituent_three_two_eq :
    hookOneConstituent 3 2 = degFourIndChar 0 := by
  have h1 := eq_sylowFourDegTwoCharGroup_of_apply_one_eq_two
    (hookOneConstituentGroup_mem_irreducibleCharacters 2 1) (by simp)
  have h0 : wreathLinearCharGroup 2 (hookLinearSeq 2 0) = 1 := by
    rw [show hookLinearSeq 2 0 = fun _ ↦ 0 from funext fun i ↦ by fin_cases i <;> decide,
      wreathLinearCharGroup_zero_seq' 2]
  funext x
  change wreathIndChar (G := sylowTwoPowGroup 2) 1 (hookOneConstituentGroup 2 1) _ =
    wreathIndChar (G := sylowTwoPowGroup 2)
      (wreathLinearCharGroup 2 (hookLinearSeq 2 0)) sylowFourDegTwoCharGroup _
  rw [h0, h1]

private theorem branchingCoeff_degFourExt_sum_eight (x : ℕ) (hx : x < 8) :
    branchingCoeff (sylowTwoPowSubgroup 3) (spechtModuleℂ (hookPartition 8 x)) (degFourExtChar 0) +
      branchingCoeff (sylowTwoPowSubgroup 3) (spechtModuleℂ (hookPartition 8 x))
        (degFourExtChar 1) =
      (if 2 = x ∨ 3 = x then 1 else 0) + (if 3 = x ∨ 4 = x then 2 else 0) +
        (if 4 = x ∨ 5 = x then 1 else 0) := by
  classical
  let h1 : (2 ^ 2).Partition := hookPartition (2 ^ 2) 1
  let h2 : (2 ^ 2).Partition := hookPartition (2 ^ 2) 2
  have h12ne : h1 ≠ h2 := fun h ↦ by
    have := hookPartition_injective (n := 2 ^ 2) (by decide) (by decide) h; omega
  have hbc : ∀ μ : (2 ^ 2).Partition, μ ∈ hookPartitions (2 ^ 2) →
      branchingCoeff (sylowTwoPowSubgroup 2) (spechtModuleℂ μ)
        (fun y ↦ sylowFourDegTwoCharGroup ((sylowTwoPowMulEquiv 2).symm y)) =
        if μ = h1 ∨ μ = h2 then 1 else 0 := fun μ hhook ↦ by
    obtain ⟨a, ha, rfl⟩ := (mem_hookPartitions_iff_exists_hookPartition (by decide)).mp hhook
    change branchingCoeff (sylowTwoPowSubgroup 2) (spechtModuleℂ (hookPartition 4 a))
      sylowFourDegTwoChar = _
    rw [branchingCoeff_sylowTwoPow_four_degTwo a ha]
    by_cases h12 : a = 1 ∨ a = 2
    · rw [ite_eq_left h12,
        ite_eq_left (h12.imp (fun h ↦ by subst h; rfl) (fun h ↦ by subst h; rfl))]
    · rw [ite_eq_right h12, ite_eq_right]
      rintro (h | h) <;> [exact h12 (Or.inl (hookPartition_injective ha (by decide) h));
        exact h12 (Or.inr (hookPartition_injective ha (by decide) h))]
  have hterm : ∀ μ ν : (2 ^ 2).Partition,
      littlewoodRichardsonCoeff μ ν
          (Equiv.cast (congrArg Nat.Partition (two_pow_succ_eq_add' 2)) (hookPartition (2 ^ 3) x)) *
        branchingCoeff (sylowTwoPowSubgroup 2) (spechtModuleℂ μ)
          (fun y ↦ sylowFourDegTwoCharGroup ((sylowTwoPowMulEquiv 2).symm y)) *
        branchingCoeff (sylowTwoPowSubgroup 2) (spechtModuleℂ ν)
          (fun y ↦ sylowFourDegTwoCharGroup ((sylowTwoPowMulEquiv 2).symm y)) =
      if (μ = h1 ∨ μ = h2) ∧ (ν = h1 ∨ ν = h2) then
        littlewoodRichardsonCoeff μ ν (hookPartition (2 ^ 2 + 2 ^ 2) x) else 0 := fun μ ν ↦ by
    rw [equivCast_hookPartition' (two_pow_succ_eq_add' 2)]
    by_cases hlr : littlewoodRichardsonCoeff μ ν (hookPartition (2 ^ 2 + 2 ^ 2) x) = 0
    · rw [hlr]; simp
    · obtain ⟨hμh, hνh⟩ := mem_hookPartitions_of_littlewoodRichardsonCoeff_ne_zero
        (hookPartition_mem_hookPartitions (by omega : x < 2 ^ 2 + 2 ^ 2)) hlr
      rw [hbc μ hμh, hbc ν hνh]
      by_cases hm : μ = h1 ∨ μ = h2 <;> by_cases hn : ν = h1 ∨ ν = h2 <;> simp [hm, hn]
  have hpair_sum : ∀ f : (2 ^ 2).Partition → ℕ,
      (∑ μ ∈ (Finset.univ : Finset (2 ^ 2).Partition), if μ = h1 ∨ μ = h2 then f μ else 0) =
        f h1 + f h2 := fun f ↦ by
    rw [← Finset.sum_subset (Finset.subset_univ ({h1, h2} : Finset (2 ^ 2).Partition))
      fun μ _ hμ ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hμ
        exact ite_eq_right (not_or.mpr hμ), Finset.sum_pair h12ne]
    simp
  change branchingCoeff (sylowTwoPowSubgroup 3) (spechtModuleℂ (hookPartition (2 ^ 3) x))
      (fun y ↦ wreathExtendChar (G := sylowTwoPowGroup 2) (H := Multiplicative (ZMod 2))
        (X := ZMod 2) sylowFourDegTwoCharGroup (phiTwo 0) ((sylowTwoPowMulEquiv 3).symm y)) +
    branchingCoeff (sylowTwoPowSubgroup 3) (spechtModuleℂ (hookPartition (2 ^ 3) x))
      (fun y ↦ wreathExtendChar (G := sylowTwoPowGroup 2) (H := Multiplicative (ZMod 2))
        (X := ZMod 2) sylowFourDegTwoCharGroup (phiTwo 1) ((sylowTwoPowMulEquiv 3).symm y)) = _
  rw [branchingCoeff_sylowTwoPow_wreathExtend_sum 2 (hookPartition (2 ^ 3) x)
    sylowFourDegTwoCharGroup_mem_irreducibleCharacters]
  simp_rw [hterm, show ∀ μ : (2 ^ 2).Partition,
    (∑ ν : (2 ^ 2).Partition, if (μ = h1 ∨ μ = h2) ∧ (ν = h1 ∨ ν = h2) then
      littlewoodRichardsonCoeff μ ν (hookPartition (2 ^ 2 + 2 ^ 2) x) else 0) =
    if μ = h1 ∨ μ = h2 then littlewoodRichardsonCoeff μ h1 (hookPartition (2 ^ 2 + 2 ^ 2) x) +
      littlewoodRichardsonCoeff μ h2 (hookPartition (2 ^ 2 + 2 ^ 2) x) else 0 from fun μ ↦ by
    by_cases hm : μ = h1 ∨ μ = h2
    · simp only [hm, true_and, ite_true]; exact hpair_sum _
    · simp [hm]]
  rw [hpair_sum]
  simp only [h1, h2]
  rw [littlewoodRichardsonCoeff_hookPartition (by omega) (by decide) (by decide),
    littlewoodRichardsonCoeff_hookPartition (by omega) (by decide) (by decide),
    littlewoodRichardsonCoeff_hookPartition (by omega) (by decide) (by decide),
    littlewoodRichardsonCoeff_hookPartition (by omega) (by decide) (by decide)]
  split_ifs <;> omega

/-- Example 5.1 ($n = 8$): $\mathcal{H}_8^2 = \bar{\mathcal{B}}_8(7)$. -/
theorem hookDegreeSet_eight_two (P : Sylow 2 (Equiv.Perm (Fin 8))) :
    hookDegreeSet P 2 = hookBox 8 7 := by
  rw [hookDegreeSet_eq P (sylowTwoPow 3)]
  refine Set.Subset.antisymm (hookDegreeSet_subset_hookBox_sub_one (by decide) (by decide) _)
    fun lam hlam ↦ ?_
  obtain ⟨x, hx, rfl⟩ := (mem_hookPartitions_iff_exists_hookPartition (by decide)).mp
    (mem_hookBox_iff.mp hlam).2
  have hxb := (hookPartition_mem_hookBox_iff hx).mp hlam
  have hmem : ∀ y, y = 1 ∨ y = 2 ∨ y = 3 →
      hookPartition 8 y ∈ hookDegreeSet (sylowTwoPow 3) 2 := fun y hy ↦
    (mem_hookDegreeSet_iff_nonempty _).mpr ⟨hookPartition_mem_hookPartitions (by omega),
      degFourIndChar 0, (degFourIndChar_mem_eight_iff (by omega) (by decide)).mpr (by omega)⟩
  rcases (by omega : (x = 1 ∨ x = 2 ∨ x = 3) ∨ (7 - x = 1 ∨ 7 - x = 2 ∨ 7 - x = 3)) with h | h
  · exact hmem x h
  · rw [← conj_mem_hookDegreeSet_iff, hookPartition_conjugate hx]; exact hmem (7 - x) h

/-- The unique degree-$4$ irreducible constituent of $\chi^{(7, 1)}\downarrow_{P_8}$ is
`hookOneConstituent 3 2`. -/
theorem sylowConstituentsOfTwoPowDeg_eight_one_two_eq :
    sylowConstituentsOfTwoPowDeg (sylowTwoPow 3) (hookPartition 8 1) 2 =
      {hookOneConstituent 3 2} := by
  let _ : Fintype (sylowTwoPowSubgroup 3) := Fintype.ofFinite _
  ext φ
  change φ ∈ sylowConstituentsOfTwoPowDeg (sylowTwoPow 3) (hookPartition 8 1) 2 ↔
    φ = hookOneConstituent 3 2
  rw [hookOneConstituent_three_two_eq]
  constructor
  · intro hφ
    obtain ⟨hconst, hdeg⟩ := mem_sylowConstituents_twoPow_iff.mp hφ
    rcases eq_degFourIndChar_or_degFourExtChar
        (TauCeti.irreducibleConstituents_subset_irreducibleCharacters _ hconst) hdeg with
      ⟨a, ha, rfl⟩ | ⟨b, rfl⟩
    · have hmem := (degFourIndChar_mem_eight_iff (by decide) ha).mp hφ; rw [show a = 0 by omega]
    · have hsum := branchingCoeff_degFourExt_sum_eight 1 (by decide)
      simp only [show ¬(2 = 1 ∨ 3 = 1) by decide, show ¬(3 = 1 ∨ 4 = 1) by decide,
        show ¬(4 = 1 ∨ 5 = 1) by decide, ite_false, add_zero] at hsum
      have hne := (branchingCoeff_ne_zero_iff _ _ _).mpr hconst
      rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) b with rfl | rfl <;> omega
  · rintro rfl; exact (degFourIndChar_mem_eight_iff (by decide) (by decide)).mpr (by omega)

/-- The unique degree-$4$ irreducible constituent `hookOneConstituent 3 2` of
$\chi^{(7, 1)}\downarrow_{P_8}$ also occurs in $\chi^{(6, 1^2)}\downarrow_{P_8}$. -/
theorem hookOneConstituent_three_two_mem_eight_two :
    hookOneConstituent 3 2 ∈
      sylowConstituentsOfTwoPowDeg (sylowTwoPow 3) (hookPartition 8 2) 2 := by
  rw [hookOneConstituent_three_two_eq]
  exact (degFourIndChar_mem_eight_iff (by decide) (by decide)).mpr (by omega)

/-- For every Sylow $2$-subgroup $P$ of $\mathfrak{S}_8$, the unique degree-$4$ constituent of
$\chi^{(7, 1)}\downarrow_P$ lies in the degree-$4$ constituents of
$\chi^{(6, 1^2)}\downarrow_P$. -/
theorem sylowConstituentsOfTwoPowDeg_eight_one_subset_eight_two
    (P : Sylow 2 (Equiv.Perm (Fin 8))) :
    sylowConstituentsOfTwoPowDeg P (hookPartition 8 1) 2 ⊆
      sylowConstituentsOfTwoPowDeg P (hookPartition 8 2) 2 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fintype P.toSubgroup := Fintype.ofFinite _
  let _ : Fintype (sylowTwoPow 3).toSubgroup := Fintype.ofFinite _
  obtain ⟨g, e, hcoe, _⟩ := exists_conj_mulEquiv_sylow P (sylowTwoPow 3)
  intro φ hφ
  obtain ⟨hconst, hdeg⟩ := (mem_sylowConstituentsOfTwoPowDeg_iff P).mp hφ
  have hcomp : (φ ∘ e.symm) ∘ e = φ := funext fun x ↦ congrArg φ (e.symm_apply_apply x)
  have hconj : ∀ lam : (8 : ℕ).Partition,
      branchingCoeff P.toSubgroup (spechtModuleℂ lam) φ =
        branchingCoeff (sylowTwoPow 3).toSubgroup (spechtModuleℂ lam) (φ ∘ e.symm) := fun lam ↦ by
    have h := branchingCoeff_conj_mulEquiv e g hcoe (spechtModuleℂ lam) (φ ∘ e.symm)
    rwa [hcomp] at h
  have hmem1 : (φ ∘ e.symm) ∈
      sylowConstituentsOfTwoPowDeg (sylowTwoPow 3) (hookPartition 8 1) 2 :=
    (mem_sylowConstituentsOfTwoPowDeg_iff (sylowTwoPow 3)).mpr
      ⟨(branchingCoeff_ne_zero_iff _ _ _).mp (hconj _ ▸ (branchingCoeff_ne_zero_iff _ _ _).mpr
        hconst), by change φ (e.symm 1) = _; rw [map_one, hdeg]⟩
  rw [sylowConstituentsOfTwoPowDeg_eight_one_two_eq] at hmem1
  have hmem2 : (φ ∘ e.symm) ∈
      sylowConstituentsOfTwoPowDeg (sylowTwoPow 3) (hookPartition 8 2) 2 :=
    (show (φ ∘ e.symm) = hookOneConstituent 3 2 from hmem1) ▸
      hookOneConstituent_three_two_mem_eight_two
  exact (mem_sylowConstituentsOfTwoPowDeg_iff P).mpr
    ⟨(branchingCoeff_ne_zero_iff _ _ _).mp (hconj _ ▸ (branchingCoeff_ne_zero_iff _ _ _).mpr
      ((mem_sylowConstituentsOfTwoPowDeg_iff (sylowTwoPow 3)).mp hmem2).1), hdeg⟩

private theorem degFourIndChar_ne {a₁ a₂ : ℕ} (h₁ : a₁ < 4) (h₂ : a₂ < 4) (hne : a₁ ≠ a₂) :
    degFourIndChar a₁ ≠ degFourIndChar a₂ := fun h ↦ hne (degFourIndChar_injOn h₁ h₂ h)

private noncomputable def sylowEightDegFour (x : ℕ) : Set (sylowTwoPowSubgroup 3 → ℂ) :=
  sylowConstituentsOfTwoPowDeg (sylowTwoPow 3) (hookPartition 8 x) 2

private theorem exists_sylowConstituents_eight_two_degFour_eq :
    ∃ b₀ : ZMod 2,
      sylowEightDegFour 2 = {degFourIndChar 0, degFourIndChar 1, degFourExtChar b₀} := by
  let _ : Fintype (sylowTwoPowSubgroup 3) := Fintype.ofFinite _
  let c : ZMod 2 → ℕ := fun b ↦
    branchingCoeff (sylowTwoPowSubgroup 3) (spechtModuleℂ (hookPartition 8 2)) (degFourExtChar b)
  have hsum1 : c 0 + c 1 = 1 := by
    dsimp only [c]; rw [branchingCoeff_degFourExt_sum_eight 2 (by decide)]; decide
  obtain ⟨b₀, hb₀pos, hb₀other⟩ : ∃ b₀ : ZMod 2, c b₀ ≠ 0 ∧ ∀ b : ZMod 2, b ≠ b₀ → c b = 0 := by
    rcases (by omega : (c 0 = 1 ∧ c 1 = 0) ∨ (c 0 = 0 ∧ c 1 = 1)) with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact ⟨0, by omega, fun b hb ↦ by fin_cases b <;> [exact absurd rfl hb; exact h1]⟩
    · exact ⟨1, by omega, fun b hb ↦ by fin_cases b <;> [exact h0; exact absurd rfl hb]⟩
  refine ⟨b₀, ?_⟩
  ext φ; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hφ
    obtain ⟨hconst, hdeg⟩ := mem_sylowConstituents_twoPow_iff.mp hφ
    rcases eq_degFourIndChar_or_degFourExtChar
        (TauCeti.irreducibleConstituents_subset_irreducibleCharacters _ hconst) hdeg with
      ⟨a, ha, rfl⟩ | ⟨b, rfl⟩
    · have hmem := (degFourIndChar_mem_eight_iff (by decide) ha).mp hφ
      rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;> simp
    · right; right
      have hne := (branchingCoeff_ne_zero_iff _ _ _).mpr hconst
      by_contra hbb₀; exact hne (hb₀other b fun h ↦ hbb₀ (congrArg degFourExtChar h))
  · rintro (rfl | rfl | rfl)
    · exact (degFourIndChar_mem_eight_iff (by decide) (by decide)).mpr (by omega)
    · exact (degFourIndChar_mem_eight_iff (by decide) (by decide)).mpr (by omega)
    · exact mem_sylowConstituents_twoPow_iff.mpr
        ⟨(branchingCoeff_ne_zero_iff _ _ _).mp hb₀pos, degFourExtChar_apply_one b₀⟩

/-- Example 5.1 ($n = 8$, `main.tex:385`): $\chi^{(6, 1^2)}\downarrow_P$ has $1$ linear
constituent, $2$ distinct irreducible constituents of degree $2$, and $3$ distinct irreducible
constituents of degree $4$. -/
theorem natCard_sylowConstituents_eight_two (P : Sylow 2 (Equiv.Perm (Fin 8))) :
    Nat.card (sylowConstituentsOfTwoPowDeg P (hookPartition 8 2) 0) = 1 ∧
      Nat.card (sylowConstituentsOfTwoPowDeg P (hookPartition 8 2) 1) = 2 ∧
      Nat.card (sylowConstituentsOfTwoPowDeg P (hookPartition 8 2) 2) = 3 := by
  refine ⟨natCard_sylowConstituentsOfTwoPowDeg_zero (n := 3) P (by decide), ?_, ?_⟩
  · simpa [degTwoConstituentCount_def] using
      degTwoConstituentCount_eq_min (n := 3) (by decide) P (x := 2) (by decide)
  · rw [natCard_sylowConstituentsOfTwoPowDeg_eq P (sylowTwoPow 3)]
    obtain ⟨b₀, hset⟩ := exists_sylowConstituents_eight_two_degFour_eq
    have h01 := degFourIndChar_ne (by decide) (by decide) (by decide : 0 ≠ 1)
    have h0e := (degFourExtChar_ne_degFourIndChar b₀ 0).symm
    have h1e := (degFourExtChar_ne_degFourIndChar b₀ 1).symm
    change Nat.card (sylowEightDegFour 2) = 3
    rw [hset, Nat.card_coe_set_eq, Set.ncard_insert_of_notMem (by simp [h01, h0e]),
      Set.ncard_insert_of_notMem (by simp [h1e]), Set.ncard_singleton]

/-- On `sylowTwoPow 3`, removing `hookOneConstituent 3 2` (the unique degree-$4$ constituent of
$\chi^{(7, 1)}\downarrow_{P_8}$) from the degree-$4$ constituents of
$\chi^{(6, 1^2)}\downarrow_{P_8}$ leaves exactly $2$ distinct degree-$4$ constituents. -/
theorem natCard_sylowConstituents_eight_two_sdiff_one :
    Nat.card ((sylowConstituentsOfTwoPowDeg (sylowTwoPow 3) (hookPartition 8 2) 2 \
      {hookOneConstituent 3 2} : Set (sylowTwoPowSubgroup 3 → ℂ))) = 2 := by
  obtain ⟨b₀, hset⟩ := exists_sylowConstituents_eight_two_degFour_eq
  have h01 := degFourIndChar_ne (by decide) (by decide) (by decide : 0 ≠ 1)
  have h0e := (degFourExtChar_ne_degFourIndChar b₀ 0).symm
  have h1e := (degFourExtChar_ne_degFourIndChar b₀ 1).symm
  have hdiff : sylowEightDegFour 2 \ {hookOneConstituent 3 2} =
      {degFourIndChar 1, degFourExtChar b₀} := by
    rw [hset, hookOneConstituent_three_two_eq]
    ext φ; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl | rfl, hne⟩
      · exact absurd rfl hne
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), h01.symm⟩
      · exact ⟨Or.inr (Or.inr rfl), h0e.symm⟩
  change Nat.card (↥(sylowEightDegFour 2 \ {hookOneConstituent 3 2})) = 2
  rw [hdiff, Nat.card_coe_set_eq, Set.ncard_insert_of_notMem (by simp [h1e]), Set.ncard_singleton]

/-- Example 5.1 ($n = 8$, `main.tex:385`): $\chi^{(5, 1^3)}\downarrow_P$ has $1$ linear
constituent, $3$ distinct irreducible constituents of degree $2$, and $5$ distinct irreducible
constituents of degree $4$. -/
theorem natCard_sylowConstituents_eight_three (P : Sylow 2 (Equiv.Perm (Fin 8))) :
    Nat.card (sylowConstituentsOfTwoPowDeg P (hookPartition 8 3) 0) = 1 ∧
      Nat.card (sylowConstituentsOfTwoPowDeg P (hookPartition 8 3) 1) = 3 ∧
      Nat.card (sylowConstituentsOfTwoPowDeg P (hookPartition 8 3) 2) = 5 := by
  refine ⟨natCard_sylowConstituentsOfTwoPowDeg_zero (n := 3) P (by decide), ?_, ?_⟩
  · simpa [degTwoConstituentCount_def] using
      degTwoConstituentCount_eq_min (n := 3) (by decide) P (x := 3) (by decide)
  · rw [natCard_sylowConstituentsOfTwoPowDeg_eq P (sylowTwoPow 3)]
    let _ : Fintype (sylowTwoPowSubgroup 3) := Fintype.ofFinite _
    have hset : sylowEightDegFour 3 =
        {degFourIndChar 0, degFourIndChar 1, degFourIndChar 2,
          degFourExtChar 0, degFourExtChar 1} := by
      ext φ; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro hφ
        obtain ⟨hconst, hdeg⟩ := mem_sylowConstituents_twoPow_iff.mp hφ
        rcases eq_degFourIndChar_or_degFourExtChar
            (TauCeti.irreducibleConstituents_subset_irreducibleCharacters _ hconst) hdeg with
          ⟨a, ha, rfl⟩ | ⟨b, rfl⟩
        · have hmem := (degFourIndChar_mem_eight_iff (by decide) ha).mp hφ
          rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl <;> simp
        · rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) b with rfl | rfl <;> simp
      · rintro (rfl | rfl | rfl | rfl | rfl)
        · exact (degFourIndChar_mem_eight_iff (by decide) (by decide)).mpr (by omega)
        · exact (degFourIndChar_mem_eight_iff (by decide) (by decide)).mpr (by omega)
        · exact (degFourIndChar_mem_eight_iff (by decide) (by decide)).mpr (by omega)
        · exact mem_sylowConstituents_twoPow_iff.mpr
            ⟨wreathExtendChar_sylowFourDegTwo_mem_eight_three 0, degFourExtChar_apply_one 0⟩
        · exact mem_sylowConstituents_twoPow_iff.mpr
            ⟨wreathExtendChar_sylowFourDegTwo_mem_eight_three 1, degFourExtChar_apply_one 1⟩
    have hie : ∀ a b, degFourIndChar a ≠ degFourExtChar b := fun a b ↦
      (degFourExtChar_ne_degFourIndChar b a).symm
    have he01 : degFourExtChar 0 ≠ degFourExtChar 1 := fun h ↦
      (by decide : (0 : ZMod 2) ≠ 1) (degFourExtChar_injective h)
    let neI := @degFourIndChar_ne
    change Nat.card (sylowEightDegFour 3) = 5
    rw [hset, Nat.card_coe_set_eq,
      Set.ncard_insert_of_notMem (by simp [neI (by decide) (by decide) (by decide : 0 ≠ 1),
        neI (by decide) (by decide) (by decide : 0 ≠ 2), hie]),
      Set.ncard_insert_of_notMem (by simp [neI (by decide) (by decide) (by decide : 1 ≠ 2), hie]),
      Set.ncard_insert_of_notMem (by simp [hie]),
      Set.ncard_insert_of_notMem (by simp [he01]), Set.ncard_singleton]

end Papers.arxiv_2301_07580
